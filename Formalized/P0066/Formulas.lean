module

public import Formalized.P0066.Cocycle
public import Formalized.P0066.DimensionDrop
public import Formalized.P0066.Weight

/-!
# P0066: the sets that are defined by formulas

Let `D` be an o-minimal structure on the real field. A family of sets `E a`, where `a` ranges over
the bounded sequences of coefficients, is *exhaustible* if there are a number `k` and closed
families `X t` of weight `k`, for all `t > 0`, such that the sets `X t a` increase as `t` decreases
to `0` and their union is `E a`.

We show that the exhaustible families are closed under unions, projections and complements. The
relations of the language `Lc` are exhaustible: they are closed sets that do not depend on `a`, or
zero sets of functions of weight `1`. So for every formula `φ` of the language `Lc` without
parameters the sets `Sat a φ` form an exhaustible family (`P0066.exhaustible_sat`). In particular
the distances to these sets form a family of some weight (`P0066.exists_wt_dst_sat`).

The difficult case is the complement. Let the sets `X t` exhaust `E`. We show by induction on `e`
that the sets `L a \ E a` are exhaustible for every closed family `L` of sets of dimension at most
`e`. Let `K` be the closure of `E ∩ L`, and let `L'` be the intersection of the closures of the sets
`K \ X t`. Then `K` and `L'` are closed families, the set `L \ E` is the union of `L \ K` and
`L' \ E`, and the dimension of `L'` is smaller than the dimension of `L` by `P0066.HasDimLe.drop`.
-/

@[expose] public section

namespace P0066

open Set Filter Topology Real Real.OMinimalStructure FirstOrder Language

variable {D : Real.OMinimalStructure} {d k l n : ℕ}

/-! ### Uniformly definable families of sets -/

namespace UDef

variable {S S' : Seq → Set (Fin d → ℝ)}

theorem inter (hS : UDef D S) (hS' : UDef D S') : UDef D fun a ↦ S a ∩ S' a :=
  fun m b hb ↦ (hS m b hb).inter (hS' m b hb)

theorem union (hS : UDef D S) (hS' : UDef D S') : UDef D fun a ↦ S a ∪ S' a :=
  fun m b hb ↦ (hS m b hb).union (hS' m b hb)

theorem sdiff (hS : UDef D S) (hS' : UDef D S') : UDef D fun a ↦ S a \ S' a :=
  fun m b hb ↦ (hS m b hb).sdiff (hS' m b hb)

theorem const {C : Set (Fin d → ℝ)} (hC : D.IsDefinable C) : UDef D fun _ ↦ C :=
  fun _ _ _ ↦ hC.preimage_splitRight

/-- Preimages under definable maps. -/
theorem preimage (hS : UDef D S) {Q : (Fin n → ℝ) → Fin d → ℝ}
    (hQ : ∀ i, D.IsDefinableFun univ fun w ↦ Q w i) : UDef D fun a ↦ {w | Q w ∈ S a} :=
  fun _ _ hb ↦ hS.subst hb (fun _ ↦ isDefinableFun_apply D _)
    fun i ↦ (hQ i).comp_univ fun _ ↦ isDefinableFun_apply D _

/-- The set `S a` is definable for every bounded sequence `a`. -/
theorem isDefinable (hS : UDef D S) {a : Seq} (ha : Bdd a) : D.IsDefinable (S a) := by
  refine (hS.subst ha (m := 0) (P := fun _ ↦ Fin.elim0) (Q := id) (fun i ↦ i.elim0)
    fun i ↦ isDefinableFun_apply D i).of_eq ?_
  ext w
  have : mix (Fin.elim0 : Fin 0 → ℝ) a = a := funext fun j ↦ mix_of_le _ _ j.zero_le
  simp [this]

/-- Projections along the last coordinate. -/
theorem exists_snoc {S : Seq → Set (Fin (d + 1) → ℝ)} (hS : UDef D S) :
    UDef D fun a ↦ {w : Fin d → ℝ | ∃ x : ℝ, (Fin.snoc w x : Fin (d + 1) → ℝ) ∈ S a} := by
  intro m b hb
  have h := (hS.subst hb (P := fun v : Fin (m + d + 1) → ℝ ↦ splitLeft (Fin.init v))
    (Q := fun v ↦ Fin.snoc (splitRight (Fin.init v)) (v (Fin.last _)))
    (fun i ↦ isDefinableFun_apply D _) (isDefinableFun_snoc (fun i ↦ isDefinableFun_apply D _)
      (isDefinableFun_apply D _))).exists_snoc
  simpa only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] using h

/-- If the last coordinate is a parameter, then the closures of the fibres of a uniformly definable
family are uniformly definable. -/
theorem closure_snoc {S : Seq → Set (Fin (d + 1) → ℝ)} (hS : UDef D S) :
    UDef D fun a ↦ {y : Fin (d + 1) → ℝ | Fin.init y ∈
      closure {x : Fin d → ℝ | (Fin.snoc x (y (Fin.last d)) : Fin (d + 1) → ℝ) ∈ S a}} := by
  intro m b hb
  have h := isDefinableFun_dst (D := D) (M := m + (d + 1))
    (S := fun z ↦ {x : Fin d → ℝ |
      (Fin.snoc x (splitRight z (Fin.last d)) : Fin (d + 1) → ℝ) ∈ S (mix (splitLeft z) b)})
    (hS.subst hb (P := fun v ↦ splitLeft (splitLeft v))
      (Q := fun v ↦ Fin.snoc (splitRight v) (splitRight (splitLeft v) (Fin.last d)))
      (fun i ↦ isDefinableFun_apply D _) (isDefinableFun_snoc (fun i ↦ isDefinableFun_apply D _)
        (isDefinableFun_apply D _)))
    (Q := fun z ↦ Fin.init (splitRight z)) (fun i ↦ isDefinableFun_apply D _)
  refine (isDefinable_setOf_eq h (isDefinableFun_const D _ 0)).of_eq ?_
  ext z
  rw [mem_ofPred_eq, ← dst_closure, dst_eq_zero_iff isClosed_closure]
  rfl

end UDef

/-- The set of the points whose last coordinate is positive is definable. -/
theorem isDefinable_pos_last : D.IsDefinable {y : Fin (d + 1) → ℝ | 0 < y (Fin.last d)} :=
  .const_lt_coord D 0 (Fin.last d)

theorem isDefinableFun_init (i : Fin d) :
    D.IsDefinableFun univ fun y : Fin (d + 1) → ℝ ↦ (Fin.init y : Fin d → ℝ) i :=
  isDefinableFun_apply D i.castSucc

/-! ### Exhaustions -/

variable {E E' K L : Seq → Set (Fin d → ℝ)} {X : ℝ → Seq → Set (Fin d → ℝ)}

namespace Exh

theorem congr (h : Exh D k E X) (H : ∀ a, Bdd a → E a = E' a) : Exh D k E' X :=
  { h with union := fun a ha ↦ (h.union a ha).trans (H a ha) }

/-- The closures of the sets `E a` form a closed family of the same weight. -/
theorem cfam_closure (h : Exh D k E X) : CFam D k fun a ↦ closure (E a) :=
  (CFam.closure_iUnion h.cfam h.mono h.joint).congr fun a ha ↦ by rw [h.union a ha]

/-- A closed family is exhausted by itself. -/
theorem of_cfam (hE : CFam D k E) : Exh D k E fun _ ↦ E where
  cfam _ _ := hE
  mono _ _ _ _ _ _ := Subset.rfl
  union a _ := biUnion_const ⟨1, mem_Ioi.2 one_pos⟩ (E a)
  joint := (UDef.const isDefinable_pos_last).inter (hE.udef.preimage isDefinableFun_init)

/-- The difference of two closed sets `L a` and `K a` is exhausted by the sets of the points of
`L a` whose distance to `K a` is at least `t`. -/
theorem sdiff (hL : CFam D k L) (hK : CFam D l K) :
    Exh D (2 ^ d * (k + 2 ^ d * l)) (fun a ↦ L a \ K a)
      fun t a ↦ L a ∩ {w | t ≤ dst (K a) w} where
  cfam t _ := hL.inter (hK.superlevel t)
  mono _ _ _ _ _ hst := inter_subset_inter_right _ fun _ hw ↦ hst.trans hw
  union a ha := by
    ext w
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop, mem_Ioi, Set.mem_sdiff,
      ← dst_pos_iff (hK.closed a ha)]
    exact ⟨fun ⟨t, ht, hw, htw⟩ ↦ ⟨hw, ht.trans_le htw⟩, fun ⟨hw, h⟩ ↦ ⟨_, h, hw, le_rfl⟩⟩
  joint := by
    have h : UDef D fun a ↦ {y : Fin (d + 1) → ℝ | y (Fin.last d) ≤ dst (K a) (Fin.init y)} :=
      fun m b hb ↦ isDefinable_setOf_le (isDefinableFun_apply D (Fin.natAdd m (Fin.last d)))
        (hK.wt.udef.subst hb (fun _ ↦ isDefinableFun_apply D _) fun _ ↦ isDefinableFun_apply D _)
    exact (UDef.const isDefinable_pos_last).inter ((hL.udef.preimage isDefinableFun_init).inter h)

/-- The intersection with a closed family. -/
theorem inter (h : Exh D k E X) (hL : CFam D l L) :
    Exh D (2 ^ d * (k + l)) (fun a ↦ E a ∩ L a) fun t a ↦ X t a ∩ L a where
  cfam t ht := (h.cfam t ht).inter hL
  mono a ha s t hs hst := inter_subset_inter_left _ (h.mono a ha s t hs hst)
  union a ha := by rw [← h.union a ha, iUnion₂_inter]
  joint := by
    refine fun m b hb ↦
      ((h.joint.inter (hL.udef.preimage isDefinableFun_init)) m b hb).of_eq ?_
    ext z
    exact and_assoc

end Exh

/-! ### Exhaustible families -/

variable (D) in
/-- The family of sets `E a` has an exhaustion by closed families of some weight `k`. -/
def Exhaustible (E : Seq → Set (Fin d → ℝ)) : Prop := ∃ k X, Exh D k E X

theorem Exhaustible.congr (h : Exhaustible D E) (H : ∀ a, Bdd a → E a = E' a) :
    Exhaustible D E' :=
  let ⟨k, X, h⟩ := h
  ⟨k, X, h.congr H⟩

theorem Exhaustible.union (h : Exhaustible D E) (h' : Exhaustible D E') :
    Exhaustible D fun a ↦ E a ∪ E' a := by
  obtain ⟨k, X, h⟩ := h
  obtain ⟨l, Y, h'⟩ := h'
  refine ⟨k + l, fun t a ↦ X t a ∪ Y t a, fun t ht ↦ (h.cfam t ht).union (h'.cfam t ht),
    fun a ha s t hs hst ↦ union_subset_union (h.mono a ha s t hs hst) (h'.mono a ha s t hs hst),
    fun a ha ↦ ?_, fun m b hb ↦ ((h.joint.union h'.joint) m b hb).of_eq ?_⟩
  · simp only [← h.union a ha, ← h'.union a ha, iUnion_union_distrib]
  · ext z
    exact and_or_left.symm

/-- **Projections.** If `X t a` exhausts `E a`, then the projections of the sets
`X t a ∩ {|x| ≤ 1 / t}` exhaust the projection of `E a`, where `x` is the last coordinate. -/
theorem Exhaustible.image_init {E : Seq → Set (Fin (d + 1) → ℝ)} (h : Exhaustible D E) :
    Exhaustible D fun a ↦ Fin.init '' E a := by
  obtain ⟨k, X, h⟩ := h
  let C : ℝ → Set (Fin (d + 1) → ℝ) := fun t ↦ {w | |w (Fin.last d)| * t ≤ 1}
  have hC : ∀ t, CFam D 0 fun _ ↦ C t := fun t ↦
    .const (isClosed_le (by fun_prop) continuous_const)
      (isDefinable_setOf_le ((isDefinableFun_apply D _).abs.mul (isDefinableFun_const D _ t))
        (isDefinableFun_const D _ 1)) 0
  refine ⟨2 * (2 ^ (d + 1) * (k + 0)), fun t a ↦ Fin.init '' (X t a ∩ C t), ?_, ?_, ?_, ?_⟩
  · intro t ht
    refine ((h.cfam t ht).inter (hC t)).image_init (one_div_nonneg.2 ht.le) fun a _ w hw ↦ ?_
    exact (le_div_iff₀ ht).2 hw.2
  · intro a ha s t hs hst
    exact image_mono (inter_subset_inter (h.mono a ha s t hs hst) fun w hw ↦
      (mul_le_mul_of_nonneg_left hst (abs_nonneg _)).trans hw)
  · intro a ha
    refine Subset.antisymm (iUnion₂_subset fun t ht ↦ image_mono fun w hw ↦ ?_) ?_
    · rw [← h.union a ha]
      exact mem_biUnion ht hw.1
    · rintro _ ⟨w, hw, rfl⟩
      rw [← h.union a ha] at hw
      obtain ⟨t, ht, hwt⟩ := mem_iUnion₂.1 hw
      have h1 : 0 < |w (Fin.last d)| + 1 := by positivity
      have h2 : 0 < min t (1 / (|w (Fin.last d)| + 1)) := lt_min ht (by positivity)
      refine mem_biUnion h2 ⟨w, ⟨h.mono a ha _ t h2 (min_le_left _ _) hwt, ?_⟩, rfl⟩
      calc |w (Fin.last d)| * min t (1 / (|w (Fin.last d)| + 1))
          ≤ (|w (Fin.last d)| + 1) * (1 / (|w (Fin.last d)| + 1)) :=
            mul_le_mul (le_add_of_nonneg_right zero_le_one) (min_le_right _ _) h2.le h1.le
        _ = 1 := mul_one_div_cancel h1.ne'
  · -- the point `(w, t)` belongs to the set if there is `x` with `(w, x) ∈ X t a` and `|x| t ≤ 1`
    have h1 := ((h.joint.preimage (n := d + 1 + 1)
      (Q := fun v ↦ Fin.snoc (Fin.snoc (Fin.init (Fin.init v)) (v (Fin.last _)))
        (Fin.init v (Fin.last _)))
      (isDefinableFun_snoc (isDefinableFun_snoc (fun i ↦ isDefinableFun_apply D _)
        (isDefinableFun_apply D _)) (isDefinableFun_apply D _))).inter
      (.const (isDefinable_setOf_le (((isDefinableFun_apply D (Fin.last (d + 1))).abs).mul
        (isDefinableFun_apply D (Fin.last d).castSucc)) (isDefinableFun_const D _ 1)))).exists_snoc
    refine fun m b hb ↦ (h1 m b hb).of_eq ?_
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc,
      mem_image, C]
    constructor
    · rintro ⟨x, ⟨h0, hx⟩, hx1⟩
      exact ⟨h0, _, ⟨hx, by simpa using hx1⟩, Fin.init_snoc _ _⟩
    · rintro ⟨h0, w, ⟨hw, hw1⟩, hwz⟩
      refine ⟨w (Fin.last d), ⟨h0, ?_⟩, hw1⟩
      rwa [← hwz, Fin.snoc_init_self]

/-! ### Complements -/

/-- Let `E` be the union of the sets `X t`, let `K` be the closure of `E ∩ L`, and let `L'` be the
intersection of the closures of `K \ X t`. Then `L \ E` consists of `L \ K` and `L' \ E`. -/
theorem sdiff_eq_union_sdiff {L : Set (Fin d → ℝ)} (hL : IsClosed L) {E : Set (Fin d → ℝ)}
    {X : ℝ → Set (Fin d → ℝ)} (hE : ⋃ t ∈ Ioi (0 : ℝ), X t = E) :
    L \ E = (L \ closure (E ∩ L)) ∪
      ((⋂ t ∈ Ioi (0 : ℝ), closure (closure (E ∩ L) \ X t)) \ E) := by
  ext w
  constructor
  · rintro ⟨hw, hwE⟩
    by_cases hK : w ∈ closure (E ∩ L)
    · refine .inr ⟨mem_iInter₂.2 fun t ht ↦ subset_closure ⟨hK, fun hwt ↦ hwE ?_⟩, hwE⟩
      exact hE ▸ mem_biUnion ht hwt
    · exact .inl ⟨hw, hK⟩
  · rintro (⟨hw, hK⟩ | ⟨hw, hwE⟩)
    · exact ⟨hw, fun hwE ↦ hK (subset_closure ⟨hwE, hw⟩)⟩
    · have h1 := closure_minimal sdiff_subset isClosed_closure
        (mem_iInter₂.1 hw 1 (mem_Ioi.2 one_pos))
      exact ⟨closure_minimal inter_subset_right hL h1, hwE⟩

/-- Let `E` be exhaustible, and let `L` be a closed family of sets of dimension at most `e`. Then
the sets `L a \ E a` are exhaustible. This is an induction on `e`, because the sets `L'` in
`sdiff_eq_union_sdiff` have smaller dimension than `L`. -/
theorem Exh.exhaustible_sdiff (h : Exh D k E X) (e : ℕ) :
    ∀ {l : ℕ} {L : Seq → Set (Fin d → ℝ)}, CFam D l L →
      (∀ a, Bdd a → HasDimLe (L a) e) → Exhaustible D fun a ↦ L a \ E a := by
  induction e with
  | zero =>
    intro l L hL hdim
    refine Exhaustible.congr ⟨_, _, .sdiff hL (h.inter hL).cfam_closure⟩ fun a ha ↦ ?_
    have hfin := (hasDimLe_zero_iff_finite (hL.udef.isDefinable ha)).1 (hdim a ha)
    have h1 := drop_finite (h.mono a ha) hfin
    rw [h.union a ha] at h1
    rw [sdiff_eq_union_sdiff (hL.closed a ha) (h.union a ha), h1, empty_sdiff, union_empty]
  | succ e ih =>
    intro l L hL hdim
    have hK := (h.inter hL).cfam_closure
    have hL' : CFam D (2 ^ d * (2 ^ d * (k + l) + 2 ^ d * k)) fun a ↦
        ⋂ t ∈ Ioi (0 : ℝ), closure (closure (E a ∩ L a) \ X t a) := by
      refine CFam.iInter (X := fun t a ↦ closure (closure (E a ∩ L a) \ X t a))
        (fun t ht ↦ (Exh.sdiff hK (h.cfam t ht)).cfam_closure)
        (fun a ha s t hs hst ↦ closure_mono (sdiff_subset_sdiff_right (h.mono a ha s t hs hst))) ?_
      have h1 := (UDef.const isDefinable_pos_last).inter
        ((hK.udef.preimage isDefinableFun_init).sdiff h.joint).closure_snoc
      refine fun m b hb ↦ (h1 m b hb).of_eq ?_
      ext z
      refine and_congr_right fun hz ↦ ?_
      have h2 : 0 < splitRight z (Fin.last d) := hz
      simp only [mem_ofPred_eq, Set.mem_sdiff, Fin.init_snoc, Fin.snoc_last, h2, true_and]
      rfl
    refine Exhaustible.congr (.union ⟨_, _, .sdiff hL hK⟩ (ih hL' fun a ha ↦ ?_)) fun a ha ↦
      (sdiff_eq_union_sdiff (hL.closed a ha) (h.union a ha)).symm
    have h1 := HasDimLe.drop (h.mono a ha) (h.joint.isDefinable ha) (hL.udef.isDefinable ha)
      (hdim a ha)
    rwa [h.union a ha] at h1

/-- **Complements.** The complement of an exhaustible family is exhaustible. -/
theorem Exhaustible.compl (h : Exhaustible D E) : Exhaustible D fun a ↦ (E a)ᶜ := by
  obtain ⟨k, X, h⟩ := h
  have h1 := h.exhaustible_sdiff d (.const isClosed_univ (.univ D d) 0)
    fun a _ ↦ HasDimLe.of_le_dim univ le_rfl
  simpa only [← compl_eq_univ_sdiff] using h1

/-! ### Formulas -/

theorem CFam.exhaustible (hE : CFam D k E) : Exhaustible D E := ⟨k, _, .of_cfam hE⟩

/-- A closed definable set that does not depend on `a` is exhaustible. -/
theorem Exhaustible.const {C : Set (Fin d → ℝ)} (hC : IsClosed C) (hd : D.IsDefinable C) :
    Exhaustible D fun _ ↦ C :=
  (CFam.const hC hd 0).exhaustible

/-- **Every definable family is exhaustible.** Let `D` be an o-minimal structure on the real field
in which the exponential function is definable and in which the power series
`∑ c j * 4 ^ (-j) * x ^ j` with bounded `c` are definable on `[0, 1]`. Let `φ` be a formula of the
language `Lc` without parameters. Then the sets that `φ` defines in the structures `str a` are
exhausted by closed families of some weight `k`, which does not depend on `a`. -/
theorem exhaustible_sat (hexp : D.IsDefinableFun univ fun x : Fin 1 → ℝ ↦ exp (x 0))
    (han : ∀ c : Seq, Bdd c → D.IsDefinableFun {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1}
      fun x ↦ ∑' j, c j * (4⁻¹ : ℝ) ^ j * x 0 ^ j) (φ : Lc.BoundedFormula Empty d) :
    ∃ k X, Exh D k (fun a ↦ Sat a φ) X := by
  refine formula_induction (P := fun d φ ↦ Exhaustible D fun a ↦ Sat a φ)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ φ
  · exact fun d ↦ .const isClosed_empty (.empty D d)
  · exact fun d i j ↦ .const (isClosed_eq (by fun_prop) (by fun_prop)) (.eq_coord D i j)
  · exact fun d i j ↦ .const (isClosed_le (by fun_prop) (by fun_prop)) (.le_coord D i j)
  · exact fun d i j l ↦ .const (isClosed_eq (by fun_prop) (by fun_prop)) (isDefinable_setOf_eq
      ((isDefinableFun_apply D i).add (isDefinableFun_apply D j)) (isDefinableFun_apply D l))
  · exact fun d i j l ↦ .const (isClosed_eq (by fun_prop) (by fun_prop)) (isDefinable_setOf_eq
      ((isDefinableFun_apply D i).mul (isDefinableFun_apply D j)) (isDefinableFun_apply D l))
  · exact fun d i j ↦ .const (isClosed_eq (by fun_prop) (by fun_prop)) (isDefinable_setOf_eq
      (hexp.comp_univ (g := fun w _ ↦ w i) fun _ ↦ isDefinableFun_apply D i)
      (isDefinableFun_apply D j))
  · -- the graph of `F a` is the zero set of a function of weight `1`
    intro d i j l
    refine (CFam.of_zero (wt_F_sub hexp han i j l).sq fun _ _ _ ↦ sq_nonneg _).exhaustible.congr
      fun a _ ↦ ?_
    ext w
    simp [sat_cocycle, sub_eq_zero]
  · exact fun d φ ψ h1 h2 ↦ (h1.compl.union h2).congr fun a _ ↦ (sat_imp a φ ψ).symm
  · intro d φ h
    refine h.compl.image_init.compl.congr fun a _ ↦ ?_
    ext w
    rw [sat_all]
    constructor
    · intro hw x
      by_contra hx
      exact hw ⟨_, hx, Fin.init_snoc _ _⟩
    · rintro hw ⟨y, hy, rfl⟩
      exact hy (by simpa using hw (y (Fin.last d)))

/-- For every formula `φ` of the language `Lc` without parameters, the distances to the sets that
`φ` defines in the structures `str a` form a family of some weight `k`. -/
theorem exists_wt_dst_sat (hexp : D.IsDefinableFun univ fun x : Fin 1 → ℝ ↦ exp (x 0))
    (han : ∀ c : Seq, Bdd c → D.IsDefinableFun {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1}
      fun x ↦ ∑' j, c j * (4⁻¹ : ℝ) ^ j * x 0 ^ j) (φ : Lc.BoundedFormula Empty d) :
    ∃ k, Wt D k fun a ↦ dst (Sat a φ) := by
  obtain ⟨k, X, h⟩ := exhaustible_sat hexp han φ
  exact ⟨k, by simpa only [dst_closure] using h.cfam_closure.wt⟩

end P0066
