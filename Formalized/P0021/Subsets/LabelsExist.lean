module

public import Formalized.P0021.Subsets.LabelCalculus
public import Formalized.P0021.Subsets.Labels
import Formalized.Common.Trichotomy.StronglyMinimal
import Formalized.P0021.Subsets.Dimension
import Formalized.P0021.Subsets.LabelExistence
import Formalized.P0021.Subsets.LabelMap

/-!
# Labels in a strongly minimal structure on a subset of a power of a valued field

Let `K` be a saturated algebraically closed valued field, of any characteristic, and let `M` be a
strongly minimal structure on a set of points of a power of `K`, with an excellent family of plane
curves. The theorem `P0021.BigPair.exists_labels` says that there are labels in `M` for the elements
of small balls in the additive group of `K` (`P0021.Labels`).

The calculations with curves (`P0021.BigPair.Flag.nonempty_labelCalculus`) give the relations in `M`
for one sum of independent elements and for one product of a generic element and a scalar. The label
is a function that is definable over a small field (`P0021.BigPair.Flag.exists_labelFun`). So the
relation for the sum holds for all points that are infinitely near to the given one, and therefore
on a ball. The condition on a scalar that the product with it is given by a member of a certain
family of relations is definable over a small field that does not contain the given scalar. So it
holds for infinitely many scalars.
-/

@[expose] public section

open Set Cardinal FirstOrder FirstOrder.Language FieldClosure TauCeti Trichotomy

universe u u' v' w'

namespace P0021

/-! ### Relations with finite fibres -/

section Relations

variable {L : Language.{u', v'}} {M : Type w'} [L.Structure M] {A : Set M}

/-- Let each of the three elements `x`, `y`, `z` be algebraic over `A` and the other two. Then the
three elements satisfy a relation that is definable over `A` and in which each entry has only a
bounded number of values if the other two are given. -/
theorem exists_relation_of_mem_acl {x y z : M} (hz : z ∈ L.acl M (A ∪ {x, y}))
    (hx : x ∈ L.acl M (A ∪ {y, z})) (hy : y ∈ L.acl M (A ∪ {x, z})) :
    ∃ (R : Set ((M × M) × M)) (N : ℕ), L.IsDefinableSetOver A R ∧ ((x, y), z) ∈ R ∧
      (∀ s t, {r | ((r, s), t) ∈ R}.encard ≤ N) ∧ (∀ r t, {s | ((r, s), t) ∈ R}.encard ≤ N) ∧
      ∀ r s, {t | ((r, s), t) ∈ R}.encard ≤ N := by
  have hrange (a b : M) : range ![a, b] = {a, b} := by
    rw [Matrix.range_cons_cons_empty]
  rw [← hrange] at hx hy hz
  obtain ⟨S₁, N₁, hS₁, h₁, hN₁⟩ := exists_definable_of_mem_acl hz
  obtain ⟨S₂, N₂, hS₂, h₂, hN₂⟩ := exists_definable_of_mem_acl hx
  obtain ⟨S₃, N₃, hS₃, h₃, hN₃⟩ := exists_definable_of_mem_acl hy
  refine ⟨{u | (![u.1.1, u.1.2], u.2) ∈ S₁ ∧ (![u.1.2, u.2], u.1.1) ∈ S₂ ∧
    (![u.1.1, u.2], u.1.2) ∈ S₃}, max N₁ (max N₂ N₃), ?_, ⟨h₁, h₂, h₃⟩, fun s t => ?_,
      fun r t => ?_, fun r s => ?_⟩
  · refine .and (DefinableOver.comp hS₁ (by fun_prop)) (.and (DefinableOver.comp hS₂ (by fun_prop))
      (DefinableOver.comp hS₃ (by fun_prop)))
  · refine (encard_le_encard fun r hr => ?_).trans ((hN₂ ![s, t]).trans ?_)
    · exact hr.2.1
    · exact_mod_cast (le_max_left N₂ N₃).trans (le_max_right N₁ _)
  · refine (encard_le_encard fun s hs => ?_).trans ((hN₃ ![r, t]).trans ?_)
    · exact hs.2.2
    · exact_mod_cast (le_max_right N₂ N₃).trans (le_max_right N₁ _)
  · refine (encard_le_encard fun t ht => ?_).trans ((hN₁ ![r, s]).trans ?_)
    · exact ht.1
    · exact_mod_cast le_max_left N₁ _

/-- Let `y` be algebraic over a finite set `A` and `x`. Then there is a family of relations that is
definable without parameters, in which the second entry has only a bounded number of values if the
first one is given, and one member of the family contains `(x, y)`. The parameters of this member
are elements of `A`. -/
theorem exists_family_of_mem_acl (hA : A.Finite) {x y : M} (hy : y ∈ L.acl M (A ∪ {x})) :
    ∃ (m : ℕ) (S : (Fin m → M) → Set (M × M)) (N : ℕ), L.DefinableOver (∅ : Set M) S ∧
      (∀ c r, {s | (r, s) ∈ S c}.encard ≤ N) ∧ ∃ c, (∀ i, c i ∈ A) ∧ (x, y) ∈ S c := by
  obtain ⟨m, c, -, rfl⟩ := hA.fin_param
  have h : y ∈ L.acl M (∅ ∪ range (Fin.cons x c : Fin (m + 1) → M)) := by
    rwa [empty_union, Fin.range_cons, ← union_singleton]
  obtain ⟨S, N, hS, h₁, hN⟩ := exists_definable_of_mem_acl h
  refine ⟨m, fun c => {u | ((Fin.cons u.1 c : Fin (m + 1) → M), u.2) ∈ S}, N, ?_,
    fun c r => hN (Fin.cons r c), c, fun i => mem_range_self i, h₁⟩
  refine .ofPred (DefinableOver.comp hS (.prodMk (.finCons ?_ ?_) ?_)) <;> fun_prop

end Relations

namespace BigPair

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K] {κ : Cardinal.{u}}
  {L' : Language.{u', v'}} {M : Type u} [L'.Structure M] {n : ℕ} {BP : BigPair K κ L' M n}
  {F : ExcellentFamily L' M}

namespace Flag

variable {B : Flag BP F} {c ξ ξ' : K} {t₁ t₂ t₂' : M}

/-- Different elements have labels with different first entries. -/
theorem IsLabel.eq_of_fst_eq (hc : c ∈ B.Eb) (hξ : Near B.Eb ξ 0) (hξ' : Near B.Eb ξ' 0)
    (h : B.IsLabel c ξ t₁ t₂) (h' : B.IsLabel c ξ' t₁ t₂') : ξ = ξ' := by
  have hK := isPregeometry_fcl K
  have h₁ : c + ξ = c + ξ' := by
    refine eq_of_near B.EP_le_Eb (a := BP.emb B.b₁) (a' := BP.emb t₁) B.b₁_mem_Eb h.1 ?_ hc
      (near_add hξ) (near_add hξ') ?_ ?_
    · refine (rk_emb_le B.E_le_EP t₁).trans ?_
      rw [dim_eq_one]
      refine hK.one_le_rk (finite_range _) fun h₂ => coord_notMem (NearM.refl B.b₁) ?_
      have h₃ := h₂ (mem_range_self B.k)
      rwa [fcl_eq_self] at h₃
    · rw [← crds_singleton]
      exact h.add_mem hc hξ
    · rw [← crds_singleton]
      exact h'.add_mem hc hξ'
  exact add_left_cancel h₁

namespace LabelCalculus

variable (C : B.LabelCalculus)

/-- The relation in `M` for the sum of two labels. -/
theorem exists_relation : ∃ (R : Set ((M × M) × M)) (N : ℕ),
    L'.IsDefinableSetOver ({B.p, B.q, B.b₁, B.b₂} : Set M) R ∧ ((C.a 0, C.a 1), C.a 2) ∈ R ∧
      (∀ s t, {r | ((r, s), t) ∈ R}.encard ≤ N) ∧ (∀ r t, {s | ((r, s), t) ∈ R}.encard ≤ N) ∧
      ∀ r s, {t | ((r, s), t) ∈ R}.encard ≤ N := by
  have hc := BP.sm.isPregeometry_acl
  have hK := isPregeometry_fcl K
  set A : Set M := {B.p, B.q, B.b₁, B.b₂} with hA
  -- the label of `ξ + η` is not algebraic over the label of one of the summands
  have key {x y : K} {i : Fin 3} {t : M} (hx : Near B.Eb x 0) (hxy : Near B.Eb (x + y) 0)
      (hlx : B.IsLabel C.c x (C.a i) t) (hlxy : B.IsLabel C.c (x + y) (C.a 2) (C.a' 2))
      (hy : y ∉ B.adj {x}) : C.a 2 ∉ L'.acl M (A ∪ {C.a i}) := fun h => by
    have hEb := B.Eb_le_adj {x}
    have h₁ := (hlx.mem_pts C.c_mem C.c_notMem hx hEb (B.mem_adj rfl)).1
    have h₂ : C.a 2 ∈ BP.pts (B.adj {x}) := by
      refine mem_pts_of_mem_acl ((B.E_le_EP.trans B.EP_le_Eb).trans hEb) ?_ h
      rintro m ((rfl | rfl | rfl | rfl) | rfl)
      exacts [fun l => hEb (B.EP_le_Eb (B.p_mem_EP l)), fun l => hEb (B.EP_le_Eb (B.q_mem_EP l)),
        fun l => hEb (B.b₁_mem_Eb l), fun l => hEb (B.b₂_mem_Eb l), h₁]
    have h₃ : C.c + (x + y) ∈ B.adj {x} := by
      have h₄ := (fcl K).monotone (union_subset (B.EP_le_Eb.trans hEb)
        (crds_subset_iff.2 (singleton_subset_iff.2 h₂))) (hlxy.add_mem C.c_mem hxy)
      rwa [fcl_eq_self] at h₄
    refine hy ?_
    have h₄ := (B.adj {x}).sub_mem ((B.adj {x}).sub_mem h₃ (hEb C.c_mem)) (B.mem_adj (S := {x}) rfl)
    rwa [add_sub_cancel_left, add_sub_cancel_left] at h₄
  have hrk := C.rk_eq
  have hη : C.η ∉ B.adj {C.ξ} := fun h =>
    absurd (hrk.trans (hK.rk_pair_le_one h)) (by norm_num)
  have hξ : C.ξ ∉ B.adj {C.η} := fun h => by
    rw [pair_comm] at hrk
    exact absurd (hrk.trans (hK.rk_pair_le_one h)) (by norm_num)
  have hsum : Near B.Eb (C.ξ + C.η) 0 := by simpa using C.near_ξ.add C.near_η
  have h₀ := key C.near_ξ hsum C.label_ξ C.label_add hη
  have h₁ := key C.near_η (add_comm C.ξ C.η ▸ hsum) C.label_η (add_comm C.ξ C.η ▸ C.label_add) hξ
  have hadd := C.add_mem
  refine exists_relation_of_mem_acl hadd ?_ ?_
  · have h₂ : C.a 2 ∈ L'.acl M (A ∪ {C.a 1} ∪ {C.a 0}) :=
      (L'.acl M).monotone (by
        rintro m (hm | rfl | rfl)
        exacts [.inl (.inl hm), by simp, by simp]) hadd
    refine (L'.acl M).monotone ?_ (hc.hasSteinitzExchange _ ⟨h₂, h₁⟩)
    rintro m ((hm | rfl) | rfl)
    exacts [.inl hm, by simp, by simp]
  · have h₂ : C.a 2 ∈ L'.acl M (A ∪ {C.a 0} ∪ {C.a 1}) :=
      (L'.acl M).monotone (by
        rintro m (hm | rfl | rfl)
        exacts [.inl (.inl hm), by simp, by simp]) hadd
    refine (L'.acl M).monotone ?_ (hc.hasSteinitzExchange _ ⟨h₂, h₀⟩)
    rintro m ((hm | rfl) | rfl)
    exacts [.inl hm, by simp, by simp]

end LabelCalculus

end Flag

omit [IsAlgClosed K] in
/-- A map to `M` is definable in the valued field `K` if its coordinates are. -/
theorem definable_of_coords {X : Type*} [PlotSpace valLang K X] {E' : Subfield K} {f : X → M}
    (hf : ∀ j, valLang.DefinableOver (E' : Set K) fun x => BP.emb (f x) j) :
    letI := BP.plotSpace; Def[K] f := by
  let := BP.plotSpace
  have h : Def[K] fun x => BP.emb (f x) := .pi fun j => (hf j).mono (subset_univ _)
  exact fun A hA ι _ p hp => h A hA ι p hp

/-- **Labels exist.** In the situation of `P0021.BigPair` there are labels in the strongly minimal
structure `M` for the elements of small balls in the valued field `K`. -/
theorem exists_labels (BP : BigPair K κ L' M n) :
    letI := BP.plotSpace; Nonempty (Labels K L' M) := by
  let := BP.plotSpace
  obtain ⟨F⟩ := BP.excellent
  obtain ⟨B⟩ := nonempty_flag BP F
  obtain ⟨C⟩ := B.nonempty_labelCalculus
  have hsat := BP.isMonster.isSaturated
  have hκ := BP.aleph0_lt.le
  have hEb := B.E_le_EP.trans B.EP_le_Eb
  have hc := C.c_mem
  have hc' := C.c_notMem
  obtain ⟨lab, hlab, hlabel⟩ := Flag.exists_labelFun hc hc'
  -- the relations in `M`
  obtain ⟨R, N₁, hR, hRa, hR₁, hR₂, hR₃⟩ := C.exists_relation
  obtain ⟨m, S, N₂, hS, hSN, s, hsA, hsd⟩ := exists_family_of_mem_acl C.finite_A C.mul_mem
  let D : Subfield K := B.adj {C.ξ, C.η}
  have hD : B.Eb ≤ D := B.Eb_le_adj _
  have hDκ : #D < κ := B.mk_adj_lt (toFinite _)
  have hξD : C.ξ ∈ D := B.mem_adj (by simp)
  have hηD : C.η ∈ D := B.mem_adj (by simp)
  have hlab' {X : Type _} [PlotSpace valLang K X] {f : X → K}
      (hf : valLang.DefinableOver (B.Eb : Set K) f) (j) :
      valLang.DefinableOver (B.Eb : Set K) fun x => BP.emb (lab (f x)) j :=
    DefinableOver.comp (hlab j) hf
  -- the function `lab` is injective on a ball around zero
  obtain ⟨e₁, he₁, he₁₀, hinj⟩ : ∃ e ∈ B.Eb, e ≠ 0 ∧
      ∀ x y, v x < v e → v y < v e → lab x = lab y → x = y := by
    have hW : valLang.IsDefinableSetOver (B.Eb : Set K)
        {z : Fin 2 → K | BP.emb (lab (z 0)) = BP.emb (lab (z 1)) → z 0 = z 1} :=
      .imp (.eq_tuple (.pi (hlab' (.apply 0))) (.pi (hlab' (.apply 1)))) (.eq (.apply 0) (.apply 1))
    obtain ⟨e, he, he₀, h⟩ := exists_ball_of_forall_near hsat hκ B.mk_Eb_lt hW (a := fun _ => 0)
      (fun _ => B.Eb.zero_mem) fun z hz h => by
        obtain ⟨t, t', ht⟩ := Flag.exists_isLabel hc hc' (hz 0)
        obtain ⟨u, u', hu⟩ := Flag.exists_isLabel hc hc' (hz 1)
        rw [hlabel _ _ _ (hz 0) ht, hlabel _ _ _ (hz 1) hu] at h
        obtain rfl := BP.injective h
        exact ht.eq_of_fst_eq hc (hz 0) (hz 1) hu
    refine ⟨e, he, he₀, fun x y hx hy hxy => ?_⟩
    refine h ![x, y] (fun i => ?_) (congrArg BP.emb hxy)
    fin_cases i
    · simpa using hx
    · simpa using hy
  -- the relation `R` holds near `(ξ, η)`
  obtain ⟨e₂, he₂, he₂₀, hadd⟩ : ∃ e ∈ D, e ≠ 0 ∧ ∀ x y, v (x - C.ξ) < v e → v (y - C.η) < v e →
      ((lab x, lab y), lab (x + y)) ∈ R := by
    let W : Set (Fin 2 → K) := {z | ((lab (z 0), lab (z 1)), lab (z 0 + z 1)) ∈ R}
    have hW : valLang.IsDefinableSetOver (B.Eb : Set K) W := by
      have hR' : L'.IsDefinableSetOver ({B.p, B.q, B.b₁, B.b₂} : Set M)
          {w : Fin 3 → M | ((w 0, w 1), w 2) ∈ R} := by
        change L'.DefinableOver _ fun w : Fin 3 → M => ((w 0, w 1), w 2) ∈ R
        exact DefinableOver.comp hR (by fun_prop)
      refine definableOver_mem_of_coords hEb ?_ hR'
        (f := fun z : Fin 2 → K => ![lab (z 0), lab (z 1), lab (z 0 + z 1)]) fun i j => ?_
      · rintro a (rfl | rfl | rfl | rfl)
        exacts [fun l => B.EP_le_Eb (B.p_mem_EP l), fun l => B.EP_le_Eb (B.q_mem_EP l),
          B.b₁_mem_Eb, B.b₂_mem_Eb]
      · fin_cases i
        · exact hlab' (.apply 0) j
        · exact hlab' (.apply 1) j
        · exact hlab' (f := fun z : Fin 2 → K => z 0 + z 1) (by fun_prop) j
    have hξη : ![C.ξ, C.η] ∈ W := by
      change ((lab C.ξ, lab C.η), lab (C.ξ + C.η)) ∈ R
      rw [hlabel _ _ _ C.near_ξ C.label_ξ, hlabel _ _ _ C.near_η C.label_η,
        hlabel _ _ _ (by simpa using C.near_ξ.add C.near_η) C.label_add]
      exact hRa
    have hmem (i) : (![C.ξ, C.η] : Fin 2 → K) i ∈ D := by
      fin_cases i <;> assumption
    obtain ⟨e, he, he₀, h⟩ := exists_ball_of_forall_near hsat hκ hDκ (hW.mono hD) hmem
      fun z hz => by
      refine (mem_iff_of_near hD hmem hz (ideal_eq_of_near hD hmem hz ?_).ge hW).2 hξη
      rw [Matrix.range_cons_cons_empty]
      refine le_trans ?_ C.rk_eq
      refine (ClosureOperator.rk_le_ncard (finite_range _)).trans ?_
      rw [← image_univ]
      exact (ncard_image_le finite_univ).trans (by rw [ncard_univ, Nat.card_fin])
    refine ⟨e, he, he₀, fun x y hx hy => h ![x, y] fun i => ?_⟩
    fin_cases i <;> assumption
  -- the radius
  obtain ⟨r, hr, hr₀, hr₁, hr₂⟩ : ∃ r ∈ D, r ≠ 0 ∧ v r ≤ v e₁ ∧ v r ≤ v e₂ := by
    rcases le_total (v e₁) (v e₂) with h | h
    · exact ⟨e₁, hD he₁, he₁₀, le_rfl, h⟩
    · exact ⟨e₂, he₂, he₂₀, h, le_rfl⟩
  have hball {x y : K} (hx : Near B.Eb x 0) (hy : v (y - x) < v r) : v y < v e₁ := by
    have h₁ : v x < v e₁ := by simpa using hx e₁ he₁ he₁₀
    have h₂ := v.map_add_lt (hy.trans_le hr₁) h₁
    rwa [sub_add_cancel] at h₂
  have hsum : Near B.Eb (C.ξ + C.η) 0 := by simpa using C.near_ξ.add C.near_η
  have hinjOn {x : K} (hx : Near B.Eb x 0) : InjOn lab {y | v (y - x) < v r} :=
    fun y hy z hz h => hinj y z (hball hx hy) (hball hx hz) h
  refine ⟨{
    lab := lab
    definable_lab := definable_of_coords hlab
    ξ := C.ξ
    η := C.η
    ρ := v r
    ρ_ne_zero := (Valuation.ne_zero_iff _).2 hr₀
    injOn_fst := hinjOn C.near_ξ
    injOn_snd := hinjOn C.near_η
    injOn_add := hinjOn hsum
    N := max N₁ N₂
    R := R
    definable_R := hR.mono (subset_univ _)
    encard_fst_le := fun s t => (hR₁ s t).trans (by exact_mod_cast le_max_left _ _)
    encard_snd_le := fun s t => (hR₂ s t).trans (by exact_mod_cast le_max_left _ _)
    encard_add_le := fun s t => (hR₃ s t).trans (by exact_mod_cast le_max_left _ _)
    add_mem := fun x y hx hy => hadd x y (hx.trans_le hr₂) (hy.trans_le hr₂)
    m := m
    S := S
    definable_S := hS.mono (subset_univ _)
    encard_mul_le := fun c r => (hSN c r).trans (by exact_mod_cast le_max_right _ _)
    infinite_mul := ?_
    not_hasPattern := BP.not_hasPattern_of_dim_le BP.dim_le_one }⟩
  -- otherwise the scalar `l` would belong to the field `D`
  intro hfin
  refine C.l_notMem ?_
  -- the relations of the family `S`, for the coordinates of the parameters and of the labels
  let T : Set ((Fin m ⊕ Fin 2) × Fin n → K) :=
    BP.tup '' {w : Fin m ⊕ Fin 2 → M | (w (.inr 0), w (.inr 1)) ∈ S fun i => w (.inl i)}
  have hT : valLang.IsDefinableSetOver (D : Set K) T := by
    refine (definableOver_image le_rfl (empty_subset _) ?_).mono (hEb.trans hD)
    change L'.DefinableOver _ fun w : Fin m ⊕ Fin 2 → M =>
      (w (.inr 0), w (.inr 1)) ∈ S fun i => w (.inl i)
    exact .mem (DefinableOver.comp hS (by fun_prop)) (by fun_prop)
  let P (z : Fin m × Fin n → K) (x y : K) (p : (Fin m ⊕ Fin 2) × Fin n) : K :=
    Sum.elim (fun i => z (i, p.2)) (fun i => BP.emb (lab ((![x, y] : Fin 2 → K) i)) p.2) p.1
  have hP (t : Fin m → M) (x y : K) : P (BP.tup t) x y ∈ T ↔ (lab x, lab y) ∈ S t := by
    have h₁ : P (BP.tup t) x y = BP.tup (Sum.elim t ![lab x, lab y]) := by
      funext p
      obtain ⟨i | i, l⟩ := p
      · rfl
      · fin_cases i <;> rfl
    rw [h₁, tup_injective.mem_set_image]
    rfl
  let W : Set (Unit → K) := {z | ∃ t : Fin m × Fin n → K,
    t ∈ range (BP.tup : (Fin m → M) → Fin m × Fin n → K) ∧ ∃ ζ θ d : K, v (ζ - C.ξ) < v r ∧
      v (θ - C.ξ) < v r ∧ d ≠ 0 ∧ ∀ x, v x < v d → P t (ζ + x) (θ + z () * x) ∈ T}
  have hW : valLang.IsDefinableSetOver (D : Set K) W := by
    have hξ' : C.ξ ∈ valLang.dcl K (D : Set K) := (valLang.dcl K).le_closure _ hξD
    have hr' : r ∈ valLang.dcl K (D : Set K) := (valLang.dcl K).le_closure _ hr
    have hPT {X : Type u} [PlotSpace valLang K X] {f : X → Fin m × Fin n → K} {g h : X → K}
        (hf : valLang.DefinableOver (D : Set K) f) (hg : valLang.DefinableOver (D : Set K) g)
        (hh : valLang.DefinableOver (D : Set K) h) :
        valLang.DefinableOver (D : Set K) fun x => P (f x) (g x) (h x) ∈ T := by
      refine DefinableOver.comp hT (.pi fun p => ?_)
      obtain ⟨i | i, l⟩ := p
      · exact (DefinableOver.apply (i, l)).comp hf
      · fin_cases i
        · exact DefinableOver.comp ((hlab l).mono hD) hg
        · exact DefinableOver.comp ((hlab l).mono hD) hh
    refine .exists_tuple (.and ?_ (.exists_elem (.exists_elem (.exists_elem (.and ?_ (.and ?_
      (.and ?_ (.forall_elem (.imp ?_ (hPT ?_ ?_ ?_))))))))))
    · exact DefinableOver.comp ((definableOver_range (BP := BP) (α := Fin m)).mono (hEb.trans hD))
        .snd
    · fun_prop (disch := assumption)
    · fun_prop (disch := assumption)
    · exact .not (.eq (by fun_prop) .zero)
    all_goals fun_prop
  have hWfin : W.Finite := by
    refine (hfin.preimage (f := fun z : Unit → K => z ())
      fun z _ z' _ h => funext fun _ => h).subset ?_
    rintro z ⟨_, ⟨t, rfl⟩, ζ, θ, d, h₁, h₂, h₃, h₄⟩
    exact ⟨t, ζ, θ, v d, h₁, h₂, (Valuation.ne_zero_iff _).2 h₃,
      fun x hx => (hP _ _ _).1 (h₄ x hx)⟩
  have hlW : (fun _ => C.l) ∈ W := by
    let G : Subfield K := B.adj {C.ξ, C.η, C.l}
    let G' : Subfield K := B.adj {C.ξ, C.η, C.l, C.ζ}
    have hEG : B.Eb ≤ G := B.Eb_le_adj _
    have hDG : D ≤ G := B.adj_mono (by
      rintro z (rfl | rfl)
      exacts [B.mem_adj (by simp), B.mem_adj (by simp)])
    have hGG' : G ≤ G' := B.adj_mono (by
      rintro z (rfl | rfl | rfl)
      exacts [B.mem_adj (by simp), B.mem_adj (by simp), B.mem_adj (by simp)])
    have hlG : C.l ∈ G := B.mem_adj (by simp)
    have hξG : C.ξ ∈ G := B.mem_adj (by simp)
    have hζG' : C.ζ ∈ G' := B.mem_adj (by simp)
    have hζ₀ : Near B.Eb C.ζ 0 := (C.near_ζ.mono hEG).trans C.near_ξ
    have hθ₀ : Near G (C.l * C.ζ + (1 - C.l) * C.ξ - C.ξ) 0 := by
      have h₁ := (near_iff_sub.1 C.near_ζ).mul_zero (mem_coarse_of_mem hlG)
      rwa [show C.l * C.ζ + (1 - C.l) * C.ξ - C.ξ = C.l * (C.ζ - C.ξ) by ring]
    have hθ₁ : Near B.Eb (C.l * C.ζ + (1 - C.l) * C.ξ) 0 :=
      (near_iff_sub.2 (hθ₀.mono hEG)).trans C.near_ξ
    -- the relation between the labels of `z` and `l * z + (1 - l) * ξ`
    let V : Set (Unit → K) := {z | (lab (z ()), lab (C.l * z () + (1 - C.l) * C.ξ)) ∈ S s}
    have hV : valLang.IsDefinableSetOver (G : Set K) V := by
      have hl' : C.l ∈ valLang.dcl K (G : Set K) := (valLang.dcl K).le_closure _ hlG
      have hξ' : C.ξ ∈ valLang.dcl K (G : Set K) := (valLang.dcl K).le_closure _ hξG
      have hSs : L'.IsDefinableSetOver C.A {w : Fin 2 → M | (w 0, w 1) ∈ S s} := by
        change L'.DefinableOver _ fun w : Fin 2 → M => (w 0, w 1) ∈ S s
        exact .mem (DefinableOver.comp (hS.mono (empty_subset _))
          (.const_tuple fun i => (L'.dcl M).le_closure _ (hsA i))) (by fun_prop)
      refine definableOver_mem_of_coords (hEb.trans hEG) C.A_subset hSs
        (f := fun z : Unit → K => ![lab (z ()), lab (C.l * z () + (1 - C.l) * C.ξ)]) fun i j => ?_
      fin_cases i
      · exact DefinableOver.comp ((hlab j).mono hEG) (.apply ())
      · refine DefinableOver.comp (g := fun z : Unit → K => C.l * z () + (1 - C.l) * C.ξ)
          ((hlab j).mono hEG) ?_
        have h1 : valLang.DefinableOver (G : Set K) fun _ : Unit → K => (1 : K) := .one
        fun_prop (disch := assumption)
    have hζV : (fun _ => C.ζ) ∈ V := by
      change (lab C.ζ, lab (C.l * C.ζ + (1 - C.l) * C.ξ)) ∈ S s
      rw [hlabel _ _ _ hζ₀ C.label_ζ, hlabel _ _ _ hθ₁ C.label_mul]
      exact hsd
    obtain ⟨e, he, he₀, h⟩ := exists_ball_of_forall_near hsat hκ (B.mk_adj_lt (toFinite _))
      (hV.mono hGG') (a := fun _ => C.ζ) (fun _ => hζG') fun z hz => by
        refine (mem_iff_of_near hGG' (fun _ => hζG') hz (ideal_eq_of_near hGG' (fun _ => hζG') hz
          ?_).ge hV).2 hζV
        rw [range_const]
        refine le_trans ?_ ((isPregeometry_fcl K).one_le_rk (finite_singleton _) fun h => ?_)
        · refine (ClosureOperator.rk_le_ncard (finite_range _)).trans ?_
          rw [← image_univ]
          exact (ncard_image_le finite_univ).trans (by rw [ncard_univ, Nat.card_unique])
        · have h₁ := h rfl
          rw [fcl_eq_self] at h₁
          exact C.ζ_notMem h₁
    refine ⟨BP.tup s, mem_range_self s, C.ζ, C.l * C.ζ + (1 - C.l) * C.ξ, e, ?_, ?_, he₀,
      fun x hx => (hP _ _ _).2 ?_⟩
    · exact C.near_ζ r (hDG hr) hr₀
    · have h₁ := hθ₀ r (hDG hr) hr₀
      rwa [sub_zero] at h₁
    · have h₁ := h (fun _ => C.ζ + x) fun _ => by simpa using hx
      change (lab (C.ζ + x), lab (C.l * (C.ζ + x) + (1 - C.l) * C.ξ)) ∈ S s at h₁
      rwa [show C.l * C.ζ + (1 - C.l) * C.ξ + C.l * x =
        C.l * (C.ζ + x) + (1 - C.l) * C.ξ by ring]
  obtain ⟨y, hy, hy₁⟩ := BP.exists_one_lt
  exact mem_of_finite ⟨y, hD (hEb hy), hy₁⟩ hW hWfin hlW ()

end BigPair

end P0021
