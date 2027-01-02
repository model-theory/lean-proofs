module

public import Formalized.Common.Generic.Points
public import Mathlib.Data.Matrix.Mul
import Formalized.Common.Generic.Nhds
import Formalized.Common.SaturatedDefinable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Infinitesimal neighbourhoods

Let `K` be a saturated o-minimal expansion of an ordered field, and `D` a set of parameters. The
infinitesimal neighbourhood `mon L D a` of a point `a` over `D` is the set of all points `x` such
that every coordinate of `x - a` has an absolute value that is smaller than every positive element
of the definable closure of `D`.

It takes the place of the phrase "for all `x` that are sufficiently near `a`". Suppose that the
coordinates of `a` are definable over `D`. Then every neighbourhood of `a` that is definable over
`D` contains `mon L D a` (`mon_subset`), and a function that is definable over `D` and continuous at
`a` maps `mon L D a` to `mon L D (f a)` (`map_mem_mon`). So no neighbourhood has to be named. If `D`
has fewer than `κ` elements, then `mon L D a` is open by saturation (`IsBig.isOpen_mon`), and so it
has many generic points (`IsBig.exists_mem_mon_isGen`).

If `c` is generic over `D` and `D'` is a larger set over which `c` is definable, then all points of
`mon L D' c` have the same properties over `D` as `c` (`IsGen.of_mem_mon`).
-/

@[expose] public section

open Set Filter Topology Cardinal CoordSpace

universe u v w

namespace FirstOrder.Language

section Defs

variable (L : Language.{u, v}) {K : Type w} [Field K] [LinearOrder K] [TopologicalSpace K]
  [L.Structure K] {X : Type w} [AddCommGroup X] [Module K X] [TopologicalSpace X] [CoordSpace K X]

/-- The infinitesimal neighbourhood of the point `a` over `D`: the set of all points `x` such that
all coordinates of `x - a` are smaller in absolute value than every positive element of the
definable closure of `D`. -/
def mon (D : Set K) (a : X) : Set X :=
  {x | ∀ ε ∈ L.dcl K D, 0 < ε → ∀ i, |coord K (x - a) i| < ε}

end Defs

section Rules

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [TopologicalSpace K]
  [L.Structure K] {X Y : Type w} [AddCommGroup X] [Module K X] [TopologicalSpace X]
  [CoordSpace K X] [AddCommGroup Y] [Module K Y] [TopologicalSpace Y] [CoordSpace K Y]
  {D D' : Set K} {x a c : X} {y b : Y}

/-- The infinitesimal neighbourhoods of `a` are the translates of those of `0`. -/
theorem mem_mon_iff_sub_mem : x ∈ mon L D a ↔ x - a ∈ mon L D (0 : X) := by
  simp [mon]

/-- The infinitesimal neighbourhoods of `a` are the translates of those of `0`. -/
theorem add_mem_mon_iff : a + x ∈ mon L D a ↔ x ∈ mon L D (0 : X) := by
  simp [mon]

/-- Infinitesimal neighbourhoods become smaller if the set of parameters becomes larger. -/
theorem mon_subset_mon (h : D ⊆ L.dcl K D') (a : X) : mon L D' a ⊆ mon L D a := fun _ hx ε hε =>
  hx ε (dcl_subset_dcl h hε)

/-- The infinitesimal neighbourhood of a pair is a product. -/
theorem prodMk_mem_mon_iff : (x, y) ∈ mon L D (a, b) ↔ x ∈ mon L D a ∧ y ∈ mon L D b := by
  constructor
  · exact fun h => ⟨fun ε hε h₀ i => h ε hε h₀ (.inl i), fun ε hε h₀ i => h ε hε h₀ (.inr i)⟩
  · rintro ⟨h₁, h₂⟩ ε hε h₀ (i | i)
    · exact h₁ ε hε h₀ i
    · exact h₂ ε hε h₀ i

/-- The negative of an infinitesimal point is infinitesimal. -/
theorem neg_mem_mon (hx : x ∈ mon L D (0 : X)) : -x ∈ mon L D (0 : X) := fun ε hε h₀ i => by
  simpa using hx ε hε h₀ i

variable [IsStrictOrderedRing K]

/-- A point belongs to its infinitesimal neighbourhoods. -/
theorem mem_mon_self (a : X) : a ∈ mon L D a := fun ε _ h₀ i => by simpa using h₀

variable [DefinableField L K]

/-- The sum of points that are infinitesimally near `a` and `c` is infinitesimally near `a + c`. -/
theorem add_mem_mon {x' : X} (hx : x ∈ mon L D a) (hx' : x' ∈ mon L D c) :
    x + x' ∈ mon L D (a + c) := by
  intro ε hε h₀ i
  have hε' : ε / (1 + 1) ∈ L.dcl K D := DefinableOver.mem_dcl (by fun_prop (disch := assumption))
  have h₁ := hx _ hε' (by positivity) i
  have h₂ := hx' _ hε' (by positivity) i
  rw [add_sub_add_comm, coord_add, Pi.add_apply]
  calc _ < ε / (1 + 1) + ε / (1 + 1) := (abs_add_le _ _).trans_lt (add_lt_add h₁ h₂)
    _ = ε := by field_simp

/-- The infinitesimal points are closed under subtraction. -/
theorem sub_mem_mon {x' : X} (hx : x ∈ mon L D (0 : X)) (hx' : x' ∈ mon L D (0 : X)) :
    x - x' ∈ mon L D (0 : X) := by
  simpa [sub_eq_add_neg] using add_mem_mon hx (neg_mem_mon hx')

/-- A point near an infinitesimal point is infinitesimal. -/
theorem mem_mon_zero_of_mem_mon {x' : X} (hD : D ⊆ L.dcl K D') (hx : x ∈ mon L D (0 : X))
    (hx' : x' ∈ mon L D' x) : x' ∈ mon L D (0 : X) := by
  simpa using add_mem_mon hx (mon_subset_mon hD _ (mem_mon_iff_sub_mem.1 hx'))

/-- The multiples of an infinitesimal point by natural numbers are infinitesimal. -/
theorem nsmul_mem_mon (hx : x ∈ mon L D (0 : X)) (j : ℕ) : j • x ∈ mon L D (0 : X) := by
  induction j with
  | zero => simpa using mem_mon_self (0 : X)
  | succ j ih =>
    rw [succ_nsmul, ← add_zero (0 : X)]
    exact add_mem_mon ih hx

omit [DefinableField L K] in
/-- An infinitesimal point is divisible by every positive natural number in the group of the
infinitesimal points. -/
theorem exists_nsmul_eq (hx : x ∈ mon L D (0 : X)) {N : ℕ} (hN : N ≠ 0) :
    ∃ x' ∈ mon L D (0 : X), N • x' = x := by
  have hN' : (N : K) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hN₁ : (1 : K) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
  refine ⟨(N : K)⁻¹ • x, fun ε hε h₀ i => ?_, ?_⟩
  · have h₁ : |coord K x i| < ε := by simpa using hx ε hε h₀ i
    have h₂ : |(N : K)⁻¹ * coord K x i| ≤ |coord K x i| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hN₁)
    simpa using h₂.trans_lt h₁
  · rw [← Nat.cast_smul_eq_nsmul K, smul_smul, mul_inv_cancel₀ hN', one_smul]

/-- The infinitesimal vectors are closed under multiplication by matrices whose entries are bounded
by a natural number. -/
theorem mulVec_mem_mon {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I J K} {n : J → K} (hn : n ∈ mon L D (0 : J → K)) {C : ℕ}
    (hA : ∀ i j, |A i j| ≤ C) : A.mulVec n ∈ mon L D (0 : I → K) := by
  intro ε hε h₀ i
  have hN : ((Fintype.card J * C : ℕ) : K) ∈ L.dcl K D := natCast_mem_dcl _
  have hε' : ε / ((Fintype.card J * C : ℕ) + 1) ∈ L.dcl K D :=
    DefinableOver.mem_dcl (by fun_prop (disch := assumption))
  have h₁ : 0 < ε / ((Fintype.card J * C : ℕ) + 1) := by positivity
  have h₂ : ∀ j, |n j| ≤ ε / ((Fintype.card J * C : ℕ) + 1) := fun j => by
    simpa using (hn _ hε' h₁ j).le
  simp only [sub_zero, coord_pi]
  calc |∑ j, A i j * n j| ≤ ∑ j, |A i j * n j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : J, (C : K) * (ε / ((Fintype.card J * C : ℕ) + 1)) :=
        Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul (hA i j) (h₂ j) (abs_nonneg _) (Nat.cast_nonneg C)
    _ = ((Fintype.card J * C : ℕ) : K) * (ε / ((Fintype.card J * C : ℕ) + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
    _ < ((Fintype.card J * C : ℕ) + 1) * (ε / ((Fintype.card J * C : ℕ) + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one _) h₁
    _ = ε := mul_div_cancel₀ _ (by positivity)

end Rules

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {κ : Cardinal.{w}}

variable {X Y : Type w} [AddCommGroup X] [Module K X] [TopologicalSpace X] [CoordSpace K X]
  [AddCommGroup Y] [Module K Y] [TopologicalSpace Y] [CoordSpace K Y]
  [PlotSpace L K X] [PlotSpace L K Y] [DefinableCoord L K X] [DefinableCoord L K Y]
  {D D' : Set K} {x a : X} {y : Y}

omit [TopologicalSpace K] [OrderTopology K] [L.IsOMinimal K] [DefinableField L K] in
/-- Fewer than `κ` positive elements have a positive lower bound that is smaller than all of
them. -/
theorem IsBig.exists_pos_forall_lt (hK : IsBig L K κ) {S : Set K} (hS : #S < κ)
    (h : ∀ c ∈ S, 0 < c) : ∃ η > 0, ∀ c ∈ S, η < c := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
  · exact ⟨1, one_pos, by simp⟩
  have h₀ : (0 : K) ∈ L.dcl K Set.univ := (L.dcl K).le_closure _ (mem_univ 0)
  obtain ⟨v, hv⟩ := hK.isSaturated.exists_forall_mem hK.aleph0_lt.le hS (n := 1)
    (S := fun c => {v | 0 < v 0 ∧ v 0 < c.1}) (fun c => by
      have hc : c.1 ∈ L.dcl K Set.univ := (L.dcl K).le_closure _ (mem_univ c.1)
      have h₁ : L.DefinableOver (Set.univ : Set K) fun v : Fin 1 → K => 0 < v 0 ∧ v 0 < c.1 := by
        fun_prop (disch := assumption)
      exact definableOver_iff_definable.1 h₁) fun s => by
    -- finitely many positive elements have a positive lower bound
    obtain ⟨η, hη, h'⟩ : ∃ η > 0, ∀ c ∈ s, η < c.1 := by
      classical
      induction s using Finset.induction_on with
      | empty => exact ⟨1, one_pos, by simp⟩
      | insert c s _ ih =>
        obtain ⟨η, hη, h'⟩ := ih
        obtain ⟨η', hη', hlt⟩ := exists_between (lt_min hη (h c.1 c.2))
        refine ⟨η', hη', fun d hd => ?_⟩
        rcases Finset.mem_insert.1 hd with rfl | hd
        · exact hlt.trans_le (min_le_right _ _)
        · exact (hlt.trans_le (min_le_left _ _)).trans (h' d hd)
    exact ⟨fun _ => η, fun c hc => ⟨hη, h' c hc⟩⟩
  exact ⟨v 0, (hv ⟨c₀, hc₀⟩).1, fun c hc => (hv ⟨c, hc⟩).2⟩

omit [L.IsOMinimal K] [DefinableField L K] [PlotSpace L K X] [DefinableCoord L K X] in
/-- The infinitesimal neighbourhoods over sets with fewer than `κ` elements are open. -/
theorem IsBig.isOpen_mon (hK : IsBig L K κ) (hD : #D < κ) (a : X) : IsOpen (mon L D a) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => (mem_nhds_iff_exists_box (K := K)).2 ?_
  -- choose `η > 0` that is smaller than all the numbers `ε - |coord K (x - a) i|`
  obtain ⟨η, hη, h⟩ := hK.exists_pos_forall_lt
    (S := range fun p : {ε : L.dcl K D // 0 < ε.1} × ULift (Idx K X) =>
      p.1.1.1 - |coord K (x - a) p.2.down|) (by
        refine mk_range_le.trans_lt ?_
        rw [mk_prod, lift_id, lift_id]
        exact mul_lt_of_lt hK.aleph0_lt.le ((mk_subtype_le _).trans_lt (hK.mk_dcl_lt hD))
          ((mk_lt_aleph0 _).trans hK.aleph0_lt)) (by
        rintro _ ⟨p, rfl⟩
        exact sub_pos.2 (hx _ p.1.1.2 p.1.2 _))
  refine ⟨η, hη, fun y hy ε hε h₀ i => ?_⟩
  have h₁ := h _ ⟨(⟨⟨ε, hε⟩, h₀⟩, ⟨i⟩), rfl⟩
  have h₂ : coord K (y - a) i = coord K (y - x) i + coord K (x - a) i := by
    rw [← Pi.add_apply, ← coord_add, sub_add_sub_cancel]
  rw [h₂]
  exact (abs_add_le _ _).trans_lt (by linarith [hy i])

omit [DefinableField L K] [DefinableCoord L K X] [PlotSpace L K X] in
/-- An infinitesimal neighbourhood has points that are generic over any given set with fewer than
`κ` elements. -/
theorem IsBig.exists_mem_mon_isGen (hK : IsBig L K κ) (hD : #D < κ) (hD' : #D' < κ) (a : X) :
    ∃ x ∈ mon L D a, IsGen L D' x :=
  hK.exists_isGen hD' (hK.isOpen_mon hD a) ⟨a, mem_mon_self a⟩

omit [DefinableField L K] in
/-- An infinitesimal neighbourhood in `K^d` with `d > 0` has infinitely many points that are generic
over any given set with fewer than `κ` elements. -/
theorem IsBig.infinite_mon_isGen (hK : IsBig L K κ) (hD : #D < κ) (hD' : #D' < κ) {d : ℕ}
    (hd : 0 < d) (a : Fin d → K) : {x | x ∈ mon L D a ∧ IsGen L D' x}.Infinite := by
  intro hfin
  have h₁ : (⋃ x ∈ {x | x ∈ mon L D a ∧ IsGen L D' x}, crd x : Set K).Finite :=
    hfin.biUnion fun x _ => finite_crd x
  obtain ⟨x, hx, hgen⟩ := hK.exists_mem_mon_isGen hD (hK.mk_union_lt hD' (hK.mk_lt_of_finite h₁)) a
  have h₂ : x ∈ {x | x ∈ mon L D a ∧ IsGen L D' x} :=
    ⟨hx, hgen.mono (subset_union_left.trans ((L.dcl K).le_closure _))⟩
  exact disjoint_left.1 hgen.2.disjoint_closure_base (mem_range_self (⟨0, hd⟩ : Fin d))
    ((L.dcl K).le_closure _ (.inr (mem_biUnion h₂ (mem_range_self _))))

omit [TopologicalSpace K] [OrderTopology K] in
/-- A definable condition on positive elements that holds for some `δ > 0`, and with `δ` for all
smaller elements, holds for some positive element of the definable closure. -/
theorem exists_mem_dcl_of_pos {P : K → Prop} (hP : L.DefinableOver D P) (h : ∃ δ, 0 < δ ∧ P δ)
    (hmono : ∀ δ δ', δ' ≤ δ → P δ → P δ') : ∃ δ ∈ L.dcl K D, 0 < δ ∧ P δ := by
  obtain ⟨δ₀, hδ₀, hP₀⟩ := h
  by_cases h₁ : P 1
  · exact ⟨1, DefinableOver.mem_dcl .one, one_pos, h₁⟩
  -- the supremum `s` of all `δ` with the property `P` is definable, and `s / 2` has the property
  have hdef : L.DefinableOver (Set.univ : Set K) P := DefinableOver.mono hP (subset_univ D)
  obtain ⟨s, hs⟩ := exists_isLUB_of_definable₁ (L := L) (definableOver_iff_definable₁.1 hdef)
    ⟨δ₀, hP₀⟩ ⟨1, fun δ hδ => le_of_not_gt fun h => h₁ (hmono δ 1 h.le hδ)⟩
  have hs₀ : 0 < s := hδ₀.trans_le (hs.1 hP₀)
  have hsD : s ∈ L.dcl K D := by
    have h₂ : L.DefinableOver D fun t : K =>
      (∀ δ : K, P δ → δ ≤ t) ∧ ∀ b : K, (∀ δ : K, P δ → δ ≤ b) → t ≤ b := by fun_prop
    refine (congrArg (D.Definable₁ L) (Set.ext fun t => ?_)).mp (definableOver_iff_definable₁.1 h₂)
    exact ⟨fun h => IsLUB.unique (s := {δ | P δ}) ⟨fun δ hδ => h.1 δ hδ, fun b hb => h.2 b
      fun δ hδ => hb hδ⟩ hs, fun h => h ▸ ⟨fun δ hδ => hs.1 hδ, fun b hb => hs.2 fun δ => hb δ⟩⟩
  have hsD' : s / (1 + 1) ∈ L.dcl K D := DefinableOver.mem_dcl (by fun_prop (disch := assumption))
  have h₂ : s / (1 + 1) < s := by
    rw [one_add_one_eq_two]
    exact half_lt_self hs₀
  obtain ⟨δ, hδ, hlt⟩ := (lt_isLUB_iff hs).1 h₂
  exact ⟨_, hsD', by positivity, hmono δ _ hlt.le hδ⟩

/-- Suppose that the point `a` is definable over `D`. Then every neighbourhood of `a` that is
definable over `D` contains the infinitesimal neighbourhood of `a` over `D`. -/
theorem mon_subset (ha : crd a ⊆ L.dcl K D) {U : Set X} (hU : L.IsDefinableSetOver D U)
    (h : U ∈ 𝓝 a) : mon L D a ⊆ U := by
  -- there is a box around `a` with a side that is definable over `D` and that is contained in `U`
  obtain ⟨δ, hδD, hδ, hδU⟩ : ∃ δ ∈ L.dcl K D, 0 < δ ∧
      ∀ x : X, (∀ i, |coord K (x - a) i| < δ) → x ∈ U := by
    refine exists_mem_dcl_of_pos (P := fun δ => ∀ x : X, (∀ i, |coord K (x - a) i| < δ) → x ∈ U)
      ?_ ((mem_nhds_iff_exists_box (K := K)).1 h) fun δ δ' hδδ' hδ x hx =>
        hδ x fun i => (hx i).trans_le hδδ'
    refine .forall_point (.imp ?_ (.comp hU .snd))
    have ha' : ∀ i, coord K a i ∈ L.dcl K D := fun i => ha (coord_mem_crd a i)
    have h₁ : L.DefinableOver D fun p : K × X => coord K p.2 := DefinableOver.snd.coord
    simp only [coord_sub, Pi.sub_apply]
    fun_prop (disch := first | assumption | apply ha')
  exact fun x hx => hδU x fun i => hx δ hδD hδ i

/-- Suppose that the point `a` is definable over `D`, and that the function `f` is definable over
`D` and continuous at `a`. Then `f` maps the infinitesimal neighbourhood of `a` to the one of
`f a`. -/
theorem map_mem_mon {f : X → Y} (hf : L.DefinableOver D f) (ha : crd a ⊆ L.dcl K D)
    (hc : ContinuousAt f a) (hx : x ∈ mon L D a) : f x ∈ mon L D (f a) := by
  intro ε hε h₀
  have hfa : ∀ j, coord K (f a) j ∈ L.dcl K D := fun j =>
    dcl_union_subset ha (hf.crd_subset a) (coord_mem_crd (f a) j)
  refine mon_subset ha (U := {x | ∀ j, |coord K (f x - f a) j| < ε}) ?_
    ((mem_nhds_iff_exists_box (K := K)).2 ((continuousAt_iff_box (K := K)).1 hc ε h₀)) hx
  change L.DefinableOver D fun x : X => ∀ j, |coord K (f x - f a) j| < ε
  have h₁ : L.DefinableOver D fun x : X => coord K (f x) := hf.coord
  simp only [coord_sub, Pi.sub_apply]
  fun_prop (disch := first | assumption | apply hfa)

/-- Let `a` be generic over `D` and definable over `D'`. If a condition is definable over `D` and
holds at `a`, then it holds at all points of the infinitesimal neighbourhood of `a` over `D'`. -/
theorem IsGen.of_mem_mon (hK : IsBig L K κ) (hD : #D < κ) (ha : IsGen L D a) {P : X → Prop}
    (hP : L.DefinableOver D P) (h : P a) (hD' : D ∪ crd a ⊆ L.dcl K D') (hx : x ∈ mon L D' a) :
    P x :=
  mon_subset (subset_union_right.trans hD') (U := {x | P x})
    (DefinableOver.mono_dcl hP (subset_union_left.trans hD')) (ha.eventually hK hD hP h) hx

end FirstOrder.Language
