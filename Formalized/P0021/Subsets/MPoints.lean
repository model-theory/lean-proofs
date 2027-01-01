module

public import Formalized.P0021.Subsets.SameType
public import Formalized.P0021.Subsets.Setup
import Formalized.Common.Trichotomy.StronglyMinimal
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Elements of a strongly minimal structure as points of a saturated valued field

Let `M` be a strongly minimal structure on a set of points of `K ^ n` as in `P0021.BigPair`. There
are two notions of rank: the rank in `M`, which belongs to the algebraic closure in `M`, and the
rank in `K` of the coordinates of elements of `M`, which is a transcendence degree. This file
compares them.

* `P0021.BigPair.mem_pts_of_mem_acl`: an element that is algebraic in `M` over elements with
  coordinates in an algebraically closed subfield has coordinates in this subfield.
* `P0021.BigPair.dim` is the largest rank of the coordinates of one element of `M`, the dimension of
  `M`. The rank in `K` is at most the dimension times the rank in `M` (`P0021.BigPair.rk_crds_le`).
* `P0021.BigPair.exists_tup_eq_of_near`: a point of a power of `K ^ n` that is infinitely near to a
  tuple of elements of `M` and satisfies the same polynomial relations is again a tuple of elements
  of `M`, and it satisfies the same relations that are definable in `M`.
-/

@[expose] public section

open Set Cardinal FirstOrder FirstOrder.Language FieldClosure TauCeti

universe u u' v' w'

namespace P0021

namespace BigPair

variable {K : Type u} [Field K] [ValuedField K] {κ : Cardinal.{u}} {L' : Language.{u', v'}}
  {M : Type u} [L'.Structure M] {n : ℕ} (BP : BigPair K κ L' M n)

/-! ### Coordinates -/

/-- The set of the coordinates of the elements of `A`. -/
def crds (A : Set M) : Set K := ⋃ m ∈ A, range (BP.emb m)

/-- The set of the elements of `M` with coordinates in the subfield `E'`. -/
def pts (E' : Subfield K) : Set M := {m | ∀ i, BP.emb m i ∈ E'}

/-- The coordinates of the members of a family of elements of `M`, as one tuple. -/
def tup {α : Type*} (t : α → M) : α × Fin n → K := fun p => BP.emb (t p.1) p.2

variable {BP} {A B : Set M} {m : M} {E' : Subfield K}

theorem crds_mono (h : A ⊆ B) : BP.crds A ⊆ BP.crds B := biUnion_subset_biUnion_left h

theorem crds_union : BP.crds (A ∪ B) = BP.crds A ∪ BP.crds B := biUnion_union _ _ _

theorem crds_singleton : BP.crds {m} = range (BP.emb m) := biUnion_singleton _ _

theorem crds_insert : BP.crds (insert m A) = range (BP.emb m) ∪ BP.crds A := biUnion_insert _ _ _

theorem crds_empty : BP.crds ∅ = ∅ := biUnion_empty _

theorem finite_crds (hA : A.Finite) : (BP.crds A).Finite := hA.biUnion fun _ _ => finite_range _

theorem range_tup {α : Type*} (t : α → M) : range (BP.tup t) = BP.crds (range t) := by
  ext x
  simp [tup, crds]

/-- The coordinates of the elements of `A` belong to `E'` if and only if `A` is contained in
`pts E'`. -/
theorem crds_subset_iff : BP.crds A ⊆ E' ↔ A ⊆ BP.pts E' := by
  simp only [crds, iUnion₂_subset_iff, range_subset_iff]
  rfl

theorem tup_mem {α : Type*} {t : α → M} (ht : ∀ i, t i ∈ BP.pts E') (p) : BP.tup t p ∈ E' :=
  ht p.1 p.2

theorem tup_injective {α : Type*} : Function.Injective (BP.tup : (α → M) → α × Fin n → K) :=
  fun _ _ h => funext fun i => BP.injective (funext fun j => congrFun h (i, j))

/-- Fewer than `κ` elements of `M` have fewer than `κ` coordinates. -/
theorem mk_crds_lt (hA : #A < κ) : #(BP.crds A) < κ := by
  have h : #(BP.crds A) ≤ #A * ⨆ x : A, #(range (BP.emb x.1)) := mk_biUnion_le _ _
  refine h.trans_lt (mul_lt_of_lt BP.aleph0_lt.le hA (lt_of_le_of_lt ?_ BP.aleph0_lt))
  exact ciSup_le' fun x => (finite_range (BP.emb x.1)).mk_lt_aleph0.le

/-! ### Definability in `M` and in `K` -/

/-- The theorem `definableOver_image` for relations between the members of a tuple. -/
private theorem definableOver_image_fin {k : ℕ} {S : Set (Fin k → M)} (hE : BP.E ≤ E')
    (hA : A ⊆ BP.pts E') (hS : L'.IsDefinableSetOver A S) :
    valLang.IsDefinableSetOver (E' : Set K) (BP.tup '' S) := by
  -- write `S` as a member of a family that is definable without parameters
  obtain ⟨s, c, F, hc, hF, rfl⟩ := hS.exists_family
  have hT : L'.IsDefinableSetOver (∅ : Set M) {w : Fin (s + k) → M |
      (fun i => w (Fin.natAdd s i)) ∈ F fun i => w (Fin.castAdd k i)} := by
    change L'.DefinableOver _ fun w : Fin (s + k) → M =>
      (fun i => w (Fin.natAdd s i)) ∈ F fun i => w (Fin.castAdd k i)
    fun_prop
  -- substitute the coordinates of the parameters
  have h := (BP.definable (s + k) _ hT).mono (show (BP.E : Set K) ⊆ E' from hE)
  have hc' : ∀ i j, BP.emb (c i) j ∈ valLang.dcl K (E' : Set K) := fun i j =>
    (valLang.dcl K).le_closure _ (hA (hc i) j)
  have hg : valLang.DefinableOver (E' : Set K) fun (z : Fin k × Fin n → K)
      (q : Fin (s + k) × Fin n) => Fin.addCases (motive := fun _ => K) (fun i => BP.emb (c i) q.2)
        (fun i => z (i, q.2)) q.1 := by
    refine DefinableOver.pi ?_
    rintro ⟨i, j⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using DefinableOver.const (hc' i j)
    · simp only [Fin.addCases_right]
      fun_prop
  refine (congrArg (valLang.DefinableOver (E' : Set K)) (funext fun z => propext ?_)).mp
    (DefinableOver.comp h hg)
  constructor
  · rintro ⟨x, hx, hxz⟩
    refine ⟨fun i => x (Fin.natAdd s i), ?_, funext fun q => ?_⟩
    · have h₁ : (fun i => x (Fin.castAdd k i)) = c := funext fun i =>
        BP.injective (funext fun j => by simpa using (hxz (Fin.castAdd k i) j).symm)
      have h₂ : (fun i => x (Fin.natAdd s i)) ∈ F fun i => x (Fin.castAdd k i) := hx
      rwa [h₁] at h₂
    · simpa [tup] using (hxz (Fin.natAdd s q.1) q.2).symm
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Fin.append c x, ?_, fun i j => ?_⟩
    · change (fun i => Fin.append c x (Fin.natAdd s i)) ∈
        F fun i => Fin.append c x (Fin.castAdd k i)
      simpa only [Fin.append_left, Fin.append_right] using hx
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [tup]

/-- A relation between elements of `M` that is definable in `M` over elements with coordinates in
`E'` is definable in `K` over `E'`, as a relation between the coordinates. -/
theorem definableOver_image {α : Type} [Finite α] {S : Set (α → M)} (hE : BP.E ≤ E')
    (hA : A ⊆ BP.pts E') (hS : L'.IsDefinableSetOver A S) :
    valLang.IsDefinableSetOver (E' : Set K) (BP.tup '' S) := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  have h₁ : L'.IsDefinableSetOver A {y : Fin k → M | y ∘ e ∈ S} :=
    DefinableOver.comp hS (g := fun y : Fin k → M => y ∘ e) (by fun_prop)
  have h₂ := DefinableOver.comp (definableOver_image_fin hE hA h₁)
    (g := fun (z : α × Fin n → K) (q : Fin k × Fin n) => z (e.symm q.1, q.2)) (by fun_prop)
  refine (congrArg (valLang.DefinableOver (E' : Set K)) (funext fun z => propext ?_)).mp h₂
  constructor
  · rintro ⟨y, hy, hyz⟩
    refine ⟨y ∘ e, hy, funext fun q => ?_⟩
    simpa [tup] using congrFun hyz (e q.1, q.2)
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x ∘ e.symm, by simpa [Function.comp_assoc] using hx, rfl⟩

/-- The set of the coordinates of the elements of `M` is definable over `E`. -/
theorem definableOver_range {α : Type} [Finite α] :
    valLang.IsDefinableSetOver (BP.E : Set K) (range (BP.tup : (α → M) → α × Fin n → K)) := by
  rw [← image_univ]
  exact definableOver_image le_rfl (empty_subset _) (DefinableOver.const_prop True)

/-! ### The algebraic closure in `M` -/

/-- Let `E'` be algebraically closed. An element of `M` that is algebraic in `M` over elements with
coordinates in `E'` has coordinates in `E'`. -/
theorem mem_pts_of_mem_acl [IsAlgClosed K] [IsAlgClosed E'] (hE : BP.E ≤ E') (hA : A ⊆ BP.pts E')
    (hm : m ∈ L'.acl M A) : m ∈ BP.pts E' := by
  obtain ⟨S, hS, hfin, hmS⟩ := mem_acl_iff.1 hm
  have hS := isDefinableSetOver_iff_definable₁.2 hS
  have h₁ : L'.IsDefinableSetOver A {x : Fin 1 → M | x 0 ∈ S} := by
    change L'.DefinableOver A fun x : Fin 1 → M => x 0 ∈ S
    fun_prop (disch := assumption)
  have h₂ := definableOver_image hE hA h₁
  have hfin' : (BP.tup '' {x : Fin 1 → M | x 0 ∈ S}).Finite := by
    refine Finite.image _ ((hfin.image fun m (_ : Fin 1) => m).subset fun x hx => ⟨x 0, hx, ?_⟩)
    exact funext fun i => by rw [Subsingleton.elim i 0]
  obtain ⟨a, ha, ha₁⟩ := BP.exists_one_lt
  exact fun i => mem_of_finite ⟨a, hE ha, ha₁⟩ h₂ hfin' ⟨fun _ => m, hmS, rfl⟩ (0, i)

/-! ### Rank in `M` and rank in `K` -/

variable (BP) in
/-- The dimension of `M`: the largest rank over `E` of the coordinates of an element of `M`. -/
noncomputable def dim : ℕ := sSup (range fun m => (fcl K).rk BP.E (range (BP.emb m)))

private theorem bddAbove_rk : BddAbove (range fun m => (fcl K).rk BP.E (range (BP.emb m))) := by
  refine ⟨n, ?_⟩
  rintro _ ⟨m, rfl⟩
  refine (ClosureOperator.rk_le_ncard (finite_range _)).trans ?_
  rw [← image_univ]
  exact (ncard_image_le finite_univ).trans (by simp [ncard_univ])

/-- The rank of the coordinates of an element of `M` is at most the dimension of `M`. -/
theorem rk_emb_le (hE : BP.E ≤ E') (m : M) : (fcl K).rk E' (range (BP.emb m)) ≤ BP.dim :=
  ((isPregeometry_fcl K).rk_anti (finite_range _)
    (Subset.trans hE ((fcl K).le_closure (E' : Set K)))).trans
      (le_csSup bddAbove_rk (mem_range_self m))

/-- The rank of the coordinates of finitely many elements of `M` is at most the number of these
elements times the dimension of `M`. -/
theorem rk_crds_le_ncard (hE : BP.E ≤ E') {T : Set M} (hT : T.Finite) :
    (fcl K).rk E' (BP.crds T) ≤ BP.dim * T.ncard := by
  have hc := isPregeometry_fcl K
  induction T, hT using Set.Finite.induction_on with
  | empty => simp [crds_empty, (hc.rk_eq_zero_iff finite_empty).2 (empty_subset _)]
  | @insert m T hm hT ih =>
    rw [crds_insert, hc.rk_union (finite_range _) (finite_crds hT), ncard_insert_of_notMem hm hT,
      mul_add, mul_one, add_comm]
    refine add_le_add (le_trans ?_ ih) (rk_emb_le hE m)
    exact hc.rk_anti (finite_crds hT) (subset_union_left.trans ((fcl K).le_closure _))

/-- The rank over `E'` in `K` of the coordinates of finitely many elements of `M` is at most the
dimension of `M` times the rank of these elements in `M`, over a set of elements with coordinates in
`E'`. -/
theorem rk_crds_le [IsAlgClosed K] (hE : BP.E ≤ E') (hA : A ⊆ BP.pts E') {T : Set M}
    (hT : T.Finite) : (fcl K).rk E' (BP.crds T) ≤ BP.dim * (L'.acl M).rk A T := by
  have hc := BP.sm.isPregeometry_acl
  have hK := isPregeometry_fcl K
  obtain ⟨I, hI⟩ := hc.exists_isBasisOver A T
  have hIf := hT.subset hI.subset
  rw [hc.rk_eq_ncard hIf hI]
  refine le_trans (hK.rk_mono (finite_crds hIf) ?_) (rk_crds_le_ncard hE hIf)
  -- the elements of `T` are algebraic over the basis `I`
  let E'' := fclSubfield K (E' ∪ BP.crds I)
  have hE'' : (E' : Set K) ∪ BP.crds I ⊆ E'' := (fcl K).le_closure _
  change BP.crds T ⊆ E''
  rw [crds_subset_iff]
  intro m hm
  refine mem_pts_of_mem_acl (E' := E'') (A := A ∪ I)
    (hE.trans (subset_union_left.trans hE'')) (union_subset ?_ ?_) (hI.subset_closure hm)
  · exact fun x hx i => hE'' (.inl (hA hx i))
  · exact crds_subset_iff.1 (subset_union_right.trans hE'')

/-- The coordinates of an element of `M` that is algebraic in `M` over `A` are algebraic over every
set over which the elements of `E` and the coordinates of the elements of `A` are algebraic. -/
theorem crds_subset_of_subset_acl [IsAlgClosed K] {D : Set K} (hD : (BP.E : Set K) ⊆ fcl K D)
    (hA : BP.crds A ⊆ fcl K D) {T : Set M} (hT : T ⊆ L'.acl M A) : BP.crds T ⊆ fcl K D := by
  change BP.crds T ⊆ fclSubfield K D
  rw [crds_subset_iff]
  exact fun m hm => mem_pts_of_mem_acl hD (crds_subset_iff.1 hA) (hT hm)

/-- The rank in `K` of the coordinates of finitely many elements of `M` is at most the dimension of
`M` times the rank of these elements in `M`. This is `rk_crds_le` for arbitrary sets of
parameters. -/
theorem rk_crds_le' [IsAlgClosed K] {D : Set K} (hD : (BP.E : Set K) ⊆ fcl K D)
    (hA : BP.crds A ⊆ fcl K D) {T : Set M} (hT : T.Finite) :
    (fcl K).rk D (BP.crds T) ≤ BP.dim * (L'.acl M).rk A T := by
  rw [← rk_fclSubfield (finite_crds hT)]
  exact rk_crds_le hD (crds_subset_iff.1 hA) hT

/-! ### Points that are infinitely near to elements of `M` -/

variable (BP) in
/-- The elements `m` and `m'` of `M` are infinitely near over the subfield `E'`. -/
def NearM (E' : Subfield K) (m m' : M) : Prop := ∀ i, Near E' (BP.emb m i) (BP.emb m' i)

theorem NearM.refl (m : M) : BP.NearM E' m m := fun _ => Near.refl _

theorem NearM.symm {m m' : M} (h : BP.NearM E' m m') : BP.NearM E' m' m := fun i => (h i).symm

theorem NearM.trans {m m' m'' : M} (h : BP.NearM E' m m') (h' : BP.NearM E' m' m'') :
    BP.NearM E' m m'' := fun i => (h i).trans (h' i)

theorem NearM.mono {E₀ : Subfield K} {m m' : M} (hE : E₀ ≤ E') (h : BP.NearM E' m m') :
    BP.NearM E₀ m m' := fun i => (h i).mono hE

theorem NearM.eq {m m' : M} (h : BP.NearM E' m m') (hm : m ∈ BP.pts E') (hm' : m' ∈ BP.pts E') :
    m = m' := BP.injective (funext fun i => (h i).eq (hm i) (hm' i))

/-- Let `t` be a tuple of elements of `M` with coordinates in `E'`, and let `z` be a point that is
infinitely near to `t` over `E'` and satisfies all polynomial relations over the subfield `E₀` that
hold for `t`. Then `z` is given by a tuple `t'` of elements of `M`, and `t` and `t'` satisfy the
same relations that are definable in `M` over elements with coordinates in `E₀`. -/
theorem exists_tup_eq_of_near [IsAlgClosed K] {α : Type} [Finite α] {E₀ : Subfield K}
    (h₀ : BP.E ≤ E₀) (hE : E₀ ≤ E') {t : α → M} (ht : ∀ i, t i ∈ BP.pts E') {z : α × Fin n → K}
    (hz : ∀ p, Near E' (z p) (BP.tup t p)) (hid : ideal E₀ (BP.tup t) ≤ ideal E₀ z) :
    ∃ t' : α → M, BP.tup t' = z ∧ ∀ (A : Set M) (S : Set (α → M)), A ⊆ BP.pts E₀ →
      L'.IsDefinableSetOver A S → (t' ∈ S ↔ t ∈ S) := by
  have key {S : Set (α × Fin n → K)} (hS : valLang.IsDefinableSetOver (E₀ : Set K) S) :
      z ∈ S ↔ BP.tup t ∈ S := mem_iff_of_near hE (tup_mem ht) hz hid hS
  obtain ⟨t', rfl⟩ := (key (definableOver_range.mono (show (BP.E : Set K) ⊆ E₀ from h₀))).2
    (mem_range_self t)
  refine ⟨t', rfl, fun A S hA hS => ?_⟩
  have h := key (definableOver_image h₀ hA hS)
  rwa [tup_injective.mem_set_image, tup_injective.mem_set_image] at h

/-- Over every small subfield there is an element of `M` whose coordinates have the largest
possible rank. -/
theorem exists_rk_emb_eq [IsAlgClosed K] (hE : BP.E ≤ E') (hE' : #E' < κ) :
    ∃ m, (fcl K).rk E' (range (BP.emb m)) = BP.dim := by
  have := BP.isAlgClosed_E
  have := BP.sm.1
  obtain ⟨m₀, hm₀⟩ := Nat.sSup_mem (range_nonempty _) (bddAbove_rk (BP := BP))
  change (fcl K).rk BP.E (range (BP.emb m₀)) = BP.dim at hm₀
  -- a generic point near `m₀` over a larger field
  let E'' := fclSubfield K (E' ∪ BP.crds {m₀})
  have hE'' : (E' : Set K) ∪ BP.crds {m₀} ⊆ E'' := (fcl K).le_closure _
  have hE₁ : E' ≤ E'' := fun x hx => hE'' (.inl hx)
  have hκ : #E'' < κ := mk_fclSubfield_lt BP.aleph0_lt
    ((mk_union_le _ _).trans_lt (add_lt_of_lt BP.aleph0_lt.le hE'
      (mk_crds_lt ((finite_singleton m₀).mk_lt_aleph0.trans BP.aleph0_lt))))
  let t : Fin 1 → M := fun _ => m₀
  have ht (i) : t i ∈ BP.pts E'' :=
    crds_subset_iff.1 (subset_union_right.trans hE'') (mem_singleton m₀)
  obtain ⟨z, hz, hzid, hzr⟩ := exists_near_generic BP.isMonster.isSaturated BP.aleph0_lt.le
    (hE.trans hE₁) hκ (tup_mem ht) (c := ideal BP.E (BP.tup t)) le_rfl
  obtain ⟨t', rfl, -⟩ := exists_tup_eq_of_near le_rfl (hE.trans hE₁) ht hz hzid.ge
  have h₁ := height_ideal_add_rk BP.E (BP.tup t)
  have h₂ : range t = {m₀} := range_const
  have h₃ : range t' = {t' 0} := by
    ext x
    simp [Fin.exists_fin_one, eq_comm]
  rw [range_tup, h₂, crds_singleton, hm₀] at h₁
  rw [range_tup, h₃, crds_singleton] at hzr
  refine ⟨t' 0, le_antisymm (rk_emb_le hE _) ?_⟩
  refine le_trans ?_ ((isPregeometry_fcl K).rk_anti (finite_range _)
    (Subset.trans hE₁ ((fcl K).le_closure (E'' : Set K))))
  have h₄ := h₁.trans hzr.symm
  lift (ideal BP.E (BP.tup t)).height to ℕ using
    (ideal BP.E (BP.tup t)).height_ne_top (Ideal.IsPrime.ne_top inferInstance) with p
  norm_cast at h₄
  omega

/-- The dimension of `M` is positive. -/
theorem dim_pos : 0 < BP.dim := by
  have := BP.isAlgClosed_E
  by_contra h
  -- otherwise all elements of `M` have coordinates in `E`
  have h₁ (m : M) (i : Fin n) : BP.emb m i ∈ BP.E := by
    have h₂ : (fcl K).rk BP.E (range (BP.emb m)) = 0 := by
      have := rk_emb_le (BP := BP) le_rfl m
      omega
    have h₃ := ((isPregeometry_fcl K).rk_eq_zero_iff (finite_range _)).1 h₂
    rw [fcl_eq_self] at h₃
    exact h₃ (mem_range_self i)
  have h₂ : #M ≤ #(Fin n → BP.E) := mk_le_of_injective (f := fun m i => ⟨BP.emb m i, h₁ m i⟩)
    fun m m' h => BP.injective (funext fun i => congrArg Subtype.val (congrFun h i))
  have h₃ : #(Fin n → BP.E) < κ := by
    have : Infinite BP.E := IsAlgClosed.instInfinite
    refine lt_of_le_of_lt ?_ BP.mk_E_lt
    simpa using Cardinal.power_nat_le (n := n) (aleph0_le_mk BP.E)
  exact BP.acl_ne_univ univ (mk_univ.trans_lt (h₂.trans_lt h₃))
    (univ_subset_iff.1 ((L'.acl M).le_closure univ))

end BigPair

end P0021
