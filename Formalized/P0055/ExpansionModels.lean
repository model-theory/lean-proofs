module

public import Formalized.Common.ElementarilyEquivalentTuples
public import Formalized.P0055.Definable
public import Formalized.P0055.Subgroups
public import Mathlib.Algebra.Group.MinimalAxioms

/-!
# P0055: models of the theories of expansions

Let `L` be a language with a structure on `ℚ²` in which the addition, the linear order and the half
of the circle are defined by formulas without parameters (`P0055.Formulas`). Let `U` be a model of
the complete theory of this structure. Then the same formulas define on `U` an ordered abelian group
and a subset such that every nontrivial definable subgroup contains an element that turns around the
subset (`P0055.Formulas.exists_orderedGroup`).

The laws of ordered groups are universal. For them we use that any finitely many elements of `U`
have a copy in `ℚ²` which satisfies the same of finitely many given formulas
(`P0055.Formulas.exists_copy`). The lemma on three points is transferred by one formula for each
formula that defines the subgroup.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language Set

namespace P0055

/-- Formulas for the language `L` without parameters that define in `ℚ²` the addition, the linear
order `λ(v) < λ(w)` and the set of all `v` with `θ(v) < 1/2`. -/
structure Formulas (L : Language.{u, v}) [L.Structure V] where
  /-- A formula that defines the addition. -/
  add : L.Formula (Fin 3)
  /-- A formula that defines the linear order. -/
  lt : L.Formula (Fin 2)
  /-- A formula that defines one half of the circle. -/
  half : L.Formula (Fin 1)
  realize_add (x : Fin 3 → V) : add.Realize x ↔ x 0 + x 1 = x 2
  realize_lt (x : Fin 2 → V) : lt.Realize x ↔ lam (x 0) < lam (x 1)
  realize_half (x : Fin 1 → V) : half.Realize x ↔ th (x 0) < 1 / 2

theorem comp_vec_two {X Y : Type*} (a : X → Y) (i j : X) : a ∘ ![i, j] = ![a i, a j] := by
  funext t
  match t with
  | 0 => rfl
  | 1 => rfl

theorem comp_vec_three {X Y : Type*} (a : X → Y) (i j l : X) :
    a ∘ ![i, j, l] = ![a i, a j, a l] := by
  funext t
  match t with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

theorem realize_relabel_three {L : Language.{u, v}} {M : Type*} [L.Structure M] {X : Type*}
    (φ : L.Formula (Fin 3)) (a : X → M) (i j l : X) :
    (φ.relabel ![i, j, l]).Realize a ↔ φ.Realize ![a i, a j, a l] := by
  rw [Formula.realize_relabel, comp_vec_three]

namespace Formulas

variable {L : Language.{u, v}} [L.Structure V] (F : Formulas L) {U : Type w} [L.Structure U]
  [Nonempty U] [U ⊨ L.completeTheory V]

/-- Any finitely many elements of a model have a copy in `ℚ²` with the same sums, the same order and
the same equalities. -/
theorem exists_copy {k : ℕ} (c : Fin k → U) : ∃ d : Fin k → V,
    (∀ i j l, F.add.Realize ![c i, c j, c l] ↔ d i + d j = d l) ∧
      (∀ i j, F.lt.Realize ![c i, c j] ↔ lam (d i) < lam (d j)) ∧
        ∀ i j, c i = c j ↔ d i = d j := by
  have hVU : V ≅[L] U :=
    ((completeTheory.isComplete L V).models_elementarily_equivalent U V).symm
  let ψ : (Fin k × Fin k × Fin k) ⊕ ((Fin k × Fin k) ⊕ (Fin k × Fin k)) →
      L.Formula (Fin k) :=
    Sum.elim (fun p => F.add.relabel ![p.1, p.2.1, p.2.2])
      (Sum.elim (fun p => F.lt.relabel ![p.1, p.2])
        fun p => (Term.var p.1).equal (Term.var p.2))
  obtain ⟨d, hd⟩ := hVU.exists_forall_realize_iff ψ c
  refine ⟨d, fun i j l => ?_, fun i j => ?_, fun i j => ?_⟩
  · have := hd (.inl (i, j, l))
    simp only [ψ, Sum.elim_inl, Formula.realize_relabel, comp_vec_three, F.realize_add] at this
    exact this.symm
  · have := hd (.inr (.inl (i, j)))
    simp only [ψ, Sum.elim_inr, Sum.elim_inl, Formula.realize_relabel, comp_vec_two,
      F.realize_lt] at this
    exact this.symm
  · have := hd (.inr (.inr (i, j)))
    simp only [ψ, Sum.elim_inr, Formula.realize_equal, Term.realize_var] at this
    exact this.symm

omit F in
/-- If an equation or another condition can be solved for one variable in `ℚ²`, then it can be
solved in every model. -/
theorem exists_solution {k : ℕ} (ρ : L.Formula (Fin k ⊕ Unit))
    (hρ : ∀ d : Fin k → V, ∃ z, ρ.Realize (Sum.elim d fun _ => z)) (c : Fin k → U) :
    ∃ z, ρ.Realize (Sum.elim c fun _ => z) := by
  have hVU : V ≅[L] U :=
    ((completeTheory.isComplete L V).models_elementarily_equivalent U V).symm
  obtain ⟨d, hd⟩ := hVU.exists_forall_realize_iff (fun _ : Unit => ρ.iExs Unit) c
  have := hd ()
  rw [Formula.realize_iExs, Formula.realize_iExs] at this
  obtain ⟨z, hz⟩ := hρ d
  obtain ⟨i, hi⟩ := this.1 ⟨_, hz⟩
  exact ⟨i (), hi⟩

/-- The formulas define an ordered abelian group with more than one element on every model. -/
theorem exists_orderedGroup (U : Type w) [L.Structure U] [Nonempty U] [U ⊨ L.completeTheory V] :
    ∃ (_ : CommGroup U) (_ : LinearOrder U), IsOrderedMonoid U ∧ Nontrivial U ∧
      (∀ x y z : U, F.add.Realize ![x, y, z] ↔ x * y = z) ∧
        ∀ x y : U, F.lt.Realize ![x, y] ↔ x < y := by
  -- sums, the neutral element and inverses exist
  have htotal (x y : U) : ∃ z, F.add.Realize ![x, y, z] := by
    obtain ⟨z, hz⟩ := exists_solution (F.add.relabel ![.inl 0, .inl 1, .inr ()])
      (fun d => ⟨d 0 + d 1, by rw [realize_relabel_three, F.realize_add]; rfl⟩) ![x, y]
    rw [realize_relabel_three] at hz
    exact ⟨z, hz⟩
  obtain ⟨e, he⟩ : ∃ e : U, F.add.Realize ![e, e, e] := by
    obtain ⟨z, hz⟩ := exists_solution (F.add.relabel ![.inr (), .inr (), .inr ()])
      (fun d => ⟨0, by rw [realize_relabel_three, F.realize_add]; exact add_zero (0 : V)⟩)
      (Fin.elim0 : Fin 0 → U)
    rw [realize_relabel_three] at hz
    exact ⟨z, hz⟩
  have hinv (x : U) : ∃ y, F.add.Realize ![y, x, e] := by
    obtain ⟨z, hz⟩ := exists_solution (F.add.relabel ![.inr (), .inl 0, .inl 1])
      (fun d => ⟨d 1 - d 0, by
        rw [realize_relabel_three, F.realize_add]; exact sub_add_cancel (d 1) (d 0)⟩) ![x, e]
    rw [realize_relabel_three] at hz
    exact ⟨z, hz⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x : U, ¬ F.add.Realize ![x, x, x] := by
    obtain ⟨z, hz⟩ := exists_solution (F.add.relabel ![.inr (), .inr (), .inr ()]).not
      (fun d => ⟨(1, 0), by
        rw [Formula.realize_not, realize_relabel_three, F.realize_add]
        intro h
        have h : ((1, 0) : V) + (1, 0) = (1, 0) := h
        simp at h⟩) (Fin.elim0 : Fin 0 → U)
    rw [Formula.realize_not, realize_relabel_three] at hz
    exact ⟨z, hz⟩
  choose mul hmul using htotal
  choose inv hinv using hinv
  have hmul_iff {x y z : U} : F.add.Realize ![x, y, z] ↔ mul x y = z := by
    refine ⟨fun h => ?_, fun h => h ▸ hmul x y⟩
    obtain ⟨d, h₁, -, h₃⟩ := F.exists_copy ![x, y, z, mul x y]
    have h₄ : d 0 + d 1 = d 2 := (h₁ 0 1 2).1 h
    have h₅ : d 0 + d 1 = d 3 := (h₁ 0 1 3).1 (hmul x y)
    exact (h₃ 3 2).2 (h₅.symm.trans h₄)
  -- the laws of abelian groups
  have hassoc (x y z : U) : mul (mul x y) z = mul x (mul y z) := by
    obtain ⟨d, h₁, -, h₃⟩ := F.exists_copy
      ![x, y, z, mul x y, mul y z, mul (mul x y) z, mul x (mul y z)]
    have h₄ : d 0 + d 1 = d 3 := (h₁ 0 1 3).1 (hmul _ _)
    have h₅ : d 1 + d 2 = d 4 := (h₁ 1 2 4).1 (hmul _ _)
    have h₆ : d 3 + d 2 = d 5 := (h₁ 3 2 5).1 (hmul _ _)
    have h₇ : d 0 + d 4 = d 6 := (h₁ 0 4 6).1 (hmul _ _)
    exact (h₃ 5 6).2 (by rw [← h₆, ← h₄, ← h₇, ← h₅, add_assoc])
  have hcomm (x y : U) : mul x y = mul y x := by
    obtain ⟨d, h₁, -, h₃⟩ := F.exists_copy ![x, y, mul x y, mul y x]
    have h₄ : d 0 + d 1 = d 2 := (h₁ 0 1 2).1 (hmul _ _)
    have h₅ : d 1 + d 0 = d 3 := (h₁ 1 0 3).1 (hmul _ _)
    exact (h₃ 2 3).2 (by rw [← h₄, ← h₅, add_comm])
  have hone (x : U) : mul e x = x := by
    obtain ⟨d, h₁, -, h₃⟩ := F.exists_copy ![e, x, mul e x]
    have h₄ : d 0 + d 0 = d 0 := (h₁ 0 0 0).1 he
    have h₅ : d 0 + d 1 = d 2 := (h₁ 0 1 2).1 (hmul _ _)
    exact (h₃ 2 1).2 (by rw [← h₅, add_eq_right.1 h₄, zero_add])
  let _ : Mul U := ⟨mul⟩
  let _ : Inv U := ⟨inv⟩
  let _ : One U := ⟨e⟩
  let _ : CommGroup U :=
    { Group.ofLeftAxioms hassoc hone fun x => hmul_iff.1 (hinv x) with mul_comm := hcomm }
  have hmul_iff {x y z : U} : F.add.Realize ![x, y, z] ↔ x * y = z := hmul_iff
  -- the laws of linear orders
  let lt (x y : U) : Prop := F.lt.Realize ![x, y]
  have hirrefl (x : U) : ¬ lt x x := by
    obtain ⟨d, -, h₂, -⟩ := F.exists_copy ![x]
    exact fun h => lt_irrefl _ ((h₂ 0 0).1 h)
  have htrans (x y z : U) (h : lt x y) (h' : lt y z) : lt x z := by
    obtain ⟨d, -, h₂, -⟩ := F.exists_copy ![x, y, z]
    exact (h₂ 0 2).2 (((h₂ 0 1).1 h).trans ((h₂ 1 2).1 h'))
  have htri (x y : U) (h : ¬ lt x y) (h' : ¬ lt y x) : x = y := by
    obtain ⟨d, -, h₂, h₃⟩ := F.exists_copy ![x, y]
    exact (h₃ 0 1).2 (lam_injective (le_antisymm (not_lt.1 fun hd => h' ((h₂ 1 0).2 hd))
      (not_lt.1 fun hd => h ((h₂ 0 1).2 hd))))
  have hmono (x y z : U) (h : lt x y) : lt (x * z) (y * z) := by
    obtain ⟨d, h₁, h₂, -⟩ := F.exists_copy ![x, y, z, x * z, y * z]
    have h₄ : d 0 + d 2 = d 3 := (h₁ 0 2 3).1 (hmul_iff.2 rfl)
    have h₅ : d 1 + d 2 = d 4 := (h₁ 1 2 4).1 (hmul_iff.2 rfl)
    refine (h₂ 3 4).2 ?_
    rw [← h₄, ← h₅, map_add, map_add]
    exact add_lt_add_left ((h₂ 0 1).1 h) _
  have : IsStrictTotalOrder U lt := { trichotomous := htri, irrefl := hirrefl, trans := htrans }
  have := Classical.decRel lt
  let _ : LinearOrder U := linearOrderOfSTO lt
  have hO : IsOrderedMonoid U :=
    { mul_le_mul_left := by
        rintro a b (rfl | h) c
        · exact le_rfl
        · exact Or.inr (hmono a b c h) }
  exact ⟨inferInstance, inferInstance, hO, ⟨x₀, e, by rintro rfl; exact hx₀ he⟩,
    fun _ _ _ => hmul_iff, fun _ _ => Iff.rfl⟩

/-! ### The lemma on three points -/

section Turning

variable {β : Type*} (ψ : L.Formula (β ⊕ Fin 1)) {n : ℕ}

omit F [L.Structure V] in
variable {ψ} in
/-- Substitution of bound variables in a formula. -/
theorem realize_relabel_zero {γ : Type*} {M : Type*} [L.Structure M] (χ : L.Formula γ)
    (g : γ → β ⊕ Fin n) (c : β → M) (xs : Fin n → M) :
    (show L.BoundedFormula β n from BoundedFormula.relabel (k := 0) g χ).Realize c xs ↔
      χ.Realize (Sum.elim c xs ∘ g) := by
  exact (BoundedFormula.realize_relabel (n := 0)).trans
    (iff_of_eq (congrArg (BoundedFormula.Realize χ (Sum.elim c xs ∘ g)) (Subsingleton.elim _ _)))

/-- The formula `ψ(c, xᵢ)`, where `xᵢ` is a bound variable. -/
def memB (i : Fin n) : L.BoundedFormula β n :=
  BoundedFormula.relabel (k := 0) (Sum.elim Sum.inl fun _ => Sum.inr i) ψ

/-- The formula `xᵢ + xⱼ = xₖ` in bound variables. -/
def addB (i j k : Fin n) : L.BoundedFormula β n :=
  BoundedFormula.relabel (k := 0) ![Sum.inr i, Sum.inr j, Sum.inr k] F.add

/-- The formula which says that the bound variable `xᵢ` lies in the first half of the circle. -/
def halfB (i : Fin n) : L.BoundedFormula β n :=
  BoundedFormula.relabel (k := 0) (fun _ => Sum.inr i) F.half

variable {M : Type*} [L.Structure M] (c : β → M) (xs : Fin n → M)

omit F [L.Structure V] in
theorem realize_memB (i : Fin n) :
    (memB ψ i).Realize c xs ↔ ψ.Realize (Sum.elim c fun _ => xs i) := by
  refine (realize_relabel_zero ψ _ c xs).trans ?_
  rw [Sum.comp_elim]
  rfl

theorem realize_addB (i j k : Fin n) :
    (F.addB i j k).Realize c xs ↔ F.add.Realize ![xs i, xs j, xs k] := by
  refine (realize_relabel_zero F.add _ c xs).trans ?_
  rw [comp_vec_three]
  rfl

theorem realize_halfB (i : Fin n) :
    (F.halfB i).Realize c xs ↔ F.half.Realize fun _ => xs i :=
  realize_relabel_zero F.half _ c xs

open scoped FirstOrder in
/-- A formula in the variables `c` which says that the lemma on three points holds for the set that
is defined by `ψ(c, x)`, if this set is a subgroup. -/
def turnB : L.Formula β :=
  show L.BoundedFormula β 0 from
    (∀' ∀' ∀' (memB ψ 0 ⟹ memB ψ 1 ⟹ F.addB 2 1 0 ⟹ memB ψ 2)) ⟹
      (∃' (memB ψ 0 ⊓ ∼(F.addB 0 0 0))) ⟹
        ∃' (memB ψ 0 ⊓ ∀' ∀' ∀' (F.addB 1 0 2 ⟹ F.addB 2 0 3 ⟹
          ((F.halfB 1 ⊔ (F.halfB 2 ⊔ F.halfB 3)) ⊓ ∼(F.halfB 1 ⊓ (F.halfB 2 ⊓ F.halfB 3)))))

theorem realize_turnB : (F.turnB ψ).Realize c ↔
    ((∀ x y z : M, ψ.Realize (Sum.elim c fun _ => x) → ψ.Realize (Sum.elim c fun _ => y) →
        F.add.Realize ![z, y, x] → ψ.Realize (Sum.elim c fun _ => z)) →
      (∃ g : M, ψ.Realize (Sum.elim c fun _ => g) ∧ ¬ F.add.Realize ![g, g, g]) →
      ∃ t : M, ψ.Realize (Sum.elim c fun _ => t) ∧
        ∀ x y z : M, F.add.Realize ![x, t, y] → F.add.Realize ![y, t, z] →
          (F.half.Realize (fun _ => x) ∨ F.half.Realize (fun _ => y) ∨
            F.half.Realize fun _ => z) ∧
          ¬ (F.half.Realize (fun _ => x) ∧ F.half.Realize (fun _ => y) ∧
            F.half.Realize fun _ => z)) := by
  simp only [turnB, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_not, realize_memB, realize_addB, realize_halfB]
  exact Iff.rfl

/-- The lemma on three points in `ℚ²`. -/
theorem realize_turnB_V (c : β → V) : (F.turnB ψ).Realize c := by
  have hadd (x y z : V) : F.add.Realize ![x, y, z] ↔ x + y = z := F.realize_add _
  have hhalf (x : V) : (F.half.Realize fun _ => x) ↔ th x < 1 / 2 := F.realize_half _
  rw [realize_turnB]
  simp only [hadd, hhalf]
  rintro hsub ⟨g, hg, hg0⟩
  obtain ⟨t, ht, ht'⟩ := exists_triple (S := {x : V | ψ.Realize (Sum.elim c fun _ => x)})
    (fun x hx y hy => hsub x y (x + -y) hx hy (by simp)) hg (by simpa using hg0)
  refine ⟨t, ht, ?_⟩
  rintro x _ _ rfl rfl
  exact ht' x

end Turning

/-- **The lemma on three points in the models.** Let the group structure on the model `U` be given
by the formula for the addition. Every nontrivial definable subgroup of `U` contains an element that
turns around the set that is given by the formula for the half of the circle. -/
theorem exists_turnsAround [CommGroup U]
    (hadd : ∀ x y z : U, F.add.Realize ![x, y, z] ↔ x * y = z) {S : Set U}
    (hS : (univ : Set U).Definable₁ L S) (hsub : ∀ x ∈ S, ∀ y ∈ S, x * y⁻¹ ∈ S) {g : U} (hg : g ∈ S)
    (hg1 : g ≠ 1) : ∃ t ∈ S, TurnsAround {x | F.half.Realize fun _ => x} t := by
  obtain ⟨A, -, hA⟩ := definable_iff_finitely_definable.1 hS
  obtain ⟨ψ, hψ⟩ := definable_iff_exists_formula_sum.1 hA
  have key (x : U) : ψ.Realize (Sum.elim (fun a : (A : Set U) => (a : U)) fun _ => x) ↔ x ∈ S :=
    (Set.ext_iff.1 hψ fun _ => x).symm
  have hVU : V ≅[L] U :=
    ((completeTheory.isComplete L V).models_elementarily_equivalent U V).symm
  obtain ⟨d, hd⟩ := hVU.exists_forall_realize_iff (fun _ : Unit => F.turnB ψ)
    fun a : (A : Set U) => (a : U)
  have h := (F.realize_turnB ψ _).1 ((hd ()).1 (F.realize_turnB_V ψ d))
  simp only [key, hadd] at h
  obtain ⟨t, ht, ht'⟩ := h (fun x y z hx hy hz => by
    rw [eq_mul_inv_of_mul_eq hz]; exact hsub x hx y hy) ⟨g, hg, by simpa using hg1⟩
  exact ⟨t, ht, fun x => ht' x _ _ rfl rfl⟩

end Formulas

end P0055
