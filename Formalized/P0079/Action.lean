module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.RepresentationTheory.Basic
public import Formalized.P0079.Field

/-!
# P0079: groups that act by isometries on spaces with an alternating form

Let `G` be a group. This file is about vector spaces over the field `k` with two elements with an
alternating bilinear form `B`, which may be degenerate, and an action of `G` by linear isometries
(`FormAction`). A symplectic space with one automorphism is the case `G = ℤ`, a symplectic space
with `n` commuting automorphisms is the case `G = ℤⁿ`, and the case of the trivial group is a
symplectic space without further structure. The group need not be commutative.

* Linear expressions in unknown elements have coefficients in the group algebra `k[G]`, which acts
  on the space (`FormAction.op`, `FormAction.form`). The operator of `p` is adjoint to the operator
  of `bar p`, where `bar` is the linear map with `bar g = g⁻¹` (`FormAction.B_op_left`).
* A *pattern* is a finite list of linear equations `ℓ(u) = 0` and of conditions
  `B (ℓ(u)) (m(u)) = γ` for a finite tuple `u` (`FormAction.Pattern`). Patterns can be renamed
  along maps of the unknowns (`FormAction.Pattern.map`) and combined
  (`FormAction.Pattern.union`, `FormAction.Pattern.iUnion`).
* The schemes (D) (`FormAction.SchemeD`) and (O) (`FormAction.SchemeO`) axiomatize the model
  companion of the theory of infinite nondegenerate spaces with an action of `G`.
-/

@[expose] public noncomputable section

open MonoidAlgebra

namespace P0079

/-- An alternating bilinear form on a vector space over the field with two elements, together with
an action of the group `G` by linear isometries. -/
structure FormAction (G : Type*) [Group G] (V : Type*) [AddCommGroup V] [Module k V] where
  /-- The bilinear form. -/
  B : V →ₗ[k] V →ₗ[k] k
  /-- The action of the group. -/
  ρ : Representation k G V
  /-- The form is alternating. -/
  alt : ∀ v, B v v = 0
  /-- The elements of the group preserve the form. -/
  isometry : ∀ g v w, B (ρ g v) (ρ g w) = B v w

/-- The linear map of the group algebra into itself with `bar g = g⁻¹`. -/
def bar {G : Type*} [Group G] (p : k[G]) : k[G] :=
  mapDomain (fun g => g⁻¹) p

section Bar

variable {G : Type*} [Group G]

@[simp]
theorem bar_zero : bar (0 : k[G]) = 0 :=
  mapDomain_zero _

theorem bar_add (p q : k[G]) : bar (p + q) = bar p + bar q :=
  mapDomain_add _ p q

theorem bar_single (g : G) (c : k) : bar (single g c) = single g⁻¹ c :=
  mapDomain_single

@[simp]
theorem bar_bar (p : k[G]) : bar (bar p) = p := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [bar_add, bar_add, hp, hq]
  | single g c => rw [bar_single, bar_single, inv_inv]

end Bar

namespace FormAction

variable {G : Type*} [Group G] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- The form is nondegenerate: every nonzero vector has the value `1` with some vector. -/
def Nondegenerate (F : FormAction G V) : Prop := ∀ v, v ≠ 0 → ∃ w, F.B v w = 1

/-- The group algebra acts on the space. -/
def op (F : FormAction G V) : k[G] →ₐ[k] Module.End k V := F.ρ.asAlgebraHom

/-- The value of the linear expression `∑ j, ℓ j • x j` with coefficients `ℓ j` in the group
algebra. -/
def form (F : FormAction G V) {κ : Type} [Fintype κ] (ℓ : κ → k[G]) (x : κ → V) : V :=
  ∑ j, F.op (ℓ j) (x j)

/-- Scheme (D). A system of linear equations `∑ j, A i j • x j = a i` has a solution unless it is
refuted by a solution `z` of the adjoint homogeneous system with `∑ i, B (a i) (z i) = 1`. -/
def SchemeD (F : FormAction G V) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (A : ι → κ → k[G]) (a : ι → V),
    (∃ x : κ → V, ∀ i, F.form (A i) x = a i) ∨
      ∃ z : ι → V, (∀ j, F.form (fun i => bar (A i j)) z = 0) ∧ ∑ i, F.B (a i) (z i) = 1

/-- A homogeneous pattern in the unknowns `u j`, `j : κ`: finitely many linear equations `ℓ(u) = 0`
and finitely many conditions `B (ℓ(u)) (m(u)) = γ`. -/
structure Pattern (G : Type*) (κ : Type) where
  /-- The equations. -/
  eqs : Set (κ → k[G])
  /-- The prescribed values of the form. -/
  vals : Set ((κ → k[G]) × (κ → k[G]) × k)
  eqs_finite : eqs.Finite
  vals_finite : vals.Finite

/-- The tuple `u` satisfies the pattern `π`. -/
def Satisfies (F : FormAction G V) {κ : Type} [Fintype κ] (π : Pattern G κ) (u : κ → V) : Prop :=
  (∀ ℓ ∈ π.eqs, F.form ℓ u = 0) ∧ ∀ c ∈ π.vals, F.B (F.form c.1 u) (F.form c.2.1 u) = c.2.2

/-- The pattern `π` is realized in some space with an alternating form and an action of `G`. -/
def Pattern.Realizable {κ : Type} [Fintype κ] (π : Pattern G κ) : Prop :=
  ∃ (E : Type) (_ : AddCommGroup E) (_ : Module k E) (H : FormAction G E) (u : κ → E),
    H.Satisfies π u

/-- Scheme (O). Every pattern that is realized somewhere is realized by vectors that are orthogonal
to any given finite set. -/
def SchemeO (F : FormAction G V) : Prop :=
  ∀ (κ : Type) [Fintype κ] (π : Pattern G κ), π.Realizable → ∀ C : Set V, C.Finite →
    ∃ u : κ → V, F.Satisfies π u ∧ ∀ c ∈ C, ∀ j, F.B (u j) c = 0

/-- A linear isometric embedding that commutes with the actions of `G`. -/
structure IsEmbedding (F : FormAction G V) (H : FormAction G W) (f : V →ₗ[k] W) : Prop where
  injective : Function.Injective f
  map_form : ∀ v w, H.B (f v) (f w) = F.B v w
  map_ρ : ∀ g v, f (F.ρ g v) = H.ρ g (f v)

/-! ### The operators of the group algebra and linear expressions -/

section Basic

variable (F : FormAction G V) {H : FormAction G W}

/-- An alternating form over the field with two elements is symmetric. -/
theorem B_comm (v w : V) : F.B v w = F.B w v := by
  have h := F.alt (v + w)
  simp only [map_add, LinearMap.add_apply, F.alt, zero_add, add_zero] at h
  exact (CharTwo.add_eq_zero.1 h).symm

theorem B_add_add (v v' w w' : V) :
    F.B (v + v') (w + w') = F.B v w + F.B v' w + (F.B v w' + F.B v' w') := by
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]

/-- The operator of a monomial. -/
theorem op_single (g : G) (c : k) (v : V) : F.op (single g c) v = c • F.ρ g v := by
  rw [op, Representation.asAlgebraHom_single, LinearMap.smul_apply]

/-- The operator of an element of the group. -/
theorem op_single_one (g : G) (v : V) : F.op (single g 1) v = F.ρ g v := by
  rw [op_single, one_smul]

/-- The operator of `p` is adjoint to the operator of `bar p`. -/
theorem B_op_left (p : k[G]) (v w : V) : F.B (F.op p v) w = F.B v (F.op (bar p) w) := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [bar_add, map_add, LinearMap.add_apply, hp, hq]
  | single g c =>
    rw [bar_single, op_single, op_single, map_smul, map_smul, LinearMap.smul_apply,
      ← F.isometry g v, F.ρ.self_inv_apply]

/-- The operator of `p` is adjoint to the operator of `bar p`. -/
theorem B_op_right (p : k[G]) (v w : V) : F.B v (F.op p w) = F.B (F.op (bar p) v) w := by
  rw [B_op_left, bar_bar]

variable {F}

/-- A linear map that commutes with the actions commutes with the operators of the group
algebra. -/
theorem map_op_of_comm {g : V →ₗ[k] W} (hg : ∀ a v, g (F.ρ a v) = H.ρ a (g v)) (p : k[G]) (v : V) :
    g (F.op p v) = H.op p (g v) := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | single a c => rw [op_single, op_single, map_smul, hg]

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A linear map that commutes with the actions commutes with all linear expressions. -/
theorem map_form_of_comm {g : V →ₗ[k] W} (hg : ∀ a v, g (F.ρ a v) = H.ρ a (g v)) (ℓ : κ → k[G])
    (x : κ → V) : g (F.form ℓ x) = H.form ℓ (fun j => g (x j)) := by
  simp only [form, map_sum, map_op_of_comm hg]

variable (F)

@[simp]
theorem form_zero (ℓ : κ → k[G]) : F.form ℓ 0 = 0 := by
  simp [form]

@[simp]
theorem zero_form (x : κ → V) : F.form 0 x = 0 := by
  simp [form]

theorem form_add (ℓ : κ → k[G]) (x y : κ → V) : F.form ℓ (x + y) = F.form ℓ x + F.form ℓ y := by
  simp only [form, Pi.add_apply, map_add, Finset.sum_add_distrib]

theorem form_sub (ℓ : κ → k[G]) (x y : κ → V) : F.form ℓ (x - y) = F.form ℓ x - F.form ℓ y := by
  simp only [form, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]

theorem form_smul (ℓ : κ → k[G]) (c : k) (x : κ → V) : F.form ℓ (c • x) = c • F.form ℓ x := by
  simp only [form, Pi.smul_apply, map_smul, Finset.smul_sum]

theorem add_form (ℓ m : κ → k[G]) (x : κ → V) : F.form (ℓ + m) x = F.form ℓ x + F.form m x := by
  simp only [form, Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]

/-- An operator applied to a linear expression multiplies its coefficients. -/
theorem op_form (p : k[G]) (ℓ : κ → k[G]) (x : κ → V) :
    F.op p (F.form ℓ x) = F.form (fun j => p * ℓ j) x := by
  simp only [form, map_sum, map_mul, mul_apply_eq_comp]

/-- The linear expression whose only coefficient is `1` at `j` is the unknown `x j`. -/
theorem form_single [DecidableEq κ] (j : κ) (x : κ → V) : F.form (Pi.single j 1) x = x j := by
  rw [form, Finset.sum_eq_single_of_mem j (Finset.mem_univ j), Pi.single_eq_same, map_one,
    one_apply_eq_self]
  intro i _ hi
  rw [Pi.single_eq_of_ne hi, map_zero, LinearMap.zero_apply]

/-- A linear expression in two families of unknowns. -/
theorem form_sum (ℓ : ι ⊕ κ → k[G]) (x : ι ⊕ κ → V) :
    F.form ℓ x = F.form (fun i => ℓ (Sum.inl i)) (fun i => x (Sum.inl i)) +
      F.form (fun j => ℓ (Sum.inr j)) (fun j => x (Sum.inr j)) := by
  simp only [form, Fintype.sum_sum_type]

/-- The adjoint of a linear expression. -/
theorem B_form_left (ℓ : κ → k[G]) (x : κ → V) (w : V) :
    F.B (F.form ℓ x) w = ∑ j, F.B (x j) (F.op (bar (ℓ j)) w) := by
  simp only [form, map_sum, LinearMap.sum_apply, B_op_left]

/-- The adjoint of a matrix `A` is the matrix `A⁺` with the entries `A⁺ j i = bar (A i j)`: with
`⟨x, y⟩ = ∑ j, B (x j) (y j)` the equation `⟨A x, z⟩ = ⟨x, A⁺ z⟩` holds. -/
theorem sum_B_form (A : ι → κ → k[G]) (x : κ → V) (z : ι → V) :
    ∑ i, F.B (F.form (A i) x) (z i) = ∑ j, F.B (x j) (F.form (fun i => bar (A i j)) z) := by
  simp only [B_form_left]
  simp only [form, map_sum]
  exact Finset.sum_comm

end Basic

/-! ### Embeddings -/

namespace IsEmbedding

variable {F : FormAction G V} {H : FormAction G W} {f : V →ₗ[k] W}

/-- An embedding commutes with the operators of the group algebra. -/
theorem apply_op (hf : IsEmbedding F H f) (p : k[G]) (v : V) : f (F.op p v) = H.op p (f v) :=
  map_op_of_comm hf.map_ρ p v

/-- An embedding commutes with linear expressions. -/
theorem apply_form (hf : IsEmbedding F H f) {κ : Type} [Fintype κ] (ℓ : κ → k[G]) (x : κ → V) :
    f (F.form ℓ x) = H.form ℓ (fun j => f (x j)) :=
  map_form_of_comm hf.map_ρ ℓ x

/-- The composition of two embeddings. -/
theorem comp {X : Type*} [AddCommGroup X] [Module k X] {K : FormAction G X} {g : W →ₗ[k] X}
    (hg : IsEmbedding H K g) (hf : IsEmbedding F H f) : IsEmbedding F K (g ∘ₗ f) where
  injective := hg.injective.comp hf.injective
  map_form v w := (hg.map_form _ _).trans (hf.map_form v w)
  map_ρ a v := (congrArg g (hf.map_ρ a v)).trans (hg.map_ρ a _)

/-- A tuple and its image under an embedding satisfy the same patterns. -/
theorem satisfies_iff (hf : IsEmbedding F H f) {κ : Type} [Fintype κ] {π : Pattern G κ}
    {u : κ → V} : H.Satisfies π (fun j => f (u j)) ↔ F.Satisfies π u := by
  simp only [Satisfies, ← hf.apply_form, hf.map_form, map_eq_zero_iff f hf.injective]

end IsEmbedding

/-! ### Operations on patterns -/

namespace Pattern

variable {κ κ' : Type} [Fintype κ] [Fintype κ']

open Classical in
/-- The linear expression `ℓ` in the unknowns `u (r j)`. -/
def push (r : κ → κ') (ℓ : κ → k[G]) (j' : κ') : k[G] := ∑ j, if r j = j' then ℓ j else 0

theorem form_push (F : FormAction G V) (r : κ → κ') (ℓ : κ → k[G]) (u : κ' → V) :
    F.form (push r ℓ) u = F.form ℓ (u ∘ r) := by
  classical
  simp only [form, push, map_sum, LinearMap.sum_apply, Function.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single_of_mem (r j) (Finset.mem_univ _), ite_eq_left rfl]
  intro j' _ hj'
  rw [ite_eq_right hj'.symm, map_zero, LinearMap.zero_apply]

/-- The pattern `π` with its unknowns renamed along the map `r`. -/
def map (r : κ → κ') (π : Pattern G κ) : Pattern G κ' where
  eqs := push r '' π.eqs
  vals := (fun c => (push r c.1, push r c.2.1, c.2.2)) '' π.vals
  eqs_finite := π.eqs_finite.image _
  vals_finite := π.vals_finite.image _

theorem satisfies_map_iff {F : FormAction G V} {r : κ → κ'} {π : Pattern G κ} {u : κ' → V} :
    F.Satisfies (π.map r) u ↔ F.Satisfies π (u ∘ r) := by
  simp only [Satisfies, map, Set.forall_mem_image, form_push]

/-- The conditions of two patterns together. -/
def union (π π' : Pattern G κ) : Pattern G κ where
  eqs := π.eqs ∪ π'.eqs
  vals := π.vals ∪ π'.vals
  eqs_finite := π.eqs_finite.union π'.eqs_finite
  vals_finite := π.vals_finite.union π'.vals_finite

theorem satisfies_union_iff {F : FormAction G V} {π π' : Pattern G κ} {u : κ → V} :
    F.Satisfies (π.union π') u ↔ F.Satisfies π u ∧ F.Satisfies π' u := by
  simp only [Satisfies, union, Set.mem_union, or_imp, forall_and]
  exact and_and_and_comm

/-- The conditions of finitely many patterns together. -/
def iUnion {I : Type*} [Finite I] (π : I → Pattern G κ) : Pattern G κ where
  eqs := ⋃ i, (π i).eqs
  vals := ⋃ i, (π i).vals
  eqs_finite := Set.finite_iUnion fun i => (π i).eqs_finite
  vals_finite := Set.finite_iUnion fun i => (π i).vals_finite

theorem satisfies_iUnion_iff {F : FormAction G V} {I : Type*} [Finite I] {π : I → Pattern G κ}
    {u : κ → V} : F.Satisfies (iUnion π) u ↔ ∀ i, F.Satisfies (π i) u := by
  simp only [Satisfies, iUnion, Set.mem_iUnion, forall_exists_index]
  exact ⟨fun h i => ⟨fun ℓ => h.1 ℓ i, fun c => h.2 c i⟩,
    fun h => ⟨fun ℓ i => (h i).1 ℓ, fun c i => (h i).2 c⟩⟩

end Pattern

/-! ### Restriction to another group -/

section Comap

variable {G' : Type*} [Group G']

/-- The action of `G'` along a homomorphism `G' →* G`. -/
def comap (i : G' →* G) (F : FormAction G V) : FormAction G' V where
  B := F.B
  ρ := F.ρ.comp i
  alt := F.alt
  isometry g := F.isometry (i g)

theorem comap_op (i : G' →* G) (F : FormAction G V) (p : k[G']) (v : V) :
    (F.comap i).op p v = F.op (mapDomain i p) v := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [mapDomain_add, map_add, LinearMap.add_apply, hp, hq]
  | single a c =>
    rw [mapDomain_single, op_single, op_single]
    rfl

theorem comap_form (i : G' →* G) (F : FormAction G V) {κ : Type} [Fintype κ] (ℓ : κ → k[G'])
    (x : κ → V) : (F.comap i).form ℓ x = F.form (fun j => mapDomain i (ℓ j)) x := by
  simp only [form, comap_op]

theorem mapDomain_bar (i : G' →* G) (p : k[G']) : mapDomain i (bar p) = bar (mapDomain i p) := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [bar_add, mapDomain_add, mapDomain_add, bar_add, hp, hq]
  | single a c => rw [bar_single, mapDomain_single, mapDomain_single, bar_single, map_inv]

/-- The scheme (D) passes to the restricted action. -/
theorem SchemeD.comap {F : FormAction G V} (h : F.SchemeD) (i : G' →* G) :
    (F.comap i).SchemeD := by
  intro ι κ _ _ A a
  simp only [comap_form, mapDomain_bar]
  exact h ι κ (fun i' j => mapDomain i (A i' j)) a

/-- The pattern `π` for the group `G'`, read as a pattern for the group `G` along `i`. -/
def Pattern.mapGroup (i : G' →* G) {κ : Type} (π : Pattern G' κ) : Pattern G κ where
  eqs := (fun ℓ j => mapDomain i (ℓ j)) '' π.eqs
  vals := (fun c => (fun j => mapDomain i (c.1 j), fun j => mapDomain i (c.2.1 j), c.2.2)) '' π.vals
  eqs_finite := π.eqs_finite.image _
  vals_finite := π.vals_finite.image _

theorem satisfies_mapGroup_iff (i : G' →* G) (F : FormAction G V) {κ : Type} [Fintype κ]
    (π : Pattern G' κ) (u : κ → V) : F.Satisfies (π.mapGroup i) u ↔ (F.comap i).Satisfies π u := by
  simp only [Satisfies, Pattern.mapGroup, Set.forall_mem_image, comap_form]
  rfl

/-- The scheme (O) passes to the action of a retract `G'` of the group: a space with an action of
`G'` is a space with an action of `G` along the retraction `q`. -/
theorem SchemeO.comap {F : FormAction G V} (h : F.SchemeO) (i : G' →* G) (q : G →* G')
    (hq : ∀ a, q (i a) = a) : (F.comap i).SchemeO := by
  intro κ _ π hπ C hC
  obtain ⟨E, _, _, K, u, hu⟩ := hπ
  have hE : (K.comap q).comap i = K := by
    obtain ⟨B, ρ, _, _⟩ := K
    have : (ρ.comp q).comp i = ρ := MonoidHom.ext fun a => congrArg ρ (hq a)
    simp only [FormAction.comap, this]
  obtain ⟨v, hv, hvC⟩ := h κ (π.mapGroup i)
    ⟨E, _, _, K.comap q, u, (satisfies_mapGroup_iff i _ π u).2 (by rwa [hE])⟩ C hC
  exact ⟨v, (satisfies_mapGroup_iff i F π v).1 hv, hvC⟩

end Comap

end FormAction

end P0079
