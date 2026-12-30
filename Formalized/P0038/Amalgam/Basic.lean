module

public import Formalized.P0038.Frame.StepDefs

/-!
# Auxiliary facts for the construction of frames

* `P0038.conjSubgroup`: the elements of a group whose conjugation in a division ring induces a given
  action on the coefficients form a subgroup.
* `P0038.fieldSubgroup`: the elements of a group whose images are in a division subring form a
  subgroup.
* `P0038.SMod.commSubgroup`: the elements of a group that commute with an additive map between two
  modules form a subgroup.
* `P0038.indep_of_dual`: a family with a dual family of functionals is independent.
* `P0038.Pair.map_mem`: a division subring that contains the images of the elements of the group of
  a pair contains the image of the whole division ring.
* `P0038.act_unique`: the action of the group on a tensor field is determined by the actions on the
  coefficients and on the bimodule.
* `P0038.exists_retraction`: a division ring that contains the division ring `A` has a left
  `A`-linear retraction to `A`.
* `P0038.exists_retraction_of_injective`: the same for additive groups with an action of a division
  ring.
-/

@[expose] public section

namespace P0038

variable {G : Type} [Group G]

/-- The elements `g` of the group with `γ g * ι q = ι (g q) * γ g` for all `q` form a subgroup. -/
def conjSubgroup {Q L : Type} [DivisionRing Q] [DivisionRing L] (act : G →* RingAut Q)
    (ι : Q →+* L) (γ : G →* L) : Subgroup G where
  carrier := {g | ∀ q, γ g * ι q = ι (act g q) * γ g}
  one_mem' q := by simp
  mul_mem' {a b} ha hb q := by
    rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc, map_mul]
    rfl
  inv_mem' {a} ha q := by
    have h1 : γ a⁻¹ * γ a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have h2 : γ a * γ a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have h3 : act a (act a⁻¹ q) = q := by
      rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    have h := ha (act a⁻¹ q)
    rw [h3] at h
    calc γ a⁻¹ * ι q = γ a⁻¹ * (ι q * γ a) * γ a⁻¹ := by rw [mul_assoc, mul_assoc, h2, mul_one]
      _ = ι (act a⁻¹ q) * γ a⁻¹ := by rw [← h, ← mul_assoc, h1, one_mul]

theorem mem_conjSubgroup {Q L : Type} [DivisionRing Q] [DivisionRing L] {act : G →* RingAut Q}
    {ι : Q →+* L} {γ : G →* L} {g : G} :
    g ∈ conjSubgroup act ι γ ↔ ∀ q, γ g * ι q = ι (act g q) * γ g := Iff.rfl

/-- A family is independent if for every index there is an additive map that is linear over the
coefficients and that has the value `1` at this index and the value `0` at all other indices. -/
theorem indep_of_dual {Q L V I : Type*} [DivisionRing Q] [DivisionRing L] [AddCommGroup V]
    [Module L V] {ι : Q →+* L} {v : I → V}
    (h : ∀ i, ∃ ν : V →+ Q, (∀ q x, ν (ι q • x) = q * ν x) ∧ ν (v i) = 1 ∧
      ∀ j, j ≠ i → ν (v j) = 0) : Indep ι v := by
  intro a ha
  ext i
  obtain ⟨ν, hν, h1, h0⟩ := h i
  have hs := congrArg ν ha
  rw [Finsupp.sum, map_sum, map_zero, Finset.sum_eq_single i] at hs
  · rwa [hν, h1, mul_one] at hs
  · intro j _ hj
    rw [hν, h0 j hj, mul_zero]
  · intro hi
    rw [Finsupp.notMem_support_iff.1 hi, map_zero, zero_smul, map_zero]

/-- The elements of the group that commute with the additive map `f` between two modules form a
subgroup. -/
def SMod.commSubgroup {Q X Y : Type} [DivisionRing Q] [AddCommGroup X] [AddCommGroup Y]
    {act : G →* RingAut Q} (A : SMod act X) (B : SMod act Y) (f : X →+ Y) : Subgroup G where
  carrier := {a | ∀ x, f (A.g a x) = B.g a (f x)}
  one_mem' x := by simp only [map_one]; rfl
  mul_mem' {a b} ha hb x := by
    rw [map_mul, map_mul]
    exact (ha _).trans (congrArg (B.g a) (hb x))
  inv_mem' {a} ha x := by
    have h1 (y : Y) : B.g a⁻¹ (B.g a y) = y := by
      change (B.g a⁻¹ * B.g a) y = y
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    have h2 : A.g a (A.g a⁻¹ x) = x := by
      change (A.g a * A.g a⁻¹) x = x
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [← h1 (f (A.g a⁻¹ x)), ← ha, h2]

/-- The elements of the group whose images in the division ring `L` are in a division subring form a
subgroup. -/
def fieldSubgroup {L : Type} [DivisionRing L] (γ : G →* L) (S : Subfield L) : Subgroup G where
  carrier := {g | γ g ∈ S}
  one_mem' := by simp only [Set.mem_ofPred_eq, map_one, one_mem]
  mul_mem' {a b} ha hb := by
    change γ (a * b) ∈ S
    rw [map_mul]
    exact mul_mem ha hb
  inv_mem' {a} ha := by
    have h : γ a⁻¹ = (γ a)⁻¹ := eq_inv_of_mul_eq_one_left (by
      rw [← map_mul, inv_mul_cancel, map_one])
    change γ a⁻¹ ∈ S
    rw [h]
    exact inv_mem ha

/-- A division subring that contains the elements of the group of a pair contains the images of all
elements under a homomorphism of division rings. -/
theorem Pair.map_mem (P : Pair G) {L : Type} [DivisionRing L] (f : P.D →+* L)
    {S : Subfield L} (h : ∀ g, f (P.γ g) ∈ S) (x : P.D) : f x ∈ S := by
  have h' : Subfield.closure (Set.range P.γ) ≤ S.comap f :=
    Subfield.closure_le.2 (Set.range_subset_iff.2 h)
  exact h' (P.closure_eq ▸ Subfield.mem_top x)

/-- Two actions on a tensor field are equal if they agree on the coefficients and on the
bimodule. -/
theorem act_unique {Q Q' : Type} [DivisionRing Q] [DivisionRing Q'] {act : G →* RingAut Q}
    (N : Bimod act) {κ : Q →+* Q'} {t : N.N →+ Q'} (h : IsTensorField κ t)
    {α β : G →* RingAut Q'} (hκ : ∀ g q, α g (κ q) = β g (κ q))
    (ht : ∀ g n, α g (t n) = β g (t n)) : α = β :=
  MonoidHom.ext fun g => RingEquiv.ext fun x =>
    DFunLike.congr_fun (h.ringHom_ext (φ := (α g : Q' →+* Q')) (φ' := (β g : Q' →+* Q'))
      (hκ g) (ht g)) x

/-- For a homomorphism `ε : A →+* L` of division rings there is a left `A`-linear retraction from
`L` to `A`. -/
theorem exists_retraction {A L : Type*} [DivisionRing A] [DivisionRing L] (ε : A →+* L) :
    ∃ ρ : L →+ A, (∀ a b, ρ (ε a * b) = a * ρ b) ∧ ∀ a, ρ (ε a) = a := by
  obtain ⟨ρ, h, h1⟩ := exists_left_functional ε one_ne_zero
  exact ⟨ρ, h, fun a => by rw [← mul_one (ε a), h, h1, mul_one]⟩

/-- Let the division ring `Q` act on the additive groups `X` and `Y`. An injective additive map
`f : X → Y` that commutes with `Q` has a retraction that commutes with `Q`. -/
theorem exists_retraction_of_injective {Q X Y : Type*} [DivisionRing Q] [AddCommGroup X]
    [AddCommGroup Y] (a : Q →+* AddMonoid.End X) (b : Q →+* AddMonoid.End Y) {f : X →+ Y}
    (hf : Function.Injective f) (hfl : ∀ r x, f (a r x) = b r (f x)) :
    ∃ p : Y →+ X, (∀ r y, p (b r y) = a r (p y)) ∧ ∀ x, p (f x) = x := by
  let _ : Module Q X := Module.compHom X a
  let _ : Module Q Y := Module.compHom Y b
  let f' : X →ₗ[Q] Y := { f with map_smul' := hfl }
  obtain ⟨p, hp⟩ := f'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
  exact ⟨p.toAddMonoidHom, fun r y => p.map_smul r y, fun x => LinearMap.congr_fun hp x⟩

end P0038
