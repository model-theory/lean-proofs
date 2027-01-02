module

public import Formalized.P0096.Linear

/-!
# P0096: homomorphisms on subrings and subfields

Homomorphisms that are defined on a subring or a subfield of a field `Ω` are treated as functions
on `Ω` with the property `P0096.HomOn`. This avoids elements of subtypes when the domain changes.

## Main statements

* `P0096.exists_homOn_closure`: a map between generating tuples that preserves and reflects all
  polynomial relations over `ℤ` extends to the generated subfield.
* `P0096.HomOn.glue`: the law (L3) of the paper on P0096. Two homomorphisms on linearly disjoint
  subfields that agree on the common base field have a common extension to the composite.
-/

@[expose] public section

namespace P0096

open MvPolynomial

variable {Ω Ω' Ω'' : Type} [Field Ω] [Field Ω'] [Field Ω'']

/-- The map `g` is a homomorphism of rings on the set `S`, which is meant to be a subring or a
subfield. -/
structure HomOn (g : Ω → Ω') (S : Set Ω) : Prop where
  one : g 1 = 1
  add : ∀ x ∈ S, ∀ y ∈ S, g (x + y) = g x + g y
  mul : ∀ x ∈ S, ∀ y ∈ S, g (x * y) = g x * g y

theorem homOn_of_hom (j : Ω →+* Ω') (S : Set Ω) : HomOn j S :=
  ⟨map_one j, fun x _ y _ ↦ map_add j x y, fun x _ y _ ↦ map_mul j x y⟩

theorem aeval_hom {σ : Type*} (j : Ω →+* Ω') (x : σ → Ω) (p : MvPolynomial σ ℤ) :
    aeval (fun i ↦ j (x i)) p = j (aeval x p) := by
  have h1 := MvPolynomial.comp_aeval_apply (σ := σ) x j.toIntAlgHom p
  exact h1.symm

namespace HomOn

variable {g : Ω → Ω'} {S T : Set Ω}

theorem mono (h : HomOn g S) (hT : T ⊆ S) : HomOn g T :=
  ⟨h.one, fun x hx y hy ↦ h.add x (hT hx) y (hT hy), fun x hx y hy ↦ h.mul x (hT hx) y (hT hy)⟩

theorem congr (h : HomOn g S) {R : Subring Ω} (hS : S = R) {g' : Ω → Ω'}
    (hg : ∀ x ∈ S, g' x = g x) : HomOn g' S := by
  subst hS
  exact ⟨by rw [hg 1 R.one_mem, h.one],
    fun x hx y hy ↦ by rw [hg x hx, hg y hy, hg _ (R.add_mem hx hy), h.add x hx y hy],
    fun x hx y hy ↦ by rw [hg x hx, hg y hy, hg _ (R.mul_mem hx hy), h.mul x hx y hy]⟩

section Subring

variable {R : Subring Ω} (h : HomOn g (R : Set Ω))

include h

theorem zero : g 0 = 0 := by
  have := h.add 0 R.zero_mem 0 R.zero_mem
  simpa using this

/-- The homomorphism of rings that is given by `g` on the subring `R`. -/
def toHom : R →+* Ω' where
  toFun x := g x
  map_one' := h.one
  map_zero' := h.zero
  map_add' x y := h.add x x.2 y y.2
  map_mul' x y := h.mul x x.2 y y.2

@[simp] theorem toHom_apply (x : R) : h.toHom x = g x := rfl

theorem neg {x : Ω} (hx : x ∈ R) : g (-x) = -g x := map_neg h.toHom ⟨x, hx⟩

theorem sub {x y : Ω} (hx : x ∈ R) (hy : y ∈ R) : g (x - y) = g x - g y :=
  map_sub h.toHom ⟨x, hx⟩ ⟨y, hy⟩

theorem pow {x : Ω} (hx : x ∈ R) (n : ℕ) : g (x ^ n) = g x ^ n := map_pow h.toHom ⟨x, hx⟩ n

theorem sum {ι : Type*} (s : Finset ι) (f : ι → Ω) (hf : ∀ i, f i ∈ R) :
    g (∑ i ∈ s, f i) = ∑ i ∈ s, g (f i) := by
  have := map_sum h.toHom (fun i ↦ (⟨f i, hf i⟩ : R)) s
  simp only [toHom_apply, AddSubmonoidClass.coe_finsetSum] at this
  exact this

theorem prod {ι : Type*} (s : Finset ι) (f : ι → Ω) (hf : ∀ i, f i ∈ R) :
    g (∏ i ∈ s, f i) = ∏ i ∈ s, g (f i) := by
  have := map_prod h.toHom (fun i ↦ (⟨f i, hf i⟩ : R)) s
  simp only [toHom_apply, SubmonoidClass.coe_finsetProd] at this
  exact this

theorem aeval_eq {σ : Type*} {x : σ → Ω} (hx : ∀ j, x j ∈ R) (p : MvPolynomial σ ℤ) :
    MvPolynomial.aeval (fun j ↦ g (x j)) p = g (MvPolynomial.aeval x p) := by
  have h1 := MvPolynomial.comp_aeval_apply (σ := σ) (fun j ↦ (⟨x j, hx j⟩ : R))
    h.toHom.toIntAlgHom p
  have h2 := MvPolynomial.comp_aeval_apply (σ := σ) (fun j ↦ (⟨x j, hx j⟩ : R))
    R.subtype.toIntAlgHom p
  change h.toHom _ = _ at h1
  rw [h.toHom_apply] at h1
  have h3 : ((MvPolynomial.aeval (fun j ↦ (⟨x j, hx j⟩ : R)) p : R) : Ω) =
      MvPolynomial.aeval x p := h2
  rw [h3] at h1
  exact h1.symm

end Subring

section Subfield

variable {A : Subfield Ω} (h : HomOn g (A : Set Ω))

include h

theorem toSubring : HomOn g (A.toSubring : Set Ω) := h

theorem zero' : g 0 = 0 := h.toSubring.zero

theorem eq_zero {x : Ω} (hx : x ∈ A) : g x = 0 ↔ x = 0 := by
  constructor
  · intro h0
    by_contra hx0
    have := h.mul x hx x⁻¹ (A.inv_mem hx)
    rw [mul_inv_cancel₀ hx0, h.one, h0, zero_mul] at this
    exact one_ne_zero this
  · rintro rfl
    exact h.zero'

theorem injOn : Set.InjOn g (A : Set Ω) := by
  intro x hx y hy hxy
  have := h.toSubring.sub hx hy
  rw [hxy, sub_self, h.eq_zero (A.sub_mem hx hy)] at this
  exact sub_eq_zero.1 this

theorem inv {x : Ω} (hx : x ∈ A) : g x⁻¹ = (g x)⁻¹ := by
  by_cases hx0 : x = 0
  · simp [hx0, h.zero']
  · have := h.mul x hx x⁻¹ (A.inv_mem hx)
    rw [mul_inv_cancel₀ hx0, h.one] at this
    exact eq_inv_of_mul_eq_one_right this.symm

/-- The image of a subfield. -/
def image : Subfield Ω' where
  carrier := g '' A
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, A.mul_mem hx hy, h.mul x hx y hy⟩
  one_mem' := ⟨1, A.one_mem, h.one⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, A.add_mem hx hy, h.add x hx y hy⟩
  zero_mem' := ⟨0, A.zero_mem, h.zero'⟩
  neg_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, A.neg_mem hx, h.toSubring.neg hx⟩
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x⁻¹, A.inv_mem hx, h.inv hx⟩

theorem mem_image {y : Ω'} : y ∈ h.image ↔ ∃ x ∈ A, g x = y := Iff.rfl

theorem apply_mem_image {x : Ω} (hx : x ∈ A) : g x ∈ h.image := ⟨x, hx, rfl⟩

/-- The image of the subfield generated by `S` is generated by the image of `S`. -/
theorem mem_closure {S : Set Ω} (hS : S ⊆ A) {x : Ω} (hx : x ∈ Subfield.closure S) :
    g x ∈ Subfield.closure (g '' S) := by
  have hSA : Subfield.closure S ≤ A := Subfield.closure_le.2 hS
  induction hx using Subfield.closure_induction with
  | mem x hx => exact Subfield.subset_closure ⟨x, hx, rfl⟩
  | one => rw [h.one]; exact Subfield.one_mem _
  | add x y hx hy hx' hy' => rw [h.add x (hSA hx) y (hSA hy)]; exact Subfield.add_mem _ hx' hy'
  | neg x hx hx' => rw [h.toSubring.neg (hSA hx)]; exact Subfield.neg_mem _ hx'
  | inv x hx hx' => rw [h.inv (hSA hx)]; exact Subfield.inv_mem _ hx'
  | mul x y hx hy hx' hy' => rw [h.mul x (hSA hx) y (hSA hy)]; exact Subfield.mul_mem _ hx' hy'

/-- A homomorphism maps a generated subfield into a subfield if it maps the generators there. -/
theorem maps_sup_closure {F : Subfield Ω} {S : Set Ω} (hA : F ⊔ Subfield.closure S ≤ A)
    {F' : Subfield Ω'} (hF : ∀ x ∈ F, g x ∈ F') (hS : ∀ x ∈ S, g x ∈ F') {x : Ω}
    (hx : x ∈ F ⊔ Subfield.closure S) : g x ∈ F' := by
  have h1 : F ⊔ Subfield.closure S = Subfield.closure ((F : Set Ω) ∪ S) := by
    rw [Subfield.closure_union, Subfield.closure_eq]
  rw [h1] at hx hA
  refine (Subfield.closure_le.2 ?_) (h.mem_closure (Subfield.closure_le.1 hA) hx)
  rintro _ ⟨y, hy | hy, rfl⟩
  · exact hF y hy
  · exact hS y hy

/-- Two homomorphisms that agree on generators agree. -/
theorem eqOn_closure {g' : Ω → Ω'} (h' : HomOn g' (A : Set Ω)) {S : Set Ω} (hS : S ⊆ A)
    (hgg : ∀ x ∈ S, g x = g' x) {x : Ω} (hx : x ∈ Subfield.closure S) : g x = g' x := by
  have hSA : Subfield.closure S ≤ A := Subfield.closure_le.2 hS
  induction hx using Subfield.closure_induction with
  | mem x hx => exact hgg x hx
  | one => rw [h.one, h'.one]
  | add x y hx hy hx' hy' =>
    rw [h.add x (hSA hx) y (hSA hy), h'.add x (hSA hx) y (hSA hy), hx', hy']
  | neg x hx hx' => rw [h.toSubring.neg (hSA hx), h'.toSubring.neg (hSA hx), hx']
  | inv x hx hx' => rw [h.inv (hSA hx), h'.inv (hSA hx), hx']
  | mul x y hx hy hx' hy' =>
    rw [h.mul x (hSA hx) y (hSA hy), h'.mul x (hSA hx) y (hSA hy), hx', hy']

/-- Linearly independent families are mapped to linearly independent families. -/
theorem linInd {F : Subfield Ω} (hF : F ≤ A) {F' : Subfield Ω'} (hF' : ∀ y ∈ F', ∃ x ∈ F, g x = y)
    {ι : Type*} [Fintype ι] {v : ι → Ω} (hv : ∀ i, v i ∈ A) (hi : LinearIndependent F v) :
    LinearIndependent F' (fun i ↦ g (v i)) := by
  rw [linInd_iff] at hi ⊢
  intro c hc hs i
  choose b hb hbc using fun i ↦ hF' _ (hc i)
  have h1 : g (∑ i, b i * v i) = 0 := by
    rw [h.toSubring.sum _ _ fun i ↦ A.mul_mem (hF (hb i)) (hv i), ← hs]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [h.mul _ (hF (hb i)) _ (hv i), hbc]
  have h2 := hi b hb ((h.eq_zero (A.sum_mem fun i _ ↦ A.mul_mem (hF (hb i)) (hv i))).1 h1) i
  rw [← hbc, h2, h.zero']

end Subfield

theorem comp {g' : Ω' → Ω''} {S' : Set Ω'} (h' : HomOn g' S') (h : HomOn g S)
    (hS : ∀ x ∈ S, g x ∈ S') : HomOn (fun x ↦ g' (g x)) S :=
  ⟨by rw [h.one, h'.one], fun x hx y hy ↦ by rw [h.add x hx y hy, h'.add _ (hS x hx) _ (hS y hy)],
    fun x hx y hy ↦ by rw [h.mul x hx y hy, h'.mul _ (hS x hx) _ (hS y hy)]⟩

end HomOn

/-- A homomorphism on a subfield as a function on `Ω`. -/
theorem exists_homOn {A : Subfield Ω} (ψ : A →+* Ω') :
    ∃ g : Ω → Ω', HomOn g (A : Set Ω) ∧ ∀ x : A, g x = ψ x := by
  classical
  have h1 : ∀ x : A, (if h : (x : Ω) ∈ A then ψ ⟨x, h⟩ else 0) = ψ x := fun x ↦ by simp
  refine ⟨fun x ↦ if h : x ∈ A then ψ ⟨x, h⟩ else 0, ⟨?_, fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩,
    h1⟩
  · simpa using h1 1
  · exact (h1 ⟨x + y, A.add_mem hx hy⟩).trans ((map_add ψ ⟨x, hx⟩ ⟨y, hy⟩).trans
      (by rw [← h1 ⟨x, hx⟩, ← h1 ⟨y, hy⟩]))
  · exact (h1 ⟨x * y, A.mul_mem hx hy⟩).trans ((map_mul ψ ⟨x, hx⟩ ⟨y, hy⟩).trans
      (by rw [← h1 ⟨x, hx⟩, ← h1 ⟨y, hy⟩]))

/-! ### Extension of a map between generators -/

theorem exists_aeval_of_mem_closure {σ : Type*} {x : σ → Ω} {z : Ω}
    (hz : z ∈ Subfield.closure (Set.range x)) :
    ∃ p q : MvPolynomial σ ℤ, aeval x q ≠ 0 ∧ z * aeval x q = aeval x p := by
  have h1 : ∀ y ∈ Subring.closure (Set.range x), ∃ p : MvPolynomial σ ℤ, aeval x p = y := by
    intro y hy
    induction hy using Subring.closure_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact ⟨X j, aeval_X x j⟩
    | zero => exact ⟨0, map_zero _⟩
    | one => exact ⟨1, map_one _⟩
    | add y z _ _ hy hz =>
      obtain ⟨p, rfl⟩ := hy
      obtain ⟨q, rfl⟩ := hz
      exact ⟨p + q, map_add _ _ _⟩
    | neg y _ hy => obtain ⟨p, rfl⟩ := hy; exact ⟨-p, map_neg _ _⟩
    | mul y z _ _ hy hz =>
      obtain ⟨p, rfl⟩ := hy
      obtain ⟨q, rfl⟩ := hz
      exact ⟨p * q, map_mul _ _ _⟩
  obtain ⟨y, hy, y', hy', rfl⟩ := Subfield.mem_closure_iff.1 hz
  obtain ⟨p, rfl⟩ := h1 y hy
  obtain ⟨q, rfl⟩ := h1 y' hy'
  by_cases hq : aeval x q = 0
  · exact ⟨0, 1, by simp, by simp [hq]⟩
  · exact ⟨p, q, hq, by field_simp⟩

/-- A map between two tuples that preserves and reflects all polynomial relations over `ℤ` extends
to a homomorphism on the subfield that is generated by the first tuple. -/
theorem exists_homOn_closure {σ : Type*} {x : σ → Ω} {x' : σ → Ω'}
    (h : ∀ p : MvPolynomial σ ℤ, aeval x p = 0 ↔ aeval x' p = 0) :
    ∃ g : Ω → Ω', HomOn g (Subfield.closure (Set.range x) : Set Ω) ∧ ∀ j, g (x j) = x' j := by
  classical
  have h0 : ∀ z : Ω, ∃ p q : MvPolynomial σ ℤ, z ∈ Subfield.closure (Set.range x) →
      aeval x q ≠ 0 ∧ z * aeval x q = aeval x p := by
    intro z
    by_cases hz : z ∈ Subfield.closure (Set.range x)
    · obtain ⟨p, q, hpq⟩ := exists_aeval_of_mem_closure hz
      exact ⟨p, q, fun _ ↦ hpq⟩
    · exact ⟨0, 0, fun h ↦ absurd h hz⟩
  choose P Q hPQ using h0
  let g : Ω → Ω' := fun z ↦ aeval x' (P z) / aeval x' (Q z)
  have key : ∀ z ∈ Subfield.closure (Set.range x), ∀ p q : MvPolynomial σ ℤ, aeval x q ≠ 0 →
      z * aeval x q = aeval x p → g z = aeval x' p / aeval x' q := by
    intro z hz p q hq hpq
    obtain ⟨h1, h2⟩ := hPQ z hz
    have h3 : aeval x (P z * q - p * Q z) = 0 := by
      rw [map_sub, map_mul, map_mul, ← h2, ← hpq]
      ring
    have h4 := (h _).1 h3
    rw [map_sub, map_mul, map_mul] at h4
    have hq' : aeval x' q ≠ 0 := fun h5 ↦ hq ((h _).2 h5)
    have hQ' : aeval x' (Q z) ≠ 0 := fun h5 ↦ h1 ((h _).2 h5)
    change aeval x' (P z) / aeval x' (Q z) = _
    rw [div_eq_div_iff hQ' hq']
    linear_combination h4
  refine ⟨g, ⟨?_, fun y hy z hz ↦ ?_, fun y hy z hz ↦ ?_⟩, fun j ↦ ?_⟩
  · rw [key 1 (Subfield.one_mem _) 1 1 (by simp) (by simp)]
    simp
  · obtain ⟨h1, h2⟩ := hPQ y hy
    obtain ⟨h3, h4⟩ := hPQ z hz
    have h1' : aeval x' (Q y) ≠ 0 := fun h5 ↦ h1 ((h _).2 h5)
    have h3' : aeval x' (Q z) ≠ 0 := fun h5 ↦ h3 ((h _).2 h5)
    rw [key (y + z) (Subfield.add_mem _ hy hz) (P y * Q z + P z * Q y) (Q y * Q z)
      (by rw [map_mul]; exact mul_ne_zero h1 h3)
      (by rw [map_add, map_mul, map_mul, map_mul, ← h2, ← h4]; ring)]
    change _ = aeval x' (P y) / aeval x' (Q y) + aeval x' (P z) / aeval x' (Q z)
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  · obtain ⟨h1, h2⟩ := hPQ y hy
    obtain ⟨h3, h4⟩ := hPQ z hz
    rw [key (y * z) (Subfield.mul_mem _ hy hz) (P y * P z) (Q y * Q z)
      (by rw [map_mul]; exact mul_ne_zero h1 h3)
      (by rw [map_mul, map_mul, ← h2, ← h4]; ring)]
    change _ = aeval x' (P y) / aeval x' (Q y) * (aeval x' (P z) / aeval x' (Q z))
    rw [map_mul, map_mul, div_mul_div_comm]
  · rw [key (x j) (Subfield.subset_closure ⟨j, rfl⟩) (X j) 1 (by simp) (by simp)]
    simp

/-! ### Glueing -/

/-- The law (L3) of the paper. The homomorphisms `g` on `A` and `h` on `L` agree on `F`, the
fields `A` and `L` are linearly disjoint over `F`, and their images lie in fields that are linearly
disjoint over the image of `F`. Then `g` and `h` have a common extension to the composite. -/
theorem HomOn.glue {F A L : Subfield Ω} {F' A' L' : Subfield Ω'} {g h : Ω → Ω'}
    (hg : HomOn g (A : Set Ω)) (hh : HomOn h (L : Set Ω)) (hFA : F ≤ A) (hFL : F ≤ L)
    (hgh : ∀ x ∈ F, g x = h x) (H : LinDisj F A L) (hF' : ∀ y ∈ F', ∃ x ∈ F, g x = y)
    (hA' : ∀ x ∈ A, g x ∈ A') (hL' : ∀ x ∈ L, h x ∈ L') (H' : LinDisj F' A' L') :
    ∃ φ : Ω → Ω', HomOn φ ((A ⊔ L : Subfield Ω) : Set Ω) ∧ (∀ x ∈ A, φ x = g x) ∧
      ∀ x ∈ L, φ x = h x := by
  let x : A ⊕ L → Ω := Sum.elim (fun a ↦ a) (fun l ↦ l)
  let x' : A ⊕ L → Ω' := Sum.elim (fun a ↦ g a) (fun l ↦ h l)
  have h1 : ∀ p : MvPolynomial (A ⊕ L) ℤ, ∃ (m : ℕ) (α β : Fin m → Ω), (∀ i, α i ∈ A) ∧
      (∀ i, β i ∈ L) ∧ aeval x p = ∑ i, α i * β i ∧ aeval x' p = ∑ i, g (α i) * h (β i) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      refine ⟨1, fun _ ↦ (a : Ω), fun _ ↦ 1, fun _ ↦ A.intCast_mem a, fun _ ↦ L.one_mem, ?_, ?_⟩
      · simp
      · have : g (a : Ω) = (a : Ω') := map_intCast hg.toSubring.toHom a
        simp [hh.one, this]
    | add p q hp hq =>
      obtain ⟨m, α, β, hα, hβ, e, e'⟩ := hp
      obtain ⟨m', α', β', hα', hβ', f, f'⟩ := hq
      refine ⟨m + m', Fin.append α α', Fin.append β β', fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
      · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
        · simpa using hα i
        · simpa using hα' i
      · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
        · simpa using hβ i
        · simpa using hβ' i
      · rw [map_add, e, f, Fin.sum_univ_add]; simp
      · rw [map_add, e', f', Fin.sum_univ_add]; simp
    | mul_X p j hp =>
      obtain ⟨m, α, β, hα, hβ, e, e'⟩ := hp
      rcases j with a | l
      · refine ⟨m, fun i ↦ α i * a, β, fun i ↦ A.mul_mem (hα i) a.2, hβ, ?_, ?_⟩
        · rw [map_mul, e, aeval_X, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by change _ * (a : Ω) = _; ring
        · rw [map_mul, e', aeval_X, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hg.mul _ (hα i) _ a.2]
          change _ * g a = _
          ring
      · refine ⟨m, α, fun i ↦ β i * l, hα, fun i ↦ L.mul_mem (hβ i) l.2, ?_, ?_⟩
        · rw [map_mul, e, aeval_X, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by change _ * (l : Ω) = _; ring
        · rw [map_mul, e', aeval_X, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hh.mul _ (hβ i) _ l.2]
          change _ * h l = _
          ring
  have h2 : ∀ p : MvPolynomial (A ⊕ L) ℤ, aeval x p = 0 ↔ aeval x' p = 0 := by
    intro p
    obtain ⟨m, α, β, hα, hβ, e, e'⟩ := h1 p
    obtain ⟨n, b, hb, hbi, c, hc, hcb⟩ := exists_basis_of_mem hFA hα
    have hs : ∀ k, ∑ i, c i k * β i ∈ L := fun k ↦
      L.sum_mem fun i _ ↦ L.mul_mem (hFL (hc i k)) (hβ i)
    have e1 : aeval x p = ∑ k, (∑ i, c i k * β i) * b k := by
      rw [e]
      simp_rw [hcb, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have e2 : aeval x' p = ∑ k, h (∑ i, c i k * β i) * g (b k) := by
      rw [e']
      have e3 : ∀ i, g (α i) = ∑ k, h (c i k) * g (b k) := by
        intro i
        rw [hcb i, hg.toSubring.sum _ _ fun k ↦ A.mul_mem (hFA (hc i k)) (hb k)]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [hg.mul _ (hFA (hc i k)) _ (hb k), hgh _ (hc i k)]
      simp_rw [e3, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hh.toSubring.sum _ _ fun i ↦ L.mul_mem (hFL (hc i k)) (hβ i), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hh.mul _ (hFL (hc i k)) _ (hβ i)]
      ring
    have h3 : (∀ k, ∑ i, c i k * β i = 0) → aeval x p = 0 ∧ aeval x' p = 0 := by
      intro h3
      rw [e1, e2]
      simp [h3, hh.zero']
    constructor
    · intro h4
      exact (h3 ((linInd_iff L b).1 (H n b hb hbi) _ hs (by rw [← e1, h4]))).2
    · intro h4
      refine (h3 fun k ↦ ?_).1
      have := (linInd_iff L' _).1 (H' n (fun k ↦ g (b k)) (fun k ↦ hA' _ (hb k))
        (hg.linInd hFA hF' hb hbi)) (fun k ↦ h (∑ i, c i k * β i)) (fun k ↦ hL' _ (hs k))
        (by rw [← e2, h4]) k
      exact (hh.eq_zero (hs k)).1 this
  obtain ⟨φ, hφ, hφx⟩ := exists_homOn_closure h2
  have h3 : Subfield.closure (Set.range x) = A ⊔ L := by
    have : Set.range x = (A : Set Ω) ∪ L := by
      ext y
      simp [x]
    rw [this, Subfield.closure_union, Subfield.closure_eq, Subfield.closure_eq]
  rw [h3] at hφ
  exact ⟨φ, hφ, fun y hy ↦ hφx (Sum.inl ⟨y, hy⟩), fun y hy ↦ hφx (Sum.inr ⟨y, hy⟩)⟩

end P0096
