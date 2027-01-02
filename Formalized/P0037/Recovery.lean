module

public import Formalized.P0037.Recoverable
public import Formalized.P0037.Primitive
import Mathlib.FieldTheory.SeparableClosure

/-!
# Recovery for powers and Artin–Schreier values

Adjoin the images to the given infinite field. The tuple of inputs generates a finite
separable extension of this field. Apply the primitive value lemma to find one more image
which generates the entire extension.
-/

@[expose] public section

universe w

open Polynomial IntermediateField Set

namespace P0037

variable {F : Type w} [Field F]

/-- Recovery when the map is polynomial over every subfield, with nonzero derivative at
one, and nonzero inputs are separable over their images. -/
theorem recoverable_of_separable {f : F → F}
    (hpoly : ∀ B : Subfield F, ∃ p : B[X], eval 1 (derivative p) ≠ 0 ∧
      ∀ x : F, aeval x p = f x)
    (hsep : ∀ (B : Subfield F) (x : F), x ≠ 0 → f x ∈ B → IsSeparable B x) :
    Recoverable f := by
  intro A hA n t ht
  let B := Subfield.closure ((A : Set F) ∪ range (f ∘ t))
  have hab : A ≤ B := subset_union_left.trans Subfield.subset_closure
  have : Infinite B := Infinite.of_injective _ (Subfield.inclusion hab).injective
  have hs : ∀ x ∈ range t, IsSeparable B x := by
    rintro _ ⟨i, rfl⟩
    exact hsep B _ (ht i) (Subfield.subset_closure (.inr (mem_range_self i)))
  let E := adjoin B (range t)
  have : Algebra.IsSeparable B E := (isSeparable_adjoin_iff_isSeparable B F).2 hs
  have : FiniteDimensional B E := finiteDimensional_adjoin fun _ hx => (hs _ hx).isIntegral
  obtain ⟨p, hp, he⟩ := hpoly B
  obtain ⟨u, hu, hg⟩ := primitive_value (E := E) hp
  refine ⟨u, (map_ne_zero E.val).2 hu, ?_⟩
  intro S hS hft hfu i
  have hbs : B ≤ S := Subfield.closure_le.2 <| union_subset hS (range_subset_iff.2 hft)
  let D : IntermediateField B E :=
    (S.toIntermediateField (K := B) fun x => hbs x.property).comap E.val
  have hd : B⟮aeval u p⟯ ≤ D := by
    apply adjoin_simple_le_iff.2
    change E.val (aeval u p) ∈ S
    rw [← aeval_algHom_apply, he]
    exact hfu
  rw [hg] at hd
  exact hd (show (⟨t i, subset_adjoin B _ (mem_range_self i)⟩ : E) ∈ (⊤ : IntermediateField B E)
    from mem_top)

/-- The power map when the exponent is not divisible by the characteristic. -/
theorem recoverable_power (p : ℕ) (hp : (p : F) ≠ 0) :
    Recoverable (fun x : F => x ^ p) := by
  have hn (B : Subfield F) : (p : B) ≠ 0 := by
    apply (map_ne_zero (algebraMap B F)).1
    rwa [map_natCast]
  apply recoverable_of_separable
  · intro B
    exact ⟨X ^ p, by simp [derivative_X_pow, hn B], fun x => by simp⟩
  intro B x hx h
  let a : B := ⟨x ^ p, h⟩
  have ha : a ≠ 0 := fun e => pow_ne_zero p hx (congrArg Subtype.val e)
  exact (separable_X_pow_sub_C a (hn B) ha).of_dvd
    (minpoly.dvd B x (by rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]; rfl))

/-- The Artin–Schreier map in positive characteristic. -/
theorem recoverable_artinSchreier (p : ℕ) [CharP F p] :
    Recoverable (fun x : F => x ^ p - x) := by
  have hn (B : Subfield F) : (p : B) = 0 :=
    (algebraMap B F).injective (by rw [map_natCast, CharP.cast_eq_zero F p, map_zero])
  apply recoverable_of_separable
  · intro B
    exact ⟨X ^ p - X, by simp [derivative_X_pow], fun x => by simp⟩
  intro B x _ h
  let a : B := ⟨x ^ p - x, h⟩
  have hsep : (X ^ p - X - C a).Separable := by
    rw [separable_def]
    simp only [derivative_sub, derivative_X_pow, hn B, map_zero, zero_mul, derivative_X,
      derivative_C, sub_zero, zero_sub]
    exact IsCoprime.neg_right ⟨0, 1, by simp⟩
  exact hsep.of_dvd (minpoly.dvd B x
    (by rw [map_sub, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]; rfl))

end P0037
