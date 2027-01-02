module

public import Formalized.P0037.Cyclic
public import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.FieldTheory.Galois.Sylow

/-!
# From surjectivity over finite extensions to separable closedness

Given a separable irreducible polynomial of degree divisible by a prime `p`, take a
splitting field, including the `p`-th cyclotomic polynomial when the characteristic
differs from `p`. Pass to a fixed field of index `p`. The cyclotomic roots are in
this field since they have degree at most `p-1`. Both cases now contradict surjectivity.
-/

@[expose] public section

universe w

open Module Polynomial

namespace P0037

variable {K E : Type w} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
  {p : ℕ}

private theorem primitiveRoots_of_splits (hp : p.Prime) (hn : (p : K) ≠ 0)
    (he : finrank K E = p) (hs : (cyclotomic p E).Splits) :
    (primitiveRoots p K).Nonempty := by
  obtain ⟨z, hz⟩ := hs.exists_eval_eq_zero (degree_cyclotomic_pos p E hp.pos).ne'
  rw [← map_cyclotomic p (algebraMap K E), eval_map_algebraMap] at hz
  have hdiv := minpoly.degree_dvd (IsIntegral.of_finite K z)
  rw [he] at hdiv
  have hle := natDegree_le_of_dvd (minpoly.dvd K z hz) (cyclotomic_ne_zero p K)
  rw [natDegree_cyclotomic, Nat.totient_prime hp] at hle
  have heq := (Nat.dvd_prime hp).1 hdiv |>.resolve_right
    (ne_of_lt (hle.trans_lt (Nat.sub_lt hp.pos Nat.one_pos)))
  obtain ⟨x, hx⟩ := minpoly.natDegree_eq_one_iff.1 heq
  have : NeZero (p : K) := ⟨hn⟩
  refine ⟨x, (mem_primitiveRoots hp.pos).2 (isRoot_cyclotomic_iff.1 ?_)⟩
  rw [IsRoot.def]
  apply (algebraMap K E).injective
  rw [← eval₂_at_apply, hx, map_zero]
  exact hz

/-- It suffices to adjoin the cyclotomic roots when the characteristic differs from
the prime dividing the degree. -/
private theorem no_prime_divisor [IsGalois K E]
    (h : ∀ (F : Type w) [Field F] [Algebra K F] [FiniteDimensional K F], SurjectiveMaps F)
    (hp : p.Prime) (hd : p ∣ finrank K E)
    (hs : (p : K) ≠ 0 → (cyclotomic p E).Splits) : False := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨B, hb⟩ := IsGalois.exists_intermediateField_finrank_pow_prime hp
    (n := 1) (by rwa [pow_one] : p ^ 1 ∣ finrank K E)
  rw [pow_one] at hb
  by_cases hn : (p : K) = 0
  · have : CharP B p := (Algebra.charP_iff K B p).1 ((CharP.charP_iff_prime_eq_zero hp).2 hn)
    exact (h B).no_wild hb
  have hn' : (p : B) ≠ 0 := by simpa only [map_natCast] using (map_ne_zero (algebraMap K B)).2 hn
  exact (h B).no_tame hb hn' (primitiveRoots_of_splits hp hn' hb (hs hn))

/-- A field whose finite extensions satisfy the two surjectivity conditions is
separably closed. -/
theorem isSepClosed_of_surjectiveMaps
    (h : ∀ (F : Type w) [Field F] [Algebra K F] [FiniteDimensional K F], SurjectiveMaps F) :
    IsSepClosed K := by
  apply IsSepClosed.of_exists_root
  intro f _ hi hs
  by_cases hdeg : f.natDegree = 1
  · exact exists_root_of_degree_eq_one (by rw [degree_eq_natDegree hi.ne_zero, hdeg, Nat.cast_one])
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hdeg
  exfalso
  by_cases hn : (p : K) = 0
  · have : IsGalois K f.SplittingField := IsGalois.of_separable_splitting_field hs
    exact no_prime_divisor h hp (hd.trans (hi.natDegree_dvd_finrank (SplittingField.splits f)))
      fun hn' => (hn' hn).elim
  have : NeZero (p : K) := ⟨hn⟩
  have hcop : IsCoprime f (cyclotomic p K) := by
    apply hi.coprime_iff_not_dvd.2
    intro hf
    have hle := natDegree_le_of_dvd hf (cyclotomic_ne_zero p K)
    rw [natDegree_cyclotomic, Nat.totient_prime hp] at hle
    exact (Nat.sub_lt hp.pos Nat.one_pos).not_ge ((Nat.le_of_dvd hi.natDegree_pos hd).trans hle)
  let g := f * cyclotomic p K
  have hg : g.Separable := hs.mul (separable_cyclotomic p K) hcop
  have : IsGalois K g.SplittingField := IsGalois.of_separable_splitting_field hg
  have hall := SplittingField.splits g
  have hne : g.map (algebraMap K g.SplittingField) ≠ 0 := by
    exact Polynomial.map_ne_zero hg.ne_zero
  have hf := hall.of_dvd hne (map_dvd (algebraMap K g.SplittingField) (dvd_mul_right _ _))
  apply no_prime_divisor h hp (hd.trans (hi.natDegree_dvd_finrank hf))
  intro _
  rw [← map_cyclotomic p (algebraMap K g.SplittingField)]
  exact hall.of_dvd hne (map_dvd (algebraMap K g.SplittingField) (dvd_mul_left _ _))

end P0037
