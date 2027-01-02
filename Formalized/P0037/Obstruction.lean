module

public import Formalized.P0037.Count
public import Formalized.P0037.Recoverable
public import Mathlib.Algebra.CharP.Lemmas

/-!
# Applying the dimension bound to field quotients

For the multiplicative and additive group, translate one fresh generic by the values of
a recoverable map. If independent generics cannot lie in the same class, this contradicts
the dimension bound.
-/

@[expose] public section

universe u v w w'

open FirstOrder FirstOrder.Language Cardinal Set

namespace P0037.Geometry

variable {L : Language.{u, v}} {K : Type w} [L.Structure K] {κ : Cardinal.{w}}
  {F : Type w'} [Field F] (G : Geometry L κ K F)
  [BigMonster L κ K] [RegularUncountable κ] [IsSimpleIn L K]

theorem obstruction {R : F → F → Prop} (hrefl : ∀ x, R x x)
    (ht : ∀ x y z, R x y → R y z → R x z)
    (hr : ∀ τ : F ≃+* F, ∀ x y, R x y → R (τ x) (τ y))
    (hsep : ∀ x y, G.Gen x → G.Gen y → R x y →
      ¬ L.ForkIndep G.base (G.pts x) (G.pts y))
    {f : F → F} (hf : Recoverable f) (shift : F → F → F)
    (hg : ∀ (H : Geometry L κ K F) z t, H.Gen z → t ≠ 0 →
      L.ForkIndep H.base (H.pts z) (H.pts (f t)) → H.Gen (shift z t))
    (hs : ∀ z t, R z (shift z t))
    (hm : ∀ (S : Subfield F) z t, z ≠ 0 → z ∈ S → shift z t ∈ S → f t ∈ S) : False := by
  obtain ⟨H, h⟩ := G.shared hrefl ht hr hsep
  obtain ⟨t, hgen, hi⟩ := H.independent H.r
  obtain ⟨u, hu, hrec⟩ := hf H.constants H.constants_infinite H.r t fun i => (hgen i).ne_zero
  let v : Fin (H.r+1) → F := Fin.cons u t
  have hn : ∀ i, v i ≠ 0 := Fin.cases hu fun i => (hgen i).ne_zero
  obtain ⟨z, hz, hiz⟩ := H.fresh ((⋃ i, H.pts (t i)) ∪ ⋃ j, H.pts (f (v j)))
  have hw (i) : H.Gen (shift z (v i)) := hg H z (v i) hz (hn i)
    (hiz.mono_right ((subset_iUnion (fun j => H.pts (f (v j))) i).trans subset_union_right))
  apply (h z hz).no_recovery hz (hrefl z) hw (fun i => hs z (v i)) hgen hi
    (hiz.mono_right subset_union_left)
  intro S hS hzs hws
  have he (i) := hm S z (v i) hz.ne_zero hzs (hws i)
  exact hrec S hS (fun i => he i.succ) (he 0)

include G

/-- Surjectivity of a positive power map follows from recovery. -/
theorem power {p : ℕ} (hp : 0 < p) (hf : Recoverable (fun x : F => x ^ p)) :
    Function.Surjective (fun x : F => x ^ p) := by
  intro c
  by_contra h
  have hc : c ≠ 0 := fun e => h ⟨0, (zero_pow hp.ne').trans e.symm⟩
  let R (x y : F) := ∃ t : F, y = t ^ p * x
  have hr (τ : F ≃+* F) (x y) : R x y → R (τ x) (τ y) := by
    rintro ⟨t, rfl⟩
    exact ⟨τ t, by rw [map_mul, map_pow]⟩
  have ht (x y z) : R x y → R y z → R x z := by
    rintro ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨t*s, by rw [mul_pow, mul_assoc]⟩
  refine G.obstruction (fun x => ⟨1, by rw [one_pow, one_mul]⟩) ht hr
    (G.separate hr c ?_) hf (fun z t => t ^ p * z)
    (fun _ _ _ hz hn hi => (hz.mul hi (.self _ _) (pow_ne_zero _ hn)).1)
    (fun _ t => ⟨t, rfl⟩) ?_
  · intro x y hx hy hxy hi
    obtain ⟨τ, he, hfix⟩ := lift_conj (hy.scale hi (Fixed.self G c).right hc)
    have e := hr τ _ _ hxy
    rw [hfix x (Fixed.self G x).left, he] at e
    obtain ⟨s, hs⟩ := e
    obtain ⟨t, ht⟩ := hxy
    have hn := (mul_ne_zero_iff.1 (ht ▸ hy.ne_zero : t ^ p * x ≠ 0)).1
    rw [ht, ← mul_assoc] at hs
    refine h ⟨s/t, ?_⟩
    change (s/t) ^ p = c
    rw [div_pow, div_eq_iff hn, mul_right_cancel₀ hx.ne_zero hs]
  intro S z t hn hz hw
  simpa only [mul_div_cancel_right₀ _ hn] using S.div_mem hw hz

/-- Surjectivity of the Artin–Schreier map follows from recovery. -/
theorem artinSchreier (p : ℕ) [Fact p.Prime] [CharP F p]
    (hf : Recoverable (fun x : F => x ^ p - x)) :
    Function.Surjective (fun x : F => x ^ p - x) := by
  intro c
  by_contra h
  let R (x y : F) := ∃ t : F, y = x + (t ^ p - t)
  have hr (τ : F ≃+* F) (x y) : R x y → R (τ x) (τ y) := by
    rintro ⟨t, rfl⟩
    exact ⟨τ t, by rw [map_add, map_sub, map_pow]⟩
  have ht (x y z) : R x y → R y z → R x z := by
    rintro ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨s+t, by rw [add_pow_char]; abel⟩
  refine G.obstruction (fun x => ⟨1, by rw [one_pow, sub_self, add_zero]⟩) ht hr
    (G.separate hr c ?_) hf (fun z t => z + (t ^ p - t))
    (fun _ _ _ hz _ hi => (hz.add hi (.self _ _)).1) (fun _ t => ⟨t, rfl⟩) ?_
  · intro x y _ hy hxy hi
    obtain ⟨τ, he, hfix⟩ := lift_conj (hy.translate hi (Fixed.self G c).right)
    have e := hr τ _ _ hxy
    rw [hfix x (Fixed.self G x).left, he] at e
    obtain ⟨s, hs⟩ := e
    obtain ⟨t, ht⟩ := hxy
    rw [ht, add_assoc] at hs
    refine h ⟨s-t, ?_⟩
    change (s-t) ^ p - (s-t) = c
    rw [sub_pow_char, ← add_sub_cancel_left (t ^ p - t) c, add_left_cancel hs]
    abel
  intro S z t _ hz hw
  simpa only [add_sub_cancel_left] using S.sub_mem hw hz

end P0037.Geometry
