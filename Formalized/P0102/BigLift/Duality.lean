module

public import Formalized.P0102.BigLift.Cost
public import Formalized.P0102.PlaneLift.Main

/-!
# Duality: a small generic point in an extension, or a small section

This file is Step 1 of the proof that is described in `Formalized.P0102.BigLift.Main`.

Let `F` be a field over `K` and `u ≠ 0` a tuple of `F` such that every element of `F` is a
quotient of two forms of the same degree at `u`. For a real number `t`, either the height of `K`
extends to `F` with `h(u) ≤ t`, or there are forms `G a` of a degree `M ≥ 1`, for the elements
`a` of a finite subset `A` of `K`, with `G a (u) = c * a` and `M t + cost G < h(A)`
(`P0102.BigLift.exists_height_or_certificate`, Proposition 1).

A *representation* of a finite subset `S` of `F` is a family of forms `G s` of one degree `M` with
`G s (u) = c * s` for a constant `c ≠ 0` (`P0102.BigLift.IsRep`); its value is `M t + cost G`.
The infimum of the values of the representations of `S` is `P0102.BigLift.dualHeight`. If the
second case fails (`P0102.BigLift.NoCertificate`), then this is a subadditive height
(`isSubadditiveHeight_dualHeight`) that extends the height of `K` (`dualHeight_image`), and its
value at the set of the `u i` is at most `t` (`dualHeight_image_le`). A minimal subadditive height
below it is a global height (`P0102.PlaneLift.exists_minimal_le`,
`P0102.GVFHeight.mul_eq_of_minimal`).
-/

@[expose] public section

universe w

open MvPolynomial
open scoped Pointwise

namespace P0102.BigLift

variable {e : ℝ} {K : Type w} [Field K] {H : GVFHeight e K} (R : H.Repr) {F : Type w} [Field F]
  (f : K →+* F) {m : ℕ} (u : Fin m → F) (t : ℝ)

/-- A representation of the finite set `S`: forms `G s` of degree `M` for the elements `s` of `S`
with `G s (u) = c * s`, for a constant `c ≠ 0`. -/
def IsRep (S : Finset F) (M : ℕ) (c : F) (G : F → MvPolynomial (Fin m) K) : Prop :=
  c ≠ 0 ∧ (∀ s ∈ S, (G s).IsHomogeneous M) ∧ ∀ s ∈ S, (G s).eval₂ f u = c * s

/-- The values `M t + cost G` of the representations of the finite set `S`. -/
def repValues (S : Finset F) : Set ℝ :=
  {τ | ∃ (M : ℕ) (c : F) (G : F → MvPolynomial (Fin m) K), IsRep f u S M c G ∧
    τ = M * t + polyCost R (fun s : S => G s)}

open Classical in
/-- The infimum of the values of the representations of `S`, and `0` if `S` has no element
different from `0`. -/
noncomputable def dualHeight (S : Finset F) : ℝ :=
  if ∃ a ∈ S, a ≠ 0 then sInf (repValues R f u t S) else 0

/-- The statement that there is no certificate, also for the degree `0`: the value of every
representation of a finite subset of `K` is at least the height of the subset. -/
def NoCertificate : Prop :=
  ∀ (M : ℕ) (A : Finset K) (G : K → MvPolynomial (Fin m) K) (c : F), (∃ a ∈ A, a ≠ 0) →
    (∀ a ∈ A, (G a).IsHomogeneous M) → c ≠ 0 → (∀ a ∈ A, (G a).eval₂ f u = c * f a) →
    H.height (fun a : A => (a : K)) ≤ M * t + polyCost R (fun a : A => G a)

variable {R f u t}

/-- The form of a representation that belongs to an element different from `0` is not `0`. -/
theorem IsRep.ne_zero {S : Finset F} {M : ℕ} {c : F} {G : F → MvPolynomial (Fin m) K}
    (h : IsRep f u S M c G) {s : F} (hs : s ∈ S) (hs0 : s ≠ 0) : G s ≠ 0 := by
  intro h0
  have h1 := h.2.2 s hs
  rw [h0, eval₂_zero] at h1
  exact mul_ne_zero h.1 hs0 h1.symm

/-- Every finite set has a representation: take a common denominator. -/
theorem repValues_nonempty
    (hu : ∀ s : F, ∃ (M : ℕ) (P Q : MvPolynomial (Fin m) K), P.IsHomogeneous M ∧
      Q.IsHomogeneous M ∧ Q.eval₂ f u ≠ 0 ∧ s * Q.eval₂ f u = P.eval₂ f u) (S : Finset F) :
    (repValues R f u t S).Nonempty := by
  classical
  choose M P Q hP hQ hQ0 hPQ using hu
  refine ⟨_, ∑ s ∈ S, M s, ∏ s ∈ S, (Q s).eval₂ f u, fun s => P s * ∏ s' ∈ S.erase s, Q s',
    ⟨?_, ?_, ?_⟩, rfl⟩
  · exact Finset.prod_ne_zero_iff.2 fun s _ => hQ0 s
  · intro s hs
    rw [← Finset.add_sum_erase S M hs]
    exact (hP s).mul (IsHomogeneous.prod _ _ _ fun s' _ => hQ s')
  · intro s hs
    rw [eval₂_mul, eval₂_prod, ← hPQ, ← Finset.mul_prod_erase S _ hs]
    ring

/-- A representation of degree `0` of a subset of `K` has the height of the subset as its value;
so the statement that there is no certificate of a degree `≥ 1` gives the same for all degrees. -/
theorem noCertificate_of_not_exists
    (h : ¬∃ (M : ℕ) (A : Finset K) (G : K → MvPolynomial (Fin m) K) (c : F), 1 ≤ M ∧
      (∃ a ∈ A, a ≠ 0) ∧ (∀ a ∈ A, (G a).IsHomogeneous M) ∧ c ≠ 0 ∧
      (∀ a ∈ A, (G a).eval₂ f u = c * f a) ∧
      M * t + polyCost R (fun a : A => G a) < H.height (fun a : A => (a : K))) :
    NoCertificate R f u t := by
  intro M A G c hA hG hc hev
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · obtain ⟨a₀, ha₀, ha₀0⟩ := hA
    have hC : ∀ a ∈ A, G a = C ((G a).coeff 0) := fun a ha =>
      totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 (hG a ha))
    have hf : ∀ a ∈ A, f ((G a).coeff 0) = c * f a := fun a ha => by
      rw [← hev a ha, hC a ha, eval₂_C, coeff_C, ite_eq_left rfl]
    have hfa : f a₀ ≠ 0 := (map_ne_zero f).2 ha₀0
    set d : K := (G a₀).coeff 0 / a₀ with hd
    have hcd : c = f d := by
      rw [hd, map_div₀, hf a₀ ha₀, mul_div_cancel_right₀ c hfa]
    have hd0 : d ≠ 0 := fun h0 => hc (by rw [hcd, h0, map_zero])
    have hGa : ∀ a ∈ A, (G a).coeff 0 = d * a := fun a ha =>
      f.injective (by rw [hf a ha, hcd, map_mul])
    have hfam : (fun a : A => G a) = fun a : A => C (d * (a : K)) := by
      funext a
      rw [hC a a.2, hGa a a.2]
    have hne : (fun a : A => d * (a : K)) ≠ 0 := fun h0 =>
      mul_ne_zero hd0 ha₀0 (congrFun h0 ⟨a₀, ha₀⟩)
    rw [hfam, polyCost_C R hne, H.height_mul_left hd0]
    simp
  · by_contra hlt
    exact h ⟨M, A, G, c, hM, hA, hG, hc, hev, not_le.1 hlt⟩

/-- If there is no certificate, the value of a representation of a set with an element different
from `0` is not negative. -/
theorem nonneg_of_mem_repValues (hK : NoCertificate R f u t) {S : Finset F}
    (hS : ∃ a ∈ S, a ≠ 0) {τ : ℝ} (hτ : τ ∈ repValues R f u t S) : 0 ≤ τ := by
  classical
  obtain ⟨s, hs, hs0⟩ := hS
  obtain ⟨M, c, G, hrep, rfl⟩ := hτ
  have h1 := hK M {1} (fun _ => G s) (c * s) ⟨1, Finset.mem_singleton_self 1, one_ne_zero⟩
    (fun a _ => hrep.2.1 s hs) (mul_ne_zero hrep.1 hs0)
    (fun a ha => by rw [Finset.mem_singleton.1 ha, map_one, mul_one]; exact hrep.2.2 s hs)
  have h2 : H.height (fun a : ({1} : Finset K) => (a : K)) = 0 := by
    have : Nonempty ({1} : Finset K) := ⟨⟨1, Finset.mem_singleton_self 1⟩⟩
    rw [show (fun a : ({1} : Finset K) => (a : K)) = 1 from
      funext fun a => Finset.mem_singleton.1 a.2]
    exact H.height_one
  have h3 : polyCost R (fun _ : ({1} : Finset K) => G s) ≤ polyCost R (fun s : S => G s) :=
    polyCost_comp_le R (fun s : S => G s) (fun _ => ⟨s, hs⟩)
      ⟨⟨1, Finset.mem_singleton_self 1⟩, hrep.ne_zero hs hs0⟩
  linarith

/-- The infimum is at most the value of every representation. -/
theorem dualHeight_le (hK : NoCertificate R f u t) {S : Finset F} (hS : ∃ a ∈ S, a ≠ 0) {τ : ℝ}
    (hτ : τ ∈ repValues R f u t S) : dualHeight R f u t S ≤ τ := by
  rw [dualHeight, ite_eq_left hS]
  exact csInf_le ⟨0, fun _ h => nonneg_of_mem_repValues hK hS h⟩ hτ

/-- A lower bound for the values of all representations is a lower bound for the infimum. -/
theorem le_dualHeight (hne : ∀ S, (repValues R f u t S).Nonempty) {S : Finset F}
    (hS : ∃ a ∈ S, a ≠ 0) {x : ℝ} (hx : ∀ τ ∈ repValues R f u t S, x ≤ τ) :
    x ≤ dualHeight R f u t S := by
  rw [dualHeight, ite_eq_left hS]
  exact le_csInf (hne S) hx

variable [DecidableEq F]

/-- The value of a product of two sets is at most the sum of the values. -/
theorem dualHeight_mul_le (hK : NoCertificate R f u t) {S T : Finset F} (hS : ∃ a ∈ S, a ≠ 0)
    (hT : ∃ a ∈ T, a ≠ 0) {τ τ' : ℝ} (hτ : τ ∈ repValues R f u t S)
    (hτ' : τ' ∈ repValues R f u t T) : dualHeight R f u t (S * T) ≤ τ + τ' := by
  obtain ⟨a, ha, ha0⟩ := hS
  obtain ⟨b, hb, hb0⟩ := hT
  obtain ⟨M, c, G, hrep, rfl⟩ := hτ
  obtain ⟨M', c', G', hrep', rfl⟩ := hτ'
  have hab : a * b ∈ S * T := Finset.mul_mem_mul ha hb
  have hST : ∃ x ∈ S * T, x ≠ 0 := ⟨a * b, hab, mul_ne_zero ha0 hb0⟩
  have hdec : ∀ x ∈ S * T, ∃ y z, y ∈ S ∧ z ∈ T ∧ y * z = x := fun x hx => by
    obtain ⟨y, hy, z, hz, h⟩ := Finset.mem_mul.1 hx
    exact ⟨y, z, hy, hz, h⟩
  choose! y z hy hz hyz using hdec
  have hnew : IsRep f u (S * T) (M + M') (c * c') fun x => G (y x) * G' (z x) := by
    refine ⟨mul_ne_zero hrep.1 hrep'.1, fun x hx => ?_, fun x hx => ?_⟩
    · exact (hrep.2.1 _ (hy x hx)).mul (hrep'.2.1 _ (hz x hx))
    · rw [eval₂_mul, hrep.2.2 _ (hy x hx), hrep'.2.2 _ (hz x hx)]
      calc c * y x * (c' * z x) = c * c' * (y x * z x) := by ring
        _ = c * c' * x := by rw [hyz x hx]
  have h1 : polyCost R (fun x : ↥(S * T) => G (y x) * G' (z x)) ≤
      polyCost R (fun p : S × T => G p.1 * G' p.2) :=
    polyCost_comp_le R (fun p : S × T => G p.1 * G' p.2)
      (fun x : ↥(S * T) => (⟨y x, hy x x.2⟩, ⟨z x, hz x x.2⟩))
      ⟨⟨a * b, hab⟩, hnew.ne_zero hab (mul_ne_zero ha0 hb0)⟩
  have h2 : polyCost R (fun p : S × T => G p.1 * G' p.2) ≤
      polyCost R (fun s : S => G s) + polyCost R (fun s : T => G' s) :=
    polyCost_mul_le R (G := fun s : S => G s) (G' := fun s : T => G' s)
      (fun h => hrep.ne_zero ha ha0 (congrFun h ⟨a, ha⟩))
      (fun h => hrep'.ne_zero hb hb0 (congrFun h ⟨b, hb⟩))
  have h3 := dualHeight_le hK hST ⟨M + M', c * c', _, hnew, rfl⟩
  push_cast at h3
  linarith

/-- The value of `S + S` is at most the value of `S` plus the error. -/
theorem dualHeight_add_le (hK : NoCertificate R f u t) {S : Finset F}
    (hSS : ∃ a ∈ S + S, a ≠ 0) {τ : ℝ} (hτ : τ ∈ repValues R f u t S) :
    dualHeight R f u t (S + S) ≤ τ + e := by
  obtain ⟨a, ha, ha0⟩ := hSS
  obtain ⟨M, c, G, hrep, rfl⟩ := hτ
  have hdec : ∀ x ∈ S + S, ∃ y z, y ∈ S ∧ z ∈ S ∧ y + z = x := fun x hx => by
    obtain ⟨y, hy, z, hz, h⟩ := Finset.mem_add.1 hx
    exact ⟨y, z, hy, hz, h⟩
  choose! y z hy hz hyz using hdec
  have hnew : IsRep f u (S + S) M c fun x => G (y x) + G (z x) := by
    refine ⟨hrep.1, fun x hx => ?_, fun x hx => ?_⟩
    · exact (hrep.2.1 _ (hy x hx)).add (hrep.2.1 _ (hz x hx))
    · rw [eval₂_add, hrep.2.2 _ (hy x hx), hrep.2.2 _ (hz x hx), ← mul_add, hyz x hx]
  have hne := hnew.ne_zero ha ha0
  have h1 : polyCost R (fun x : ↥(S + S) => G (y x) + G (z x)) ≤
      polyCost R (fun p : S × S => G p.1 + G p.2) :=
    polyCost_comp_le R (fun p : S × S => G p.1 + G p.2)
      (fun x : ↥(S + S) => (⟨y x, hy x x.2⟩, ⟨z x, hz x x.2⟩)) ⟨⟨a, ha⟩, hne⟩
  have h2 : polyCost R (fun p : S × S => G p.1 + G p.2) ≤
      polyCost R (fun s : S => G s) + H.ht 2 :=
    polyCost_add_le R (fun s : S => G s) ⟨⟨y a, hy a ha⟩, ⟨z a, hz a ha⟩, hne⟩
  have h3 : H.ht 2 ≤ e := by
    rw [← one_add_one_eq_two]
    exact H.toFun_two_one_le
  have h4 := dualHeight_le hK ⟨a, ha, ha0⟩ ⟨M, c, _, hnew, rfl⟩
  linarith

/-- If there is no certificate, the infimum of the values of the representations is a subadditive
height. -/
theorem isSubadditiveHeight_dualHeight (hne : ∀ S, (repValues R f u t S).Nonempty)
    (hK : NoCertificate R f u t) : IsSubadditiveHeight e (dualHeight R f u t) := by
  refine PlaneLift.isSubadditiveHeight_of_parts H.error_nonneg (fun S hS => ?_)
    (fun S T hS hST => ?_) (fun S T hS hT => ?_) (fun S hSS => ?_) (fun a ha => ?_)
  · rw [dualHeight, ite_eq_right]
    push Not
    exact hS
  · have hT : ∃ a ∈ T, a ≠ 0 := hS.imp fun a h => ⟨hST h.1, h.2⟩
    obtain ⟨a, ha, ha0⟩ := hS
    refine le_dualHeight hne hT fun τ hτ => ?_
    obtain ⟨M, c, G, hrep, rfl⟩ := hτ
    have hnew : IsRep f u S M c G :=
      ⟨hrep.1, fun s hs => hrep.2.1 s (hST hs), fun s hs => hrep.2.2 s (hST hs)⟩
    have h1 : polyCost R (fun s : S => G s) ≤ polyCost R (fun s : T => G s) :=
      polyCost_comp_le R (fun s : T => G s) (fun s : S => ⟨s, hST s.2⟩)
        ⟨⟨a, ha⟩, hnew.ne_zero ha ha0⟩
    linarith [dualHeight_le hK ⟨a, ha, ha0⟩ ⟨M, c, G, hnew, rfl⟩]
  · have h1 : dualHeight R f u t (S * T) - dualHeight R f u t T ≤ dualHeight R f u t S :=
      le_dualHeight hne hS fun τ hτ => by
        have h2 : dualHeight R f u t (S * T) - τ ≤ dualHeight R f u t T :=
          le_dualHeight hne hT fun τ' hτ' => by
            linarith [dualHeight_mul_le hK hS hT hτ hτ']
        linarith
    linarith
  · have hS : ∃ a ∈ S, a ≠ 0 := by
      obtain ⟨a, ha, ha0⟩ := hSS
      obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.1 ha
      by_cases hy0 : y = 0
      · exact ⟨z, hz, fun h => ha0 (by rw [hy0, h, add_zero])⟩
      · exact ⟨y, hy, hy0⟩
    have h1 : dualHeight R f u t (S + S) - e ≤ dualHeight R f u t S :=
      le_dualHeight hne hS fun τ hτ => by linarith [dualHeight_add_le hK hSS hτ]
    linarith
  · have hS : ∃ b ∈ ({a} : Finset F), b ≠ 0 := ⟨a, Finset.mem_singleton_self a, ha⟩
    refine le_antisymm ?_ (le_dualHeight hne hS fun τ hτ => nonneg_of_mem_repValues hK hS hτ)
    have hrep : IsRep f u {a} 0 a⁻¹ fun _ => C 1 :=
      ⟨inv_ne_zero ha, fun _ _ => isHomogeneous_C _ _, fun s hs => by
        rw [Finset.mem_singleton.1 hs, eval₂_C, map_one, inv_mul_cancel₀ ha]⟩
    have h1 := dualHeight_le hK hS ⟨0, a⁻¹, _, hrep, rfl⟩
    have : Nonempty ({a} : Finset F) := ⟨⟨a, Finset.mem_singleton_self a⟩⟩
    have h2 : polyCost R (fun _ : ({a} : Finset F) => (C 1 : MvPolynomial (Fin m) K)) = 0 := by
      rw [polyCost_C R (a := fun _ : ({a} : Finset F) => (1 : K))
        (fun h => one_ne_zero (congrFun h ⟨a, Finset.mem_singleton_self a⟩))]
      exact H.height_one
    rw [h2] at h1
    simpa using h1

variable [DecidableEq K]

/-- If there is no certificate, the infimum of the values of the representations extends the
height of the finite subsets of `K`. -/
theorem dualHeight_image (hne : ∀ S, (repValues R f u t S).Nonempty)
    (hK : NoCertificate R f u t) (A : Finset K) :
    dualHeight R f u t (A.image f) = H.setHeight A := by
  have hinv : ∀ a, Function.invFun f (f a) = a := Function.leftInverse_invFun f.injective
  by_cases hA : ∃ a ∈ A, a ≠ 0
  · obtain ⟨a₀, ha₀, ha₀0⟩ := hA
    have hS : ∃ s ∈ A.image f, s ≠ 0 :=
      ⟨f a₀, Finset.mem_image_of_mem f ha₀, (map_ne_zero f).2 ha₀0⟩
    have hx : (fun a : A => (a : K)) ≠ 0 := fun h => ha₀0 (congrFun h ⟨a₀, ha₀⟩)
    rw [GVFHeight.setHeight, max_eq_right (H.height_nonneg hx)]
    refine le_antisymm ?_ (le_dualHeight hne hS fun τ hτ => ?_)
    · have hrep : IsRep f u (A.image f) 0 1 fun s => C (Function.invFun f s) := by
        refine ⟨one_ne_zero, fun _ _ => isHomogeneous_C _ _, fun s hs => ?_⟩
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hs
        rw [eval₂_C, hinv, one_mul]
      have h1 := dualHeight_le hK hS ⟨0, 1, _, hrep, rfl⟩
      have h2 : polyCost R (fun s : A.image f =>
          (C (Function.invFun f s) : MvPolynomial (Fin m) K)) =
          H.height (fun a : A => (a : K)) := by
        rw [polyCost_C R (a := fun s : A.image f => Function.invFun f (s : F))
          (fun h => ha₀0 (by
            have := congrFun h ⟨f a₀, Finset.mem_image_of_mem f ha₀⟩
            simpa [hinv] using this))]
        have hsurj : Function.Surjective
            (fun a : A => (⟨f a, Finset.mem_image_of_mem f a.2⟩ : A.image f)) := by
          rintro ⟨s, hs⟩
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs
          exact ⟨⟨a, ha⟩, rfl⟩
        rw [← H.height_comp_of_surjective hsurj]
        congr 1
        funext a
        exact hinv a
      rw [h2] at h1
      simpa using h1
    · obtain ⟨M, c, G, hrep, rfl⟩ := hτ
      have h1 := hK M A (fun a => G (f a)) c ⟨a₀, ha₀, ha₀0⟩
        (fun a ha => hrep.2.1 _ (Finset.mem_image_of_mem f ha)) hrep.1
        (fun a ha => hrep.2.2 _ (Finset.mem_image_of_mem f ha))
      have h2 : polyCost R (fun a : A => G (f a)) ≤ polyCost R (fun s : A.image f => G s) :=
        polyCost_comp_le R (fun s : A.image f => G s)
          (fun a : A => ⟨f a, Finset.mem_image_of_mem f a.2⟩)
          ⟨⟨a₀, ha₀⟩, hrep.ne_zero (Finset.mem_image_of_mem f ha₀) ((map_ne_zero f).2 ha₀0)⟩
      linarith
  · push Not at hA
    have hx : (fun a : A => (a : K)) = 0 := funext fun a => hA a a.2
    rw [GVFHeight.setHeight, hx, H.height_zero, dualHeight, ite_eq_right]
    · norm_num
    · rintro ⟨s, hs, hs0⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs
      exact hs0 (by rw [hA a ha, map_zero])

omit [DecidableEq K] in
/-- The value of the set of the entries of `u` is at most `t`: the variables represent it. -/
theorem dualHeight_image_le (hK : NoCertificate R f u t) (hu0 : u ≠ 0) :
    dualHeight R f u t (Finset.univ.image u) ≤ t := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu0
  have hui : u i ∈ Finset.univ.image u := Finset.mem_image_of_mem u (Finset.mem_univ i)
  have hdec : ∀ s ∈ Finset.univ.image u, ∃ j, u j = s := fun s hs => by
    obtain ⟨j, -, h⟩ := Finset.mem_image.1 hs
    exact ⟨j, h⟩
  have : Nonempty (Fin m) := ⟨i⟩
  choose! idx hidx using hdec
  have hrep : IsRep f u (Finset.univ.image u) 1 1 fun s => X (idx s) :=
    ⟨one_ne_zero, fun _ _ => isHomogeneous_X _ _, fun s hs => by
      rw [eval₂_X, hidx s hs, one_mul]⟩
  have h1 := dualHeight_le hK ⟨u i, hui, hi⟩ ⟨1, 1, _, hrep, rfl⟩
  have h2 : polyCost R (fun s : Finset.univ.image u => (X (idx s) : MvPolynomial (Fin m) K)) ≤
      polyCost R (fun j : Fin m => (X j : MvPolynomial (Fin m) K)) :=
    polyCost_comp_le R (fun j : Fin m => (X j : MvPolynomial (Fin m) K))
      (fun s : Finset.univ.image u => idx s) ⟨⟨u i, hui⟩, X_ne_zero _⟩
  rw [polyCost_X] at h2
  push_cast at h1
  linarith

omit [DecidableEq F] [DecidableEq K] in
/-- **Proposition 1.** Let every element of `F` be a quotient of two forms of the same degree at
the tuple `u ≠ 0`. Then the height of `K` extends to `F` with `h(u) ≤ t`, or there are forms
`G a` of a degree `M ≥ 1`, for the elements `a` of a finite subset `A` of `K`, with
`G a (u) = c * a` and `M t + cost G < h(A)`. -/
theorem exists_height_or_certificate (R : H.Repr) {F : Type w} [Field F] (f : K →+* F) {m : ℕ}
    (u : Fin m → F)
    (hu : ∀ s : F, ∃ (M : ℕ) (P Q : MvPolynomial (Fin m) K), P.IsHomogeneous M ∧
      Q.IsHomogeneous M ∧ Q.eval₂ f u ≠ 0 ∧ s * Q.eval₂ f u = P.eval₂ f u)
    (hu0 : u ≠ 0) (t : ℝ) :
    (∃ H' : GVFHeight e F, (∀ {n : ℕ} (x : Fin n → K), H'.toFun (f ∘ x) = H.toFun x) ∧
      H'.height u ≤ t) ∨
    ∃ (M : ℕ) (A : Finset K) (G : K → MvPolynomial (Fin m) K) (c : F), 1 ≤ M ∧
      (∃ a ∈ A, a ≠ 0) ∧ (∀ a ∈ A, (G a).IsHomogeneous M) ∧ c ≠ 0 ∧
      (∀ a ∈ A, (G a).eval₂ f u = c * f a) ∧
      M * t + polyCost R (fun a : A => G a) < H.height (fun a : A => (a : K)) := by
  classical
  refine or_iff_not_imp_right.2 fun hcert => ?_
  have hK := noCertificate_of_not_exists hcert
  have hne (S : Finset F) : (repValues R f u t S).Nonempty := repValues_nonempty hu S
  have hp : dualHeight R f u t ∈ H.extensions f :=
    ⟨isSubadditiveHeight_dualHeight hne hK, dualHeight_image hne hK⟩
  obtain ⟨q, hqp, hq⟩ := PlaneLift.exists_minimal_le hp
  refine ⟨hq.prop.1.toGVFHeight (GVFHeight.mul_eq_of_minimal hq), fun {n} x => ?_, ?_⟩
  · by_cases hx : x = 0
    · rw [hx, show f ∘ (0 : Fin n → K) = 0 from funext fun _ => map_zero _,
        GVFHeight.toFun_zero, GVFHeight.toFun_zero]
    · have hx' : f ∘ x ≠ 0 := fun h => hx (funext fun i => by simpa using congrFun h i)
      rw [IsSubadditiveHeight.toGVFHeight_toFun _ _ hx', ← Finset.image_image, hq.prop.2,
        H.setHeight_image hx]
  · rw [GVFHeight.height_fin, IsSubadditiveHeight.toGVFHeight_toFun _ _ hu0]
    exact (hqp _).trans (dualHeight_image_le hK hu0)

end P0102.BigLift
