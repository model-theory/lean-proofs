module

public import Formalized.P0102.SetHeight
public import Formalized.P0160.Annihilator
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Certificates in a compositum and elements of the tensor product

Let `U` and `V` be extensions of a field `D` such that the ring `U ⊗ V` over `D` is reduced, and let
`F` be the field of fractions of the quotient of this ring by a minimal prime ideal. We consider an
obstruction to a common extension of heights as in `P0160.NoCertificate`: finite sets `S, P ⊆ U` and
`T, Q ⊆ V`, a finite set `W ⊆ F` and `c ≠ 0` in `F` such that all products `s * t * w` are sums of
`2 ^ r` elements of `c * P * Q * W`.

Then there are finite sets `W₁ ⊆ U`, `W₂ ⊆ V` and a number `k` such that for every `N` there is an
element `Θ ≠ 0` of `U ⊗ V` with the following property: for `s ∈ S ^ N` and `t ∈ T ^ N` the product
`(s ⊗ t) * Θ` is a sum of at most `2 ^ (r * N) * k` products `p ⊗ q` with `p ∈ P ^ N * W₁` and
`q ∈ Q ^ N * W₂` (`P0160.exists_forall_pow_tensor`).

In `F` one can take `Θ = c ^ (-N) * w`. All equations are between the images of elements of one
finitely generated subring of `U ⊗ V`, so they hold in `U ⊗ V` after multiplication by an element
outside of the prime ideal (`P0160.exists_forall_mul_eq_zero`). In the paper on P0160 the
corresponding step is Lemma 8.4, which uses a finite Galois extension of `D` and generic points of
varieties over complete fields.
-/

@[expose] public section

open P0102
open scoped Pointwise TensorProduct

namespace P0160

/-- An element of `sums k X` is a sum of `2 ^ k` elements of `X`. -/
theorem exists_eq_sum_of_mem_sums {F : Type*} [Field F] [DecidableEq F] {X : Finset F} (k : ℕ)
    {x : F} (hx : x ∈ sums k X) : ∃ (β : Type) (_ : Fintype β) (h : β → F),
      Fintype.card β = 2 ^ k ∧ (∀ i, h i ∈ X) ∧ x = ∑ i, h i := by
  induction k generalizing x with
  | zero => exact ⟨Unit, inferInstance, fun _ => x, by simp, fun _ => hx, by simp⟩
  | succ k ih =>
    rw [sums_succ] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hx
    obtain ⟨β, _, h, h1, h2, rfl⟩ := ih ha
    obtain ⟨β', _, h', h1', h2', rfl⟩ := ih hb
    refine ⟨β ⊕ β', inferInstance, Sum.elim h h', ?_, ?_, by simp⟩
    · rw [Fintype.card_sum, h1, h1']
      ring
    · rintro (i | i)
      exacts [h2 i, h2' i]

variable {D U V F : Type*} [Field D] [Field U] [Field V] [Field F] [Algebra D U] [Algebra D V]
  [DecidableEq U] [DecidableEq V] [DecidableEq F]

/-- The embedding of `U` into a field that is a quotient of a subring of `U ⊗ V`. -/
noncomputable def leftHom (π : U ⊗[D] V →+* F) : U →+* F :=
  π.comp Algebra.TensorProduct.includeLeftRingHom

/-- The embedding of `V` into a field that is a quotient of a subring of `U ⊗ V`. -/
noncomputable def rightHom (π : U ⊗[D] V →+* F) : V →+* F :=
  π.comp (Algebra.TensorProduct.includeRight : V →ₐ[D] U ⊗[D] V).toRingHom

omit [DecidableEq U] [DecidableEq V] [DecidableEq F] in
theorem map_tmul_eq (π : U ⊗[D] V →+* F) (u : U) (v : V) :
    π (u ⊗ₜ v) = leftHom π u * rightHom π v := by
  have h1 : u ⊗ₜ[D] v = (u ⊗ₜ 1) * (1 ⊗ₜ v) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [h1, map_mul]
  rfl

omit [DecidableEq U] [DecidableEq V] in
/-- Finitely many elements of the field have a common denominator. -/
theorem exists_common_denominator {π : U ⊗[D] V →+* F}
    (hfrac : ∀ x : F, ∃ a b, π b ≠ 0 ∧ x * π b = π a) (W : Finset F) :
    ∃ d : U ⊗[D] V, π d ≠ 0 ∧ ∀ w ∈ W, ∃ a, π a = π d * w := by
  choose num den hden hnum using hfrac
  refine ⟨∏ w ∈ W, den w, ?_, fun w hw => ⟨num w * ∏ w' ∈ W.erase w, den w', ?_⟩⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun w _ => hden w
  · rw [map_mul, ← hnum, ← Finset.mul_prod_erase W den hw, map_mul]
    ring

/-- **The powers of a certificate.** See the explanation at the head of the file. -/
theorem exists_forall_pow_tensor [IsReduced (U ⊗[D] V)] {π : U ⊗[D] V →+* F}
    (hπ : RingHom.ker π ∈ minimalPrimes (U ⊗[D] V))
    (hfrac : ∀ x : F, ∃ a b, π b ≠ 0 ∧ x * π b = π a) {S P : Finset U} {T Q : Finset V} {c : F}
    {W : Finset F} {r : ℕ} (hS : ∃ a ∈ S, a ≠ 0) (hT : ∃ a ∈ T, a ≠ 0) (hc : c ≠ 0)
    (hW : ∃ a ∈ W, a ≠ 0) (h : S.image (leftHom π) * T.image (rightHom π) * W ⊆
      sums r ({c} * (P.image (leftHom π) * Q.image (rightHom π)) * W)) :
    ∃ (W₁ : Finset U) (W₂ : Finset V) (k : ℕ), ∀ N : ℕ, ∃ Θ : U ⊗[D] V, Θ ≠ 0 ∧
      ∀ s ∈ S ^ N, ∀ t ∈ T ^ N, ∃ (β : Type) (_ : Fintype β) (p : β → U) (q : β → V),
        Fintype.card β ≤ 2 ^ (r * N) * k ∧ (∀ i, p i ∈ P ^ N * W₁) ∧ (∀ i, q i ∈ Q ^ N * W₂) ∧
          (s ⊗ₜ[D] t) * Θ = ∑ i, p i ⊗ₜ[D] q i := by
  classical
  set f := leftHom π with hf
  set g := rightHom π with hg
  have hfg (u v) : π (u ⊗ₜ v) = f u * g v := map_tmul_eq π u v
  -- a common denominator of the elements of `W`
  obtain ⟨d, hd, hdW⟩ := exists_common_denominator hfrac W
  set W' : Finset F := {π d} * W with hW'
  have hlift (w : F) : ∃ a : U ⊗[D] V, w ∈ W' → π a = w := by
    by_cases hw : w ∈ W'
    · obtain ⟨b, hb, w', hw', rfl⟩ := Finset.mem_mul.1 hw
      obtain ⟨a, ha⟩ := hdW w' hw'
      exact ⟨a, fun _ => by rw [ha, Finset.mem_singleton.1 hb]⟩
    · exact ⟨0, fun h => (hw h).elim⟩
  choose ω hω using hlift
  have h' : S.image f * T.image g * W' ⊆ sums r ({c} * (P.image f * Q.image g) * W') := by
    rw [hW', mul_left_comm, mul_left_comm ({c} * (P.image f * Q.image g)) {π d} W]
    exact (Finset.mul_subset_mul_left h).trans (mul_sums_subset r _ _)
  -- the powers of the relation
  have hexp (N : ℕ) {s : U} {t : V} {w : F} (hs : s ∈ S ^ N) (ht : t ∈ T ^ N) (hw : w ∈ W') :
      ∃ (β : Type) (_ : Fintype β) (p : β → U) (q : β → V) (v : β → F),
        Fintype.card β = 2 ^ (r * N) ∧ (∀ i, p i ∈ P ^ N) ∧ (∀ i, q i ∈ Q ^ N) ∧ (∀ i, v i ∈ W') ∧
          f s * g t * w = c ^ N * ∑ i, f (p i) * g (q i) * v i := by
    have h1 : f s * g t * w ∈ (S.image f * T.image g) ^ N * W' := by
      refine Finset.mul_mem_mul ?_ hw
      rw [mul_pow, ← Finset.image_pow, ← Finset.image_pow]
      exact Finset.mul_mem_mul (Finset.mem_image_of_mem _ hs) (Finset.mem_image_of_mem _ ht)
    obtain ⟨β, _, x, hβ, hx, hsum⟩ := exists_eq_sum_of_mem_sums _ (pow_mul_subset_sums h' N h1)
    have h2 (i) : ∃ p ∈ P ^ N, ∃ q ∈ Q ^ N, ∃ v ∈ W', x i = c ^ N * (f p * g q * v) := by
      have h3 := hx i
      rw [mul_pow, mul_pow, Finset.singleton_pow, ← Finset.image_pow, ← Finset.image_pow] at h3
      obtain ⟨a, ha, v, hv, hav⟩ := Finset.mem_mul.1 h3
      obtain ⟨c', hc', b, hb, rfl⟩ := Finset.mem_mul.1 ha
      obtain ⟨p', hp', q', hq', rfl⟩ := Finset.mem_mul.1 hb
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hq'
      rw [Finset.mem_singleton] at hc'
      exact ⟨p, hp, q, hq, v, hv, by rw [← hav, hc']; ring⟩
    choose p hp q hq v hv hx' using h2
    refine ⟨β, _, p, q, v, hβ, hp, hq, hv, ?_⟩
    rw [hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hx' i
  obtain ⟨w₀, hw₀, hw₀'⟩ : ∃ w ∈ W', w ≠ 0 := by
    obtain ⟨w, hw, hw'⟩ := hW
    exact ⟨π d * w, Finset.mul_mem_mul (Finset.mem_singleton_self _) hw, mul_ne_zero hd hw'⟩
  obtain ⟨s₀, hs₀, hs₀'⟩ := hS
  obtain ⟨t₀, ht₀, ht₀'⟩ := hT
  -- a finitely generated subring that contains all elements that occur
  let G : Finset (U ⊗[D] V) := (insert s₀⁻¹ (S ∪ P)).image (fun u => u ⊗ₜ[D] (1 : V)) ∪
    (insert t₀⁻¹ (T ∪ Q)).image (fun v => (1 : U) ⊗ₜ[D] v) ∪ W'.image ω
  let R₁ : Subalgebra D (U ⊗[D] V) := Algebra.adjoin D (G : Set (U ⊗[D] V))
  have hR₁ : IsNoetherianRing R₁ := isNoetherianRing_of_fg ⟨G, rfl⟩
  have hG {x : U ⊗[D] V} (hx : x ∈ G) : x ∈ R₁ := Algebra.subset_adjoin hx
  have hG₁ {u : U} (hu : u ∈ insert s₀⁻¹ (S ∪ P)) : u ⊗ₜ[D] (1 : V) ∈ R₁ :=
    hG (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)))
  have hG₂ {v : V} (hv : v ∈ insert t₀⁻¹ (T ∪ Q)) : (1 : U) ⊗ₜ[D] v ∈ R₁ :=
    hG (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)))
  have hG₃ {w : F} (hw : w ∈ W') : ω w ∈ R₁ :=
    hG (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw))
  have hpow₁ {A : Finset U} (hA : ∀ a ∈ A, a ⊗ₜ[D] (1 : V) ∈ R₁) (N : ℕ) :
      ∀ a ∈ A ^ N, a ⊗ₜ[D] (1 : V) ∈ R₁ := by
    induction N with
    | zero =>
      intro a ha
      rw [pow_zero, Finset.mem_one] at ha
      rw [ha]
      exact R₁.one_mem
    | succ N ih =>
      intro a ha
      rw [pow_succ] at ha
      obtain ⟨b, hb, b', hb', rfl⟩ := Finset.mem_mul.1 ha
      have h1 := R₁.mul_mem (ih b hb) (hA b' hb')
      rwa [Algebra.TensorProduct.tmul_mul_tmul, mul_one] at h1
  have hpow₂ {A : Finset V} (hA : ∀ a ∈ A, (1 : U) ⊗ₜ[D] a ∈ R₁) (N : ℕ) :
      ∀ a ∈ A ^ N, (1 : U) ⊗ₜ[D] a ∈ R₁ := by
    induction N with
    | zero =>
      intro a ha
      rw [pow_zero, Finset.mem_one] at ha
      rw [ha]
      exact R₁.one_mem
    | succ N ih =>
      intro a ha
      rw [pow_succ] at ha
      obtain ⟨b, hb, b', hb', rfl⟩ := Finset.mem_mul.1 ha
      have h1 := R₁.mul_mem (ih b hb) (hA b' hb')
      rwa [Algebra.TensorProduct.tmul_mul_tmul, mul_one] at h1
  have htmul {u : U} {v : V} (hu : u ⊗ₜ[D] (1 : V) ∈ R₁) (hv : (1 : U) ⊗ₜ[D] v ∈ R₁) :
      u ⊗ₜ[D] v ∈ R₁ := by
    have h1 := R₁.mul_mem hu hv
    rwa [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at h1
  have hsum (N : ℕ) {β : Type} [Fintype β] {p : β → U} {q : β → V} {v : β → F}
      (hp : ∀ i, p i ∈ P ^ N) (hq : ∀ i, q i ∈ Q ^ N) (hv : ∀ i, v i ∈ W') :
      ∑ i, (p i ⊗ₜ[D] q i) * ω (v i) ∈ R₁ :=
    R₁.sum_mem fun i _ => R₁.mul_mem (htmul
      (hpow₁ (fun a ha => hG₁ (by simp [ha])) N _ (hp i))
      (hpow₂ (fun a ha => hG₂ (by simp [ha])) N _ (hq i))) (hG₃ (hv i))
  have hπsum {β : Type} [Fintype β] {p : β → U} {q : β → V} {v : β → F} (hv : ∀ i, v i ∈ W') :
      π (∑ i, (p i ⊗ₜ[D] q i) * ω (v i)) = ∑ i, f (p i) * g (q i) * v i := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hfg, hω _ (hv i)]
  have : IsNoetherianRing R₁.toSubring := hR₁
  obtain ⟨y, hy, hyR⟩ := exists_forall_mul_eq_zero hπ R₁.toSubring
  have hy' : π y ≠ 0 := fun h0 => hy (RingHom.mem_ker.2 h0)
  choose m α α' hα using fun w : F => TensorProduct.exists_sum_tmul_eq (y * ω w)
  refine ⟨W'.biUnion fun w => Finset.univ.image (α w), W'.biUnion fun w => Finset.univ.image (α' w),
    W'.sup m, fun N => ?_⟩
  -- the element `Θ`
  obtain ⟨β, _, p, q, v, -, hp, hq, hv, hpq⟩ :=
    hexp N (Finset.pow_mem_pow hs₀) (Finset.pow_mem_pow ht₀) hw₀
  let Θ₀ : U ⊗[D] V := ((s₀⁻¹ ^ N) ⊗ₜ[D] (t₀⁻¹ ^ N)) * ∑ i, (p i ⊗ₜ[D] q i) * ω (v i)
  have hΘ₀ : Θ₀ ∈ R₁ := by
    refine R₁.mul_mem (htmul ?_ ?_) (hsum N hp hq hv)
    · exact hpow₁ (A := {s₀⁻¹}) (fun a ha => hG₁ (by simp [Finset.mem_singleton.1 ha])) N _
        (Finset.pow_mem_pow (Finset.mem_singleton_self _))
    · exact hpow₂ (A := {t₀⁻¹}) (fun a ha => hG₂ (by simp [Finset.mem_singleton.1 ha])) N _
        (Finset.pow_mem_pow (Finset.mem_singleton_self _))
  have hπΘ : c ^ N * π Θ₀ = w₀ := by
    have h1 : f s₀ ^ N * (f s₀)⁻¹ ^ N = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ ((map_ne_zero f).2 hs₀'), one_pow]
    have h2 : g t₀ ^ N * (g t₀)⁻¹ ^ N = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ ((map_ne_zero g).2 ht₀'), one_pow]
    rw [map_mul, hπsum hv, hfg, map_pow, map_pow, map_inv₀, map_inv₀]
    rw [map_pow, map_pow] at hpq
    linear_combination (-(f s₀)⁻¹ ^ N * (g t₀)⁻¹ ^ N) * hpq + w₀ * (g t₀ ^ N * (g t₀)⁻¹ ^ N) * h1 +
      w₀ * h2
  refine ⟨y * Θ₀, fun h0 => ?_, fun s hs t ht => ?_⟩
  · have h1 := congrArg π h0
    rw [map_mul, map_zero] at h1
    rw [(mul_eq_zero.1 h1).resolve_left hy', mul_zero] at hπΘ
    exact hw₀' hπΘ.symm
  · obtain ⟨β₂, _, p₂, q₂, v₂, hβ₂, hp₂, hq₂, hv₂, h₂⟩ := hexp N hs ht hw₀
    have hzero : y * ((s ⊗ₜ[D] t) * Θ₀ - ∑ i, (p₂ i ⊗ₜ[D] q₂ i) * ω (v₂ i)) = 0 := by
      refine hyR _ ?_ (RingHom.mem_ker.2 ?_)
      · exact R₁.sub_mem (R₁.mul_mem (htmul
          (hpow₁ (fun a ha => hG₁ (by simp [ha])) N _ hs)
          (hpow₂ (fun a ha => hG₂ (by simp [ha])) N _ ht)) hΘ₀) (hsum N hp₂ hq₂ hv₂)
      · rw [map_sub, map_mul, hπsum hv₂, hfg]
        refine mul_left_cancel₀ (pow_ne_zero N hc) ?_
        rw [mul_zero]
        linear_combination (f s * g t) * hπΘ + h₂
    refine ⟨(i : β₂) × Fin (m (v₂ i)), inferInstance, fun j => p₂ j.1 * α (v₂ j.1) j.2,
      fun j => q₂ j.1 * α' (v₂ j.1) j.2, ?_, fun j => ?_, fun j => ?_, ?_⟩
    · rw [Fintype.card_sigma, ← hβ₂]
      refine (Finset.sum_le_card_nsmul _ _ (W'.sup m) fun i _ => ?_).trans_eq ?_
      · rw [Fintype.card_fin]
        exact Finset.le_sup (hv₂ i)
      · rw [Finset.card_univ, smul_eq_mul]
    · exact Finset.mul_mem_mul (hp₂ _) (Finset.mem_biUnion.2
        ⟨_, hv₂ j.1, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    · exact Finset.mul_mem_mul (hq₂ _) (Finset.mem_biUnion.2
        ⟨_, hv₂ j.1, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    · rw [mul_sub, sub_eq_zero] at hzero
      rw [mul_left_comm, hzero, Finset.mul_sum, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, hα, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Algebra.TensorProduct.tmul_mul_tmul _ _ _ _

end P0160
