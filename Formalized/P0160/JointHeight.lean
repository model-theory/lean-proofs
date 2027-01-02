module

public import Formalized.P0102.AlgebraicClosure

/-!
# A common extension of the heights of two subfields

Let `f : U → F` and `g : V → F` be two subfields of a field `F` that generate `F`, each with a
global height with Archimedean error `e`. We show that there is a global height on `F` that extends
both of them if there is no obstruction of the following form (`P0160.NoCertificate`): finite sets
`S, P ⊆ U` and `T, Q ⊆ V`, a finite set `W ⊆ F` and an element `c ≠ 0` of `F` such that all products
`s * t * w` are sums of `2 ^ r` elements of `c * P * Q * W`, but
`H(S) + H(T) > H(P) + H(Q) + r * e`. This is `P0160.exists_jointHeight`. It replaces Lemma 8.2 of
the paper on P0160, which uses the theorem of Hahn and Banach.

The proof is that of `P0102.GVFHeight.exists_extension`: among the subadditive heights with the
given values on the products `S * T` there is a minimal one, and it is additive
(`P0160.exists_height_of_additive`).
-/

@[expose] public section

open P0102 P0102.GVFHeight
open scoped Pointwise

universe w w' w''

namespace P0160

section Additive

variable {e : ℝ} {F : Type w} [Field F] [DecidableEq F] {p₀ p : Finset F → ℝ}
  {𝓜 : Set (Finset F)}

/-- The subadditive heights with the same values as `p₀` on the sets in `𝓜`. -/
def extensionsOn (e : ℝ) (𝓜 : Set (Finset F)) (p₀ : Finset F → ℝ) : Set (Finset F → ℝ) :=
  {p | IsSubadditiveHeight e p ∧ ∀ S ∈ 𝓜, p S = p₀ S}

theorem exists_minimal_extensionsOn (hp : p ∈ extensionsOn e 𝓜 p₀) :
    ∃ q, Minimal (· ∈ extensionsOn e 𝓜 p₀) q := by
  refine (zorn_ge_nonempty₀ (extensionsOn e 𝓜 p₀) (fun c hc hchain y hy => ?_) p hp).imp
    fun _ => And.right
  let Q (S : Finset F) (t : ℝ) : Prop := ∃ q ∈ c, q S ≤ t
  have nonneg {S : Finset F} {t : ℝ} (h : Q S t) : 0 ≤ t :=
    let ⟨_, hq, h⟩ := h
    ((hc hq).1.nonneg S).trans h
  refine ⟨fun S => sInf {t | Q S t},
    ⟨.of_sInf (fun S => ⟨y S, y, hy, le_rfl⟩) nonneg ?_ ?_ ?_ ?_, fun S hS => ?_⟩,
    fun q hq S => csInf_le ⟨0, fun t ht => nonneg ht⟩ ⟨q, hq, le_rfl⟩⟩
  · rintro S T t h ⟨q, hq, ht⟩
    exact ⟨q, hq, ((hc hq).1.mono h).trans ht⟩
  · rintro S T s t ⟨q, hq, hs⟩ ⟨q', hq', ht⟩
    rcases hchain.total hq' hq with h | h
    · exact ⟨q, hq, ((hc hq).1.mul_le S T).trans (add_le_add hs ((h T).trans ht))⟩
    · exact ⟨q', hq', ((hc hq').1.mul_le S T).trans (add_le_add ((h S).trans hs) ht)⟩
  · rintro S t ⟨q, hq, ht⟩
    exact ⟨q, hq, ((hc hq).1.add_self_le S).trans (add_le_add_left ht e)⟩
  · exact fun a => ⟨y, hy, ((hc hy).1.singleton a).le⟩
  · have h : {t | Q S t} = Set.Ici (p₀ S) := by
      ext t
      exact ⟨fun ⟨q, hq, h⟩ => ((hc hq).2 S hS).symm.le.trans h,
        fun h => ⟨y, hy, ((hc hy).2 S hS).le.trans h⟩⟩
    exact (congrArg sInf h).trans csInf_Ici

/-- A family of finite sets that is closed under products, and a function that is additive on it. -/
structure IsAdditiveOn (𝓜 : Set (Finset F)) (p₀ : Finset F → ℝ) : Prop where
  one_mem : 1 ∈ 𝓜
  mul_mem : ∀ {S T}, S ∈ 𝓜 → T ∈ 𝓜 → S * T ∈ 𝓜
  exists_ne_zero : ∀ {S}, S ∈ 𝓜 → ∃ a ∈ S, a ≠ 0
  one : p₀ 1 = 0
  mul : ∀ {S T}, S ∈ 𝓜 → T ∈ 𝓜 → p₀ (S * T) = p₀ S + p₀ T

namespace IsAdditiveOn

variable (h𝓜 : IsAdditiveOn 𝓜 p₀)

include h𝓜

theorem pow_mem {S : Finset F} (hS : S ∈ 𝓜) (k : ℕ) : S ^ k ∈ 𝓜 := by
  induction k with
  | zero => simpa using h𝓜.one_mem
  | succ k ih => exact pow_succ S k ▸ h𝓜.mul_mem ih hS

theorem pow {S : Finset F} (hS : S ∈ 𝓜) (k : ℕ) : p₀ (S ^ k) = k * p₀ S := by
  induction k with
  | zero => simpa using h𝓜.one
  | succ k ih =>
    rw [pow_succ, h𝓜.mul (h𝓜.pow_mem hS k) hS, ih]
    push_cast
    ring

/-- A minimal extension satisfies `p (S ^ k) = k * p S`. -/
theorem pow_eq_of_minimal (hp : Minimal (· ∈ extensionsOn e 𝓜 p₀) p) (S : Finset F) (k : ℕ) :
    p (S ^ k) = k * p S := by
  obtain ⟨hp1, hp2⟩ := hp.prop
  let Q (S : Finset F) (t : ℝ) : Prop := ∃ k : ℕ, 0 < k ∧ p (S ^ k) ≤ k * t
  have hQ (S : Finset F) : Q S (p S) := ⟨1, one_pos, by simp⟩
  have nonneg {S : Finset F} {t : ℝ} (h : Q S t) : 0 ≤ t := by
    obtain ⟨k, hk, h⟩ := h
    exact nonneg_of_mul_nonneg_right ((hp1.nonneg _).trans h) (Nat.cast_pos.2 hk)
  have h1 : IsSubadditiveHeight e fun S => sInf {t | Q S t} := by
    refine .of_sInf (fun S => ⟨_, hQ S⟩) nonneg ?_ ?_ ?_ ?_
    · rintro S T t h ⟨k, hk, ht⟩
      exact ⟨k, hk, (hp1.mono (Finset.pow_subset_pow_left h)).trans ht⟩
    · rintro S T s t ⟨k, hk, hs⟩ ⟨l, hl, ht⟩
      refine ⟨k * l, Nat.mul_pos hk hl, ?_⟩
      have h1 := hp1.pow_le (S ^ k) l
      have h2 := hp1.pow_le (T ^ l) k
      have h3 := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) l)
      have h4 := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) k)
      rw [← pow_mul] at h1
      rw [← pow_mul, mul_comm l k] at h2
      rw [mul_pow]
      push_cast
      linarith [hp1.mul_le (S ^ (k * l)) (T ^ (k * l))]
    · rintro S t ⟨k, hk, ht⟩
      refine ⟨k, hk, ?_⟩
      linarith [hp1.mono (add_self_pow_subset S k), hp1.sums_le (S ^ k) k]
    · exact fun c => ⟨1, one_pos, by simp [hp1.singleton]⟩
  have h2 : (fun S => sInf {t | Q S t}) ∈ extensionsOn e 𝓜 p₀ := by
    refine ⟨h1, fun A hA => ?_⟩
    have h : {t | Q A t} = Set.Ici (p₀ A) := by
      ext t
      refine ⟨fun ⟨k, hk, h⟩ => ?_, fun h => ⟨1, one_pos, by simpa [hp2 A hA] using h⟩⟩
      rw [hp2 _ (h𝓜.pow_mem hA k), h𝓜.pow hA] at h
      exact le_of_mul_le_mul_left h (Nat.cast_pos.2 hk)
    exact (congrArg sInf h).trans csInf_Ici
  have h3 : p S ≤ sInf {t | Q S t} :=
    hp.le_of_le h2 (fun S => csInf_le ⟨0, fun t ht => nonneg ht⟩ (hQ S)) S
  obtain rfl | hk := k.eq_zero_or_pos
  · rw [pow_zero, ← Finset.singleton_one, hp1.singleton, Nat.cast_zero, zero_mul]
  · have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
    refine le_antisymm (hp1.pow_le S k) ?_
    rw [← le_div_iff₀' hk']
    exact h3.trans (csInf_le ⟨0, fun t ht => nonneg ht⟩ ⟨k, hk, by field_simp; rfl⟩)

/-- A minimal extension is additive for the products of sets with elements different from `0`. -/
theorem mul_eq_of_minimal (hp : Minimal (· ∈ extensionsOn e 𝓜 p₀) p) (S T : Finset F)
    (hS : ∃ a ∈ S, a ≠ 0) (hT : ∃ a ∈ T, a ≠ 0) : p (S * T) = p S + p T := by
  obtain ⟨hp1, hp2⟩ := hp.prop
  -- This is true for `T` if `p (A * T ^ k)` has the expected value for all sets `A` in `𝓜`.
  have key {T : Finset F} (h : ∀ A ∈ 𝓜, ∀ k : ℕ, p (A * T ^ k) = p₀ A + k * p T) {S : Finset F}
      (hS : ∃ a ∈ S, a ≠ 0) : p (S * T) = p S + p T := by
    let Q (S : Finset F) (t : ℝ) : Prop := 0 ≤ t ∧ ∃ k : ℕ, p (S * T ^ k) ≤ t + k * p T
    have hb (S : Finset F) : BddBelow {t | Q S t} := ⟨0, fun t ht => ht.1⟩
    have hQ (S : Finset F) : Q S (p S) := ⟨hp1.nonneg S, 0, by simp⟩
    have h1 : IsSubadditiveHeight e fun S => sInf {t | Q S t} := by
      refine .of_sInf (fun S => ⟨_, hQ S⟩) (fun h => h.1) ?_ ?_ ?_ ?_
      · rintro S S' t h ⟨ht, k, hk⟩
        exact ⟨ht, k, (hp1.mono (Finset.mul_subset_mul_right h)).trans hk⟩
      · rintro S S' s t ⟨hs, k, hk⟩ ⟨ht, l, hl⟩
        refine ⟨add_nonneg hs ht, k + l, ?_⟩
        rw [pow_add, mul_mul_mul_comm]
        push_cast
        linarith [hp1.mul_le (S * T ^ k) (S' * T ^ l)]
      · rintro S t ⟨ht, k, hk⟩
        refine ⟨add_nonneg ht hp1.error_nonneg, k, ?_⟩
        linarith [hp1.mono (Finset.add_mul_subset S S (T ^ k)), hp1.add_self_le (S * T ^ k)]
      · exact fun c => ⟨le_rfl, 0, by simp [hp1.singleton]⟩
    have h2 : (fun S => sInf {t | Q S t}) ∈ extensionsOn e 𝓜 p₀ := by
      refine ⟨h1, fun A hA => le_antisymm (csInf_le (hb _) (hp2 A hA ▸ hQ _))
        (le_csInf ⟨_, hQ _⟩ ?_)⟩
      rintro t ⟨ht, k, hk⟩
      rw [h A hA] at hk
      linarith
    have h3 : p S ≤ sInf {t | Q S t} := hp.le_of_le h2 (fun S => csInf_le (hb S) (hQ S)) S
    refine le_antisymm (hp1.mul_le S T) ?_
    rw [← le_sub_iff_add_le]
    exact h3.trans (csInf_le (hb S) ⟨sub_nonneg.2 (hp1.le_mul hS T), 1, by simp⟩)
  -- So it is true if `T` belongs to `𝓜`, and with this result it is true for all `T`.
  have h1 {A : Finset F} (hA : A ∈ 𝓜) {S : Finset F} (hS : ∃ a ∈ S, a ≠ 0) :
      p (S * A) = p S + p A := by
    refine key (fun B hB k => ?_) hS
    rw [hp2 _ (h𝓜.mul_mem hB (h𝓜.pow_mem hA k)), h𝓜.mul hB (h𝓜.pow_mem hA k), h𝓜.pow hA, hp2 A hA]
  refine key (fun A hA k => ?_) hS
  rw [mul_comm, h1 hA (exists_mem_pow_ne_zero hT k), hp2 A hA, h𝓜.pow_eq_of_minimal hp, add_comm]

/-- Let `p₀` be a subadditive height that is additive on a family of finite sets. Then there is a
global height with the same values on this family. -/
theorem exists_height (hp₀ : IsSubadditiveHeight e p₀) :
    ∃ H : GVFHeight e F, ∀ {n : ℕ} (x : Fin n → F), Finset.univ.image x ∈ 𝓜 →
      H.toFun x = p₀ (Finset.univ.image x) := by
  obtain ⟨p, hp⟩ := exists_minimal_extensionsOn (e := e) (𝓜 := 𝓜) ⟨hp₀, fun _ _ => rfl⟩
  refine ⟨hp.prop.1.toGVFHeight (h𝓜.mul_eq_of_minimal hp), fun {n} x hx => ?_⟩
  have hx' : x ≠ 0 := by
    obtain ⟨a, ha, ha'⟩ := h𝓜.exists_ne_zero hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact fun h => ha' (congrFun h i)
  rw [IsSubadditiveHeight.toGVFHeight_toFun _ _ hx', hp.prop.2 _ hx]

end IsAdditiveOn

end Additive

/-! ### Two subfields -/

section Two

theorem exists_mem_mul_ne_zero {K : Type*} [Field K] [DecidableEq K] {S S' : Finset K}
    (hS : ∃ a ∈ S, a ≠ 0) (hS' : ∃ a ∈ S', a ≠ 0) : ∃ a ∈ S * S', a ≠ 0 := by
  obtain ⟨a, ha, ha'⟩ := hS
  obtain ⟨b, hb, hb'⟩ := hS'
  exact ⟨a * b, Finset.mul_mem_mul ha hb, mul_ne_zero ha' hb'⟩

variable {e : ℝ} {U : Type w} {V : Type w'} {F : Type w''} [Field U] [Field V] [Field F]
  [DecidableEq U] [DecidableEq V] [DecidableEq F]

/-- There is no obstruction to a common extension of the heights `H` and `H'` to the field `F`: if
all products of elements of `S`, `T` and `W` are sums of `2 ^ r` elements of `c * P * Q * W`, then
`H(S) + H'(T) ≤ H(P) + H'(Q) + r * e`. -/
def NoCertificate (f : U →+* F) (g : V →+* F) (H : GVFHeight e U) (H' : GVFHeight e V) : Prop :=
  ∀ (S P : Finset U) (T Q : Finset V) (c : F) (W : Finset F) (r : ℕ), (∃ a ∈ S, a ≠ 0) →
    (∃ a ∈ T, a ≠ 0) → c ≠ 0 → (∃ a ∈ W, a ≠ 0) →
      S.image f * T.image g * W ⊆ sums r ({c} * (P.image f * Q.image g) * W) →
        H.setHeight S + H'.setHeight T ≤ H.setHeight P + H'.setHeight Q + r * e

variable {f : U →+* F} {g : V →+* F} {H : GVFHeight e U} {H' : GVFHeight e V}

/-- The numbers whose infimum is the first subadditive height. -/
def JointBound (f : U →+* F) (g : V →+* F) (H : GVFHeight e U) (H' : GVFHeight e V)
    (A : Finset F) (t : ℝ) : Prop :=
  ∃ (P : Finset U) (Q : Finset V) (c : F) (W : Finset F) (r : ℕ), c ≠ 0 ∧ (∃ a ∈ W, a ≠ 0) ∧
    A * W ⊆ sums r ({c} * (P.image f * Q.image g) * W) ∧
      H.setHeight P + H'.setHeight Q + r * e ≤ t

theorem JointBound.nonneg (he : 0 ≤ e) {A : Finset F} {t : ℝ} (h : JointBound f g H H' A t) :
    0 ≤ t := by
  obtain ⟨P, Q, c, W, r, -, -, -, h⟩ := h
  have h1 := H.isSubadditiveHeight.nonneg P
  have h2 := H'.isSubadditiveHeight.nonneg Q
  have h3 : 0 ≤ r * e := by positivity
  linarith

theorem isSubadditiveHeight_sInf (hF : ∀ A : Finset F, ∃ t, JointBound f g H H' A t) :
    IsSubadditiveHeight e fun A => sInf {t | JointBound f g H H' A t} := by
  have he := H.isSubadditiveHeight.error_nonneg
  refine .of_sInf hF (fun h => h.nonneg he) ?_ ?_ ?_ fun c => ?_
  · rintro A B t h ⟨P, Q, c, W, r, hc, hW, h1, h2⟩
    exact ⟨P, Q, c, W, r, hc, hW, (Finset.mul_subset_mul_right h).trans h1, h2⟩
  · rintro A B s t ⟨P, Q, c, W, r, hc, ⟨a, ha, ha'⟩, h1, h2⟩
      ⟨P', Q', c', W', r', hc', ⟨a', hb, hb'⟩, h1', h2'⟩
    refine ⟨P * P', Q * Q', c * c', W * W', r + r', mul_ne_zero hc hc',
      ⟨a * a', Finset.mul_mem_mul ha hb, mul_ne_zero ha' hb'⟩, ?_, ?_⟩
    · rw [mul_mul_mul_comm A B W W']
      refine (Finset.mul_subset_mul h1 h1').trans ((sums_mul_sums_subset r r' _ _).trans
        (subset_of_eq (congrArg _ ?_)))
      rw [Finset.image_mul, Finset.image_mul, ← Finset.singleton_mul_singleton]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    · push_cast
      linarith [H.isSubadditiveHeight.mul_le P P', H'.isSubadditiveHeight.mul_le Q Q']
  · rintro A t ⟨P, Q, c, W, r, hc, hW, h1, h2⟩
    refine ⟨P, Q, c, W, r + 1, hc, hW, ?_, by push_cast; linarith⟩
    rw [sums_succ]
    exact (Finset.add_mul_subset A A W).trans (Finset.add_subset_add h1 h1)
  · have h1 (c : F) : sums 0 ({c} * (({1} : Finset U).image f * ({1} : Finset V).image g) * {1}) =
        {c} := by simp [sums_zero]
    by_cases hc : c = 0
    · refine ⟨{0}, {1}, 1, {1}, 0, one_ne_zero, ⟨1, by simp⟩, by simp [sums_zero, hc], ?_⟩
      simp [H.isSubadditiveHeight.singleton, H'.isSubadditiveHeight.singleton]
    · refine ⟨{1}, {1}, c, {1}, 0, hc, ⟨1, by simp⟩, by rw [h1]; simp, ?_⟩
      simp [H.isSubadditiveHeight.singleton, H'.isSubadditiveHeight.singleton]

/-- **A common extension of two heights.** Let `F` be generated by the subfields `U` and `V`, in the
form that all finite sets have a bound. If there is no certificate, then there is a global height on
`F` that extends the heights of `U` and of `V`. -/
theorem exists_jointHeight (hF : ∀ A : Finset F, ∃ t, JointBound f g H H' A t)
    (hno : NoCertificate f g H H') : ∃ H'' : GVFHeight e F,
      (∀ {n : ℕ} (x : Fin n → U), H''.toFun (f ∘ x) = H.toFun x) ∧
        ∀ {n : ℕ} (x : Fin n → V), H''.toFun (g ∘ x) = H'.toFun x := by
  have he := H.isSubadditiveHeight.error_nonneg
  let p₀ (A : Finset F) : ℝ := sInf {t | JointBound f g H H' A t}
  have hp₀ : IsSubadditiveHeight e p₀ := isSubadditiveHeight_sInf hF
  have hval {S : Finset U} {T : Finset V} (hS : ∃ a ∈ S, a ≠ 0) (hT : ∃ a ∈ T, a ≠ 0) :
      p₀ (S.image f * T.image g) = H.setHeight S + H'.setHeight T := by
    have h : {t | JointBound f g H H' (S.image f * T.image g) t} =
        Set.Ici (H.setHeight S + H'.setHeight T) := by
      ext t
      refine ⟨fun ⟨P, Q, c, W, r, hc, hW, h1, h2⟩ => (hno S P T Q c W r hS hT hc hW h1).trans h2,
        fun h => ⟨S, T, 1, {1}, 0, one_ne_zero, ⟨1, by simp⟩, ?_, by simpa using h⟩⟩
      rw [sums_zero, Finset.singleton_one, one_mul]
    exact (congrArg sInf h).trans csInf_Ici
  let 𝓜 : Set (Finset F) := {A | ∃ (S : Finset U) (T : Finset V), (∃ a ∈ S, a ≠ 0) ∧
    (∃ a ∈ T, a ≠ 0) ∧ A = S.image f * T.image g}
  have hmul {S S' : Finset U} {T T' : Finset V} :
      S.image f * T.image g * (S'.image f * T'.image g) =
        (S * S').image f * (T * T').image g := by
    rw [Finset.image_mul, Finset.image_mul, mul_mul_mul_comm]
  have h𝓜 : IsAdditiveOn 𝓜 p₀ := by
    refine ⟨⟨{1}, {1}, ⟨1, by simp⟩, ⟨1, by simp⟩, ?_⟩, ?_, ?_, hp₀.singleton 1, ?_⟩
    · simp [← Finset.singleton_one]
    · rintro _ _ ⟨S, T, hS, hT, rfl⟩ ⟨S', T', hS', hT', rfl⟩
      exact ⟨S * S', T * T', exists_mem_mul_ne_zero hS hS', exists_mem_mul_ne_zero hT hT', hmul⟩
    · rintro _ ⟨S, T, ⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, rfl⟩
      exact ⟨f a * g b, Finset.mul_mem_mul (Finset.mem_image_of_mem f ha)
        (Finset.mem_image_of_mem g hb), mul_ne_zero ((map_ne_zero f).2 ha') ((map_ne_zero g).2 hb')⟩
    · rintro _ _ ⟨S, T, hS, hT, rfl⟩ ⟨S', T', hS', hT', rfl⟩
      rw [hmul, hval (exists_mem_mul_ne_zero hS hS') (exists_mem_mul_ne_zero hT hT'), hval hS hT,
        hval hS' hT', H.setHeight_mul hS hS', H'.setHeight_mul hT hT']
      ring
  obtain ⟨H'', hH⟩ := h𝓜.exists_height hp₀
  have hone : ∃ a ∈ ({1} : Finset U), a ≠ 0 := ⟨1, by simp⟩
  have hone' : ∃ a ∈ ({1} : Finset V), a ≠ 0 := ⟨1, by simp⟩
  refine ⟨H'', fun {n} x => ?_, fun {n} x => ?_⟩
  · by_cases hx : x = 0
    · have h0 : f ∘ (0 : Fin n → U) = 0 := funext fun _ => map_zero f
      rw [hx, h0, H''.toFun_zero, H.toFun_zero]
    have hS : ∃ a ∈ Finset.univ.image x, a ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      exact ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i), hi⟩
    have h1 : Finset.univ.image (f ∘ x) =
        (Finset.univ.image x).image f * ({1} : Finset V).image g := by
      rw [Finset.image_image, Finset.image_singleton, map_one, Finset.singleton_one, mul_one]
    rw [hH _ ⟨_, _, hS, hone', h1⟩, h1, hval hS hone', H.setHeight_image hx,
      H'.isSubadditiveHeight.singleton, add_zero]
  · by_cases hx : x = 0
    · have h0 : g ∘ (0 : Fin n → V) = 0 := funext fun _ => map_zero g
      rw [hx, h0, H''.toFun_zero, H'.toFun_zero]
    have hT : ∃ a ∈ Finset.univ.image x, a ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      exact ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i), hi⟩
    have h1 : Finset.univ.image (g ∘ x) =
        ({1} : Finset U).image f * (Finset.univ.image x).image g := by
      rw [Finset.image_image, Finset.image_singleton, map_one, Finset.singleton_one, one_mul]
    rw [hH _ ⟨_, _, hone, hT, h1⟩, h1, hval hone hT, H'.setHeight_image hx,
      H.isSubadditiveHeight.singleton, zero_add]

end Two

end P0160
