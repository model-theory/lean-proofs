module

public import Formalized.P0045.Defs
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Logic.Equiv.List
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Order.CountableDenseLinearOrder

/-!
# P0045: an explicit generic coloured ultrametric space

The paper obtains the generic coloured ultrametric space as a Fraïssé limit. Here it is written down
explicitly. The points are the finitely supported functions `ℚ → ℕ`, and the heights are the
rational numbers. Two points lie in the same ball of height `t` if they agree on all numbers up to
`t`. So two different points separate at the least number at which they differ.

The colour of the ball of height `t` around the point `u` is given by the parity of `u t` if this
number is not zero: the ball is red if `u t` is odd. This makes it easy to find a point with
prescribed colours near a given point. If `u t = 0`, then the ball is red if and only if it contains
one of the finitely many points in `ℓ t`. Here `ℓ` is a labelling of the rational numbers by the
finite sets of points such that every label occurs in every interval (`P0045.exists_labelling`).
This makes it easy to find a height at which given balls have prescribed colours.

* `P0045.model`: the space.
* `P0045.isSpace_model`, `P0045.isGeneric_model`: it is a coloured ultrametric space, and it is
  generic.
-/

@[expose] public section

namespace P0045

/-- The elements of the explicit space: the points are the finitely supported functions `ℚ → ℕ`,
and the heights are the rational numbers. -/
abbrev Carrier : Type := (ℚ →₀ ℕ) ⊕ ℚ

/-- The explicit space. Two points lie in the same ball of height `t` if they agree up to `t`. The
ball of height `t` around `u` is red if `u t` is odd, or if `u t = 0` and the ball contains an
element of the finite set `ℓ t`. -/
def model (ℓ : ℚ → Finset (ℚ →₀ ℕ)) : Space Carrier where
  le
    | .inr s, .inr t => s ≤ t
    | _, _ => False
  E
    | .inr t, .inl u, .inl v => ∀ r ≤ t, u r = v r
    | _, _, _ => False
  R
    | .inl u, .inr t => if u t = 0 then ∃ p ∈ ℓ t, ∀ r ≤ t, u r = p r else Odd (u t)
    | _, _ => False

/-- There is a labelling of the rational numbers by the finite sets of points such that every finite
set of points is the label of some number in every interval. The label of `t` is determined by the
exponent of `2` in `t`. -/
theorem exists_labelling :
    ∃ ℓ : ℚ → Finset (ℚ →₀ ℕ), ∀ P a b, a < b → ∃ t, a < t ∧ t < b ∧ ℓ t = P := by
  obtain ⟨f, hf⟩ := exists_surjective_nat (Finset (ℚ →₀ ℕ))
  refine ⟨fun t => f (padicValRat 2 t).toNat, fun P a b hab => ?_⟩
  obtain ⟨n, rfl⟩ := hf P
  have h2 : (0 : ℚ) < 2 ^ n := by positivity
  have hba : 0 < b - a := sub_pos.2 hab
  -- a number `t = 2 ^ n * k / N` between `a` and `b` with odd numbers `k` and `N`
  obtain ⟨N, hNodd, hN, hN'⟩ : ∃ N : ℤ, Odd N ∧ (0 : ℚ) < N ∧ 2 * 2 ^ n < (b - a) * N := by
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * 2 ^ n / (b - a))
    rw [div_lt_iff₀ hba] at hm
    refine ⟨2 * m + 1, ⟨m, rfl⟩, by positivity, ?_⟩
    push_cast
    nlinarith [(Nat.cast_nonneg m : (0 : ℚ) ≤ m)]
  obtain ⟨k, hk, hk₁, hk₂⟩ : ∃ k : ℤ, Odd k ∧ a * N / 2 ^ n < k ∧ k < b * N / 2 ^ n := by
    have hd : a * N / 2 ^ n + 2 < b * N / 2 ^ n := by
      rw [lt_div_iff₀ h2, add_mul, div_mul_cancel₀ _ h2.ne']
      linarith
    generalize a * N / 2 ^ n = c at hd
    have h₁ := Int.floor_le c
    have h₂ := Int.lt_floor_add_one c
    rcases Int.even_or_odd ⌊c⌋ with h | h
    · exact ⟨⌊c⌋ + 1, h.add_one, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨⌊c⌋ + 2, h.add_even even_two, by push_cast; linarith, by push_cast; linarith⟩
  have hval : ∀ z : ℤ, Odd z → padicValRat 2 (z : ℚ) = 0 := fun z hz => by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd fun h => Int.not_even_iff_odd.2 hz
      (even_iff_two_dvd.2 (by exact_mod_cast h)), Nat.cast_zero]
  have hk0 : (k : ℚ) ≠ 0 := fun h => by
    rw [Int.cast_eq_zero.1 h] at hk
    exact absurd hk (by decide)
  refine ⟨2 ^ n * k / N, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hN, mul_comm _ (k : ℚ)]
    exact (div_lt_iff₀ h2).1 hk₁
  · rw [div_lt_iff₀ hN, mul_comm _ (k : ℚ)]
    exact (lt_div_iff₀ h2).1 hk₂
  · have h : padicValRat 2 (2 ^ n * k / N : ℚ) = n := by
      have h₂ := padicValRat.self (p := 2) one_lt_two
      rw [Nat.cast_ofNat] at h₂
      rw [padicValRat.div (mul_ne_zero h2.ne' hk0) hN.ne', padicValRat.mul h2.ne' hk0,
        hval _ hk, hval _ hNodd, padicValRat.pow, h₂]
      ring
    simp only [h, Int.toNat_natCast]

variable {ℓ : ℚ → Finset (ℚ →₀ ℕ)}

/-- The explicit space satisfies the axioms of coloured ultrametric spaces. -/
theorem isSpace_model (ℓ : ℚ → Finset (ℚ →₀ ℕ)) : (model ℓ).IsSpace where
  left {s t} h := by
    rcases s with s | s <;> rcases t with t | t <;> first | exact h.elim | exact le_refl s
  right {s t} h := by
    rcases s with s | s <;> rcases t with t | t <;> first | exact h.elim | exact le_refl t
  antisymm {s t} h h' := by
    rcases s with s | s <;> rcases t with t | t <;>
      first | exact h.elim | exact congrArg Sum.inr (le_antisymm h h')
  trans {r s t} h h' := by
    rcases r with r | r <;> rcases s with s | s <;> rcases t with t | t <;>
      first | exact h.elim | exact h'.elim | exact le_trans (α := ℚ) h h'
  total {s t} h h' := by
    rcases s with s | s <;> rcases t with t | t <;>
      first | exact h.elim | exact h'.elim | exact le_total (α := ℚ) s t
  E_height {t u v} h := by
    rcases t with t | t <;> rcases u with u | u <;> rcases v with v | v <;>
      first | exact h.elim | exact le_refl t
  E_point {t u v} h := by
    rcases t with t | t <;> rcases u with u | u <;> rcases v with v | v <;>
      first | exact h.elim | exact id
  E_refl {t u} h h' := by
    rcases t with t | t <;> rcases u with u | u <;>
      first | exact h.elim | exact (h' (le_refl u)).elim | exact fun _ _ => rfl
  E_symm {t u v} h := by
    rcases t with t | t <;> rcases u with u | u <;> rcases v with v | v <;>
      first | exact h.elim | exact fun r hr => (h r hr).symm
  E_trans {t u v w} h h' := by
    rcases t with t | t <;> rcases u with u | u <;> rcases v with v | v <;> rcases w with w | w <;>
      first | exact h.elim | exact h'.elim | exact fun r hr => (h r hr).trans (h' r hr)
  sep {u v} hu hv huv := by
    rcases u with u | u
    swap
    · exact (hu (le_refl u)).elim
    rcases v with v | v
    swap
    · exact (hv (le_refl v)).elim
    -- the least element of the finite set on which `u` and `v` differ
    have hfin : {r | u r ≠ v r}.Finite := by
      refine (u.support ∪ v.support).finite_toSet.subset fun r hr => ?_
      by_contra hn
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff,
        not_or, not_not] at hn
      exact hr (hn.1.trans hn.2.symm)
    have hne : {r | u r ≠ v r}.Nonempty := by
      by_contra hn
      exact huv (congrArg Sum.inl (Finsupp.ext fun r => by_contra fun hr => hn ⟨r, hr⟩))
    obtain ⟨d, hd, hmin⟩ := Set.exists_min_image _ id hfin hne
    refine ⟨.inr d, le_refl d, ?_⟩
    rintro (t | t) ht
    · exact ht.elim
    · refine ⟨fun h hdt => hd (h d hdt), fun hdt r hr => by_contra fun hn => hdt ?_⟩
      exact le_trans (α := ℚ) (hmin r hn) hr
  R_point {u t} h := by
    rcases u with u | u <;> rcases t with t | t <;> first | exact h.elim | exact id
  R_height {u t} h := by
    rcases u with u | u <;> rcases t with t | t <;> first | exact h.elim | exact le_refl t
  R_congr {t u v} h h' := by
    rcases t with t | t <;> rcases u with u | u <;> rcases v with v | v <;> try exact h.elim
    have huv : u t = v t := h t le_rfl
    simp only [model] at h h' ⊢
    rw [← huv]
    by_cases hut : u t = 0
    · rw [ite_eq_left hut] at h' ⊢
      obtain ⟨p, hp, hp'⟩ := h'
      exact ⟨p, hp, fun r hr => (h r hr).symm.trans (hp' r hr)⟩
    · rw [ite_eq_right hut] at h' ⊢
      exact h'

/-- If every finite set of points is the label of some height in every interval, then the explicit
space is generic. -/
theorem isGeneric_model (hℓ : ∀ P a b, a < b → ∃ t, a < t ∧ t < b ∧ ℓ t = P) :
    (model ℓ).IsGeneric where
  exists_point := ⟨.inl 0, id⟩
  exists_height Λ₁ Λ₂ P Q hΛ₁ hΛ₂ hP hQ h₁ h₂ h₁₂ hP' hPQ := by
    classical
    -- the finite sets of rational numbers and of functions that are given by `Λ₁`, `Λ₂`, `P`, `Q`
    have hr := Sum.inr_injective (α := ℚ →₀ ℕ) (β := ℚ)
    have hl := Sum.inl_injective (α := ℚ →₀ ℕ) (β := ℚ)
    set S₁ := (hΛ₁.preimage hr.injOn).toFinset with hS₁
    set S₂ := (hΛ₂.preimage hr.injOn).toFinset with hS₂
    set P₀ := (hP.preimage hl.injOn).toFinset with hP₀
    set Q₀ := (hQ.preimage hl.injOn).toFinset with hQ₀
    -- `m` lies between `S₁` and `S₂`, and no function in `P₀` or `Q₀` has an element of its
    -- support between `m` and `m'`
    set U := (P₀ ∪ Q₀).biUnion Finsupp.support with hU
    obtain ⟨m, hm₁, hm₂⟩ := Order.exists_between_finsets S₁ S₂ fun s hs t ht =>
      not_le.1 (h₁₂ (.inr s) (by simpa [hS₁] using hs) (.inr t) (by simpa [hS₂] using ht))
    obtain ⟨m', hm', hm''⟩ := Order.exists_between_finsets {m} (S₂ ∪ U.filter (m < ·)) (by
      intro x hx y hy
      rw [Finset.mem_singleton.1 hx]
      rcases Finset.mem_union.1 hy with hy | hy
      · exact hm₂ y hy
      · exact (Finset.mem_filter.1 hy).2)
    obtain ⟨t, hmt, htm, ht⟩ := hℓ P₀ m m' (hm' m (Finset.mem_singleton_self m))
    have h0 : ∀ u ∈ P₀ ∪ Q₀, u t = 0 := fun u hu => by
      by_contra hn
      have : t ∈ U := Finset.mem_biUnion.2 ⟨u, hu, Finsupp.mem_support_iff.2 hn⟩
      exact absurd (hm'' t (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨this, hmt⟩)))
        (not_lt.2 htm.le)
    refine ⟨.inr t, le_refl t, ?_, ?_, ?_, ?_⟩
    · rintro (s | s) hs
      · exact id
      · exact not_le.2 ((hm₁ s (by simpa [hS₁] using hs)).trans hmt)
    · rintro (s | s) hs
      · exact id
      · exact not_le.2 (htm.trans (hm'' s (Finset.mem_union_left _ (by simpa [hS₂] using hs))))
    · rintro (p | p) hp
      · have hp₀ : p ∈ P₀ := by simpa [hP₀] using hp
        change if p t = 0 then _ else _
        rw [ite_eq_left (h0 p (Finset.mem_union_left _ hp₀)), ht]
        exact ⟨p, hp₀, fun _ _ => rfl⟩
      · exact (hP' _ hp (le_refl p)).elim
    · rintro (q | q) hq
      · have hq₀ : q ∈ Q₀ := by simpa [hQ₀] using hq
        change ¬ if q t = 0 then _ else _
        rw [ite_eq_left (h0 q (Finset.mem_union_right _ hq₀)), ht]
        rintro ⟨p, hp, hpq⟩
        obtain ⟨s | s, hs, hs'⟩ := hPQ (.inl p) (by simpa [hP₀] using hp) (.inl q) hq
        · exact h₁ _ hs
        · refine hs' fun r hr => (hpq r (hr.trans ?_)).symm
          exact ((hm₁ s (by simpa [hS₁] using hs)).trans hmt).le
      · exact id
  exists_near a s ha hs F H₁ H₂ hF hH₁ hH₂ h₁ h₂ h₁₂ := by
    classical
    rcases a with a | a
    swap
    · exact (ha (le_refl a)).elim
    rcases s with s | s
    · exact hs.elim
    -- the value of the new point at `s`
    obtain ⟨N, hN⟩ : ∃ N, ∀ v, .inl v ∈ F → v s ≤ N := by
      obtain ⟨N, hN⟩ := ((hF.preimage Sum.inl_injective.injOn).image fun v : ℚ →₀ ℕ => v s).bddAbove
      exact ⟨N, fun v hv => hN ⟨v, hv, rfl⟩⟩
    set c : ℕ := 2 * N + if (.inr s : Carrier) ∈ H₁ then 1 else 2 with hc
    set f : ℚ → ℕ := fun r => if r < s then a r else if r = s then c else
      if (.inr r : Carrier) ∈ H₁ then 1 else if (.inr r : Carrier) ∈ H₂ then 2 else 0 with hf
    have hfin : (Function.support f).Finite := by
      refine ((a.support.finite_toSet.insert s).union ((hH₁.preimage Sum.inr_injective.injOn).union
        (hH₂.preimage Sum.inr_injective.injOn))).subset fun r hr => ?_
      by_contra hn
      simp only [Set.mem_union, Set.mem_insert_iff, Finset.mem_coe, Finsupp.mem_support_iff,
        Set.mem_preimage, not_or, not_not] at hn
      obtain ⟨⟨hrs, har⟩, hr₁, hr₂⟩ := hn
      refine hr ?_
      simp only [hf, hrs, har, hr₁, hr₂]
      simp
    have hs' : f s = c := by simp [hf]
    have hlt : ∀ r, r < s → f r = a r := fun r hr => by simp [hf, hr]
    have hgt : ∀ r, s < r → f r =
        if (.inr r : Carrier) ∈ H₁ then 1 else if (.inr r : Carrier) ∈ H₂ then 2 else 0 :=
      fun r hr => by simp [hf, hr.not_gt, hr.ne']
    clear_value f
    refine ⟨.inl (Finsupp.ofSupportFinite f hfin), id, ?_, ?_, ?_, ?_⟩
    · rintro (t | t) ht hst
      · exact ht.elim
      · exact fun r hr => hlt r (hr.trans_lt (not_le.1 hst))
    · rintro (v | v) hv
      · intro h
        have h₃ : f s = v s := h s le_rfl
        have h₄ := hN v hv
        rw [← h₃, hs', hc] at h₄
        split_ifs at h₄ <;> omega
      · exact id
    · rintro (t | t) ht
      · exact (h₁ _ ht).elim
      · change if f t = 0 then _ else Odd (f t)
        rcases (h₁ _ ht : s ≤ t).eq_or_lt with rfl | hst
        · rw [hs', hc, ite_eq_left ht, ite_eq_right (by omega)]
          exact ⟨N, rfl⟩
        · rw [hgt t hst, ite_eq_left ht, ite_eq_right one_ne_zero]
          exact odd_one
    · rintro (t | t) ht
      · exact (h₂ _ ht).elim
      · have ht' : (.inr t : Carrier) ∉ H₁ := fun h => Set.disjoint_left.1 h₁₂ h ht
        change ¬ if f t = 0 then _ else Odd (f t)
        rcases (h₂ _ ht : s ≤ t).eq_or_lt with rfl | hst
        · rw [hs', hc, ite_eq_right ht', ite_eq_right (by omega), Nat.not_odd_iff_even]
          exact (even_two_mul N).add even_two
        · rw [hgt t hst, ite_eq_right ht', ite_eq_left ht, ite_eq_right two_ne_zero]
          exact Nat.not_odd_iff_even.2 even_two

end P0045
