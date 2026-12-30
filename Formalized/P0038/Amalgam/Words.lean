module

public import Formalized.P0038.Frame.Independence
public import Mathlib.Data.List.Chain

/-!
# Independence of words in a coproduct of division rings

Let `L` be a division ring with division subrings `L₁` and `L₂` and a homomorphism `ι` from a
division ring `E` to `L` with values in `L₁` and in `L₂`, such that every additive left `E`-linear
map `L → L` is the sum of a left `L₁`-linear and a left `L₂`-linear map. Let `B₁ ⊆ L₁` and
`B₂ ⊆ L₂` be such that `1` together with `B₁`, and `1` together with `B₂`, is left independent over
`E`. Then the products of the words with letters alternately from `B₁` and `B₂` are left independent
over `E`.

The proof constructs for every word an additive left `E`-linear map `L → E` with the value `1` at
this word and the value `0` at all other words that are not longer, by induction on the word. In a
relation between words we apply this to a longest word.

* `P0038.wordVal`: the product of the letters of a word.
* `P0038.exists_dual_word`: the functional that belongs to a word.
* `P0038.indep_words`: the independence of the words.
-/

@[expose] public section

namespace P0038

section

variable {I : Bool → Type}

/-- The value of a word, if the letters have values in a monoid. -/
def wordVal {M : Type} [Monoid M] (z : ∀ i, I i → M) (w : List (Σ i, I i)) : M :=
  (w.map fun a => z a.1 a.2).prod

theorem wordVal_nil {M : Type} [Monoid M] {z : ∀ i, I i → M} : wordVal z [] = 1 := rfl

theorem wordVal_cons {M : Type} [Monoid M] {z : ∀ i, I i → M} (a : Σ i, I i)
    (w : List (Σ i, I i)) : wordVal z (a :: w) = z a.1 a.2 * wordVal z w := List.prod_cons

theorem map_wordVal {M M' : Type} [Monoid M] [Monoid M'] (f : M →* M') (z : ∀ i, I i → M)
    (w : List (Σ i, I i)) : f (wordVal z w) = wordVal (fun i a => f (z i a)) w :=
  (map_list_prod f _).trans (congrArg List.prod List.map_map)

variable {E L : Type} [DivisionRing E] [DivisionRing L] {ι : E →+* L} {S : Bool → Subfield L}
  {z : ∀ i, I i → L}

/-- For every word `w₀` there is an additive left `E`-linear map to `E` with the value `1` at `w₀`
and the value `0` at all other words that are not longer than `w₀`. -/
theorem exists_dual_word
    (hι : ∀ i e, ι e ∈ S i)
    (hadd : ∀ ω : L →+ L, (∀ e b, ω (ι e * b) = ι e * ω b) → ∃ α : Bool → L →+ L,
      (∀ i, ∀ x ∈ S i, ∀ b, α i (x * b) = x * α i b) ∧ ω = α true + α false)
    (hz : ∀ i a, z i a ∈ S i) (hind : ∀ i, Indep ι fun o : Option (I i) => o.elim 1 (z i))
    (w₀ : List (Σ i, I i)) (hw₀ : w₀.IsChain fun a b => a.1 ≠ b.1) :
    ∃ ν : L →+ E, (∀ e b, ν (ι e * b) = e * ν b) ∧ ν (wordVal z w₀) = 1 ∧
      ∀ w : List (Σ i, I i), (w.IsChain fun a b => a.1 ≠ b.1) → w.length ≤ w₀.length → w ≠ w₀ →
        ν (wordVal z w) = 0 := by
  classical
  induction w₀ with
  | nil =>
    obtain ⟨ν, hν, h1⟩ := exists_left_functional ι one_ne_zero
    exact ⟨ν, hν, h1, fun w _ hl h => absurd (List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)) h⟩
  | cons x₀ t ih =>
    obtain ⟨i, a₀⟩ := x₀
    obtain ⟨lam, hlam, hlam1, hlam0⟩ := ih hw₀.tail
    obtain ⟨α, hα, hαadd⟩ := hadd ((ι : E →+ L).comp lam) fun e b => by simp [hlam]
    have hsum (b : L) : ι (lam b) = α i b + α (!i) b := by
      have h := DFunLike.congr_fun hαadd b
      cases i
      · exact h.trans (add_comm _ _)
      · exact h
    let β : L →+ L := α (!i) - AddMonoidHom.mulRight (α (!i) 1)
    have hβ (b : L) : β b = α (!i) b - b * α (!i) 1 := rfl
    have hβ1 : β 1 = 0 := by rw [hβ, one_mul, sub_self]
    have hβj (x : L) (hx : x ∈ S (!i)) (b : L) : β (x * b) = x * β b := by
      rw [hβ, hβ, hα _ x hx, mul_sub, mul_assoc]
    have hβi (x : L) (hx : x ∈ S i) (b : L) :
        β (x * b) = ι (lam (x * b)) - x * ι (lam b) + x * β b := by
      rw [hβ, hβ, hsum, hsum, hα i x hx, mul_sub, mul_add, mul_assoc]
      abel
    -- the head of `t` has not the index `i`
    have ht (a : I i) (w : List (Σ i, I i)) : (⟨i, a⟩ : Σ i, I i) :: w ≠ t := by
      rintro rfl
      exact (List.isChain_cons_cons.1 hw₀).1 rfl
    have claim (w : List (Σ i, I i)) (hw : w.IsChain fun a b => a.1 ≠ b.1)
        (hl : w.length ≤ t.length + 1)
        (hj : w.length = t.length + 1 → ∀ x ∈ w.head?, x.1 = !i) : β (wordVal z w) = 0 := by
      induction w with
      | nil => exact hβ1
      | cons x w ihw =>
        have hw0 : β (wordVal z w) = 0 := by
          refine ihw hw.tail (by simp only [List.length_cons] at hl; omega) fun h => ?_
          simp only [List.length_cons] at hl
          omega
        obtain ⟨k, a⟩ := x
        rw [wordVal_cons]
        by_cases hk : k = !i
        · subst hk
          rw [hβj _ (hz _ a), hw0, mul_zero]
        · obtain rfl : k = i := by
            cases i <;> cases k <;> simp_all
          have hl' : w.length + 1 ≠ t.length + 1 := fun h =>
            hk (hj h ⟨k, a⟩ rfl)
          simp only [List.length_cons] at hl
          rw [hβi _ (hz _ a), hw0, ← wordVal_cons ⟨k, a⟩ w,
            hlam0 _ hw (by simp only [List.length_cons]; omega) (ht a w),
            hlam0 w hw.tail (by omega) (by rintro rfl; omega)]
          simp
    -- a functional for the letters
    obtain ⟨μ, hμ, hμv⟩ := (hind i).exists_extend (W := E) fun o => if o = some a₀ then 1 else 0
    have hμ1 : μ 1 = 0 := by simpa using hμv none
    have hμz (a : I i) : μ (z i a) = if a = a₀ then 1 else 0 := by simpa using hμv (some a)
    -- the values at the words that begin with a letter of index `i`
    have hval (a : I i) (w : List (Σ i, I i)) (hw : (⟨i, a⟩ :: w).IsChain fun a b => a.1 ≠ b.1)
        (hl : w.length ≤ t.length) :
        -μ (β (wordVal z (⟨i, a⟩ :: w))) = if a = a₀ ∧ w = t then 1 else 0 := by
      have hw0 : β (wordVal z w) = 0 := claim w hw.tail (by omega) fun h => by omega
      have h1 (e : E) : μ (ι e) = 0 := by
        have := hμ e 1
        rwa [smul_eq_mul, mul_one, hμ1, smul_zero] at this
      rw [wordVal_cons, hβi _ (hz _ a), hw0, mul_zero, add_zero, map_sub, h1, zero_sub, neg_neg]
      by_cases hwt : w = t
      · subst hwt
        simp [hlam1, hμz]
      · rw [hlam0 w hw.tail hl hwt]
        simp [hwt]
    refine ⟨-(μ.comp β), fun e b => ?_, ?_, fun w hw hl hne => ?_⟩
    · change -μ (β (ι e * b)) = e * -μ (β b)
      rw [hβj _ (hι _ e), ← smul_eq_mul (ι e), hμ, smul_eq_mul, mul_neg]
    · exact (hval a₀ t hw₀ le_rfl).trans (by simp)
    · change -μ (β (wordVal z w)) = 0
      cases w with
      | nil => rw [wordVal_nil, hβ1, map_zero, neg_zero]
      | cons x w =>
        obtain ⟨k, a⟩ := x
        by_cases hk : k = i
        · subst hk
          rw [hval a w hw (by simpa using hl), ite_eq_right]
          rintro ⟨rfl, rfl⟩
          exact hne rfl
        · rw [claim _ hw hl fun _ x hx => ?_, map_zero, neg_zero]
          obtain rfl : (⟨k, a⟩ : Σ i, I i) = x := by simpa using hx
          cases i <;> cases k <;> simp_all

end

/-- **Independence of words.** The index `i : Bool` distinguishes the two division subrings `S i`.
The letters are given by families `z i` in `S i`. A word is a list of letters such that consecutive
letters have different indices. -/
theorem indep_words {E L : Type} [DivisionRing E] [DivisionRing L] {ι : E →+* L}
    {S : Bool → Subfield L} (hι : ∀ i e, ι e ∈ S i)
    (hadd : ∀ ω : L →+ L, (∀ e b, ω (ι e * b) = ι e * ω b) → ∃ α : Bool → L →+ L,
      (∀ i, ∀ x ∈ S i, ∀ b, α i (x * b) = x * α i b) ∧ ω = α true + α false)
    {I : Bool → Type} {z : ∀ i, I i → L} (hz : ∀ i a, z i a ∈ S i)
    (hind : ∀ i, Indep ι fun o : Option (I i) => o.elim 1 (z i)) :
    Indep ι fun w : {w : List (Σ i, I i) // w.IsChain fun a b => a.1 ≠ b.1} =>
      (w.1.map fun a => z a.1 a.2).prod := by
  classical
  intro a ha
  by_contra h0
  obtain ⟨w₀, hw₀, hmax⟩ := a.support.exists_max_image (fun w => w.1.length)
    (Finsupp.support_nonempty_iff.2 h0)
  obtain ⟨ν, hν, h1, hν0⟩ := exists_dual_word hι hadd hz hind w₀.1 w₀.2
  refine Finsupp.mem_support_iff.1 hw₀ ?_
  have h := congrArg ν ha
  rw [Finsupp.sum, map_sum, map_zero, Finset.sum_eq_single_of_mem w₀ hw₀] at h
  · rw [smul_eq_mul, hν] at h
    exact (mul_one _).symm.trans ((congrArg (a w₀ * ·) h1).symm.trans h)
  · intro w hw hne
    rw [smul_eq_mul, hν]
    exact mul_eq_zero_of_right _ (hν0 w.1 w.2 (hmax w hw) fun h => hne (Subtype.ext h))

end P0038
