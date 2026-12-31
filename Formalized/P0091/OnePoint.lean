module

public import Formalized.P0091.AddPoint
public import Formalized.P0091.Transport

/-!
# The extension of a frame by a copy of one point

Let `X` be a finite part of a frame `F`, and let `v` be another point of `F` to which no arrow leads
from `X`. A copy `h` of `X` in a frame `E` is given. We extend `E` by a new point `none` such that
`h` together with `v ↦ none` is a copy of `X ∪ {v}`.

A copy keeps only finitely much of the structure: the arrows with an index in a finite set `J`, and
the labels of precision at most `K`. So the probabilities in `E` are only almost the same as the
probabilities in `F`. The new point gets arrows to all points of the copy of `X`. If `F` has an
arrow from `v` to `z`, then we take its index. Otherwise the new arrow gets an index outside of `J`,
and so the copy does not see it. But the arrow allows a slightly larger error.

The random order on the larger set is a convex combination of two random orders. The first one comes
from the random order of `F`. Its errors can be a little too large, because `h` does not keep the
probabilities exactly. The second one comes from the room at the point `v` in the frame `F`. Its
errors are smaller than necessary for the old arrows. It gets a small weight, because there is no
control over its errors for the new arrows.

* `P0091.Labelling.Copies`: the map `h` is a copy of a finite part of a labelling, for finitely many
  indices and precisions.
* `P0091.StarAt`: the tuples in `X ∪ {v}` whose copies are stars with the source `none`.
* `P0091.exists_labels`, `P0091.exists_randomOrder`: the labels and the random order on the larger
  set.
* `P0091.Frame.extend_one`: the extension by one point.
-/

@[expose] public section

namespace P0091

universe w

open Function Rounded

/-! ### Copies of finite parts -/

section Copies

variable {N M : Type*}

/-- `h` copies the finite part `X` of the labelling `A` into the labelling `B`. The functions with
an index in `J` are respected, as far as they stay in `X`, and the labels of precision at most `K`
are kept. -/
structure Labelling.Copies (A : Labelling N) (B : Labelling M) (J : Finset ℕ) (K : ℕ)
    (X : Finset N) (h : N → M) : Prop where
  injOn : Set.InjOn h X
  mv : ∀ n ∈ J, ∀ u ∈ X, A.mv n u ∈ X → B.mv n (h u) = h (A.mv n u)
  lab : ∀ k ≤ K, ∀ {l : ℕ} (a : Fin (l + 2) → N), (∀ i, a i ∈ X) → B.lab k (h ∘ a) = A.lab k a

/-- Every finite part of a labelling is a copy of itself. -/
theorem Labelling.Copies.refl (A : Labelling N) (J : Finset ℕ) (K : ℕ) (X : Finset N) :
    A.Copies A J K X id :=
  ⟨injective_id.injOn, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

end Copies

/-! ### Stars whose source is the new point -/

section Stars

variable {N M : Type*} {X : Finset N} {v : N} {ix : N → ℕ} {h : N → M} {mv : ℕ → M → M}
  {n l : ℕ}

/-- The entries of the tuple `b` are `v` and points of `X`, and `v` occurs. The largest value of the
function `ix` at the points of `X` in this tuple is `n`. -/
structure StarAt (X : Finset N) (v : N) (ix : N → ℕ) (n : ℕ) {l : ℕ} (b : Fin (l + 2) → N) :
    Prop where
  source : ∃ i, b i = v
  last : ∃ i, b i ∈ X ∧ ix (b i) = n
  entry : ∀ i, b i = v ∨ b i ∈ X ∧ ix (b i) ≤ n

theorem StarAt.mem {b : Fin (l + 2) → N} (hb : StarAt X v ix n b) (i : Fin (l + 2)) :
    b i = v ∨ b i ∈ X :=
  (hb.entry i).imp_right And.left

theorem StarAt.index_eq {n' : ℕ} (hvX : v ∉ X) {b : Fin (l + 2) → N} (hb : StarAt X v ix n b)
    (hb' : StarAt X v ix n' b) : n = n' := by
  have key {n n' : ℕ} (hb : StarAt X v ix n b) (hb' : StarAt X v ix n' b) : n ≤ n' := by
    obtain ⟨i, hi, rfl⟩ := hb.last
    exact ((hb'.entry i).resolve_left fun e => hvX (e ▸ hi)).2
  exact (key hb hb').antisymm (key hb' hb)

/-- A tuple of different entries that contains `v` has another entry, and so it is a star. -/
theorem exists_starAt {b : Fin (l + 2) → N} (hb : Injective b) (hbX : ∀ i, b i = v ∨ b i ∈ X)
    (hv : ∃ i, b i = v) : ∃ n, StarAt X v ix n b := by
  classical
  obtain ⟨i, hi⟩ := hv
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => b i ∈ X)
    (fun i => ix (b i)) ⟨j, by simpa using (hbX j).resolve_left fun e => hj (hb (e.trans hi.symm))⟩
  exact ⟨ix (b m), ⟨i, hi⟩, ⟨m, by simpa using hm, rfl⟩, fun i =>
    (hbX i).imp_right fun hi => ⟨hi, hmax i (by simpa using hi)⟩⟩

/-- The copies of the stars are stars with the source `none`. -/
theorem StarAt.isStar [DecidableEq N] (hvX : v ∉ X) (hix : Set.InjOn ix X) {b : Fin (l + 2) → N}
    (hb : StarAt X v ix n b) :
    IsStar (addMove mv (newArrow X h ix)) none n (optionMap h v ∘ b) := by
  have hne {z : N} (hz : z ∈ X) : z ≠ v := fun e => hvX (e ▸ hz)
  have hX {z : N} (hz : z ∈ X) : newArrow X h ix (ix z) = optionMap h v z := by
    rw [(newArrow_eq_some_iff hix).2 ⟨z, hz, rfl, rfl⟩, optionMap_of_ne h (hne hz)]
  obtain ⟨i, hi⟩ := hb.source
  obtain ⟨j, hj, hj'⟩ := hb.last
  refine ⟨⟨i, by rw [comp_apply, hi, optionMap_self]⟩, ⟨j, ?_⟩, ?_, fun i => ?_⟩
  · rw [addMove_none, ← hj', hX hj, comp_apply]
  · rw [addMove_none, ← hj', hX hj, optionMap_of_ne h (hne hj)]
    exact Option.some_ne_none _
  · refine (hb.entry i).imp (fun e => ?_) fun ⟨h₁, h₂⟩ => ⟨ix (b i), h₂, ?_⟩
    · rw [comp_apply, e, optionMap_self]
    · rw [addMove_none, hX h₁, comp_apply]

/-- All stars with the source `none` are copies. -/
theorem exists_starAt_of_isStar [DecidableEq N] (hvX : v ∉ X) (hix : Set.InjOn ix X)
    (hh : Set.InjOn h X) {a : Fin (l + 2) → Option M}
    (ha : IsStar (addMove mv (newArrow X h ix)) none n a) :
    ∃ b, StarAt X v ix n b ∧ a = optionMap h v ∘ b := by
  have hne {z : N} (hz : z ∈ X) : z ≠ v := fun e => hvX (e ▸ hz)
  have hX {m : ℕ} {x : Option M} (hx : addMove mv (newArrow X h ix) m none = x) (hx' : x ≠ none) :
      ∃ z ∈ X, ix z = m ∧ x = optionMap h v z := by
    obtain ⟨y, rfl⟩ := Option.ne_none_iff_exists'.1 hx'
    obtain ⟨z, hz, h₁, rfl⟩ := (newArrow_eq_some_iff hix).1 hx
    exact ⟨z, hz, h₁, (optionMap_of_ne h (hne hz)).symm⟩
  have key (i : Fin (l + 2)) : ∃ z, a i = optionMap h v z ∧ (z = v ∨ z ∈ X ∧ ix z ≤ n) := by
    by_cases hi : a i = none
    · exact ⟨v, by rw [hi, optionMap_self], .inl rfl⟩
    · obtain ⟨m, hm, e⟩ := (ha.entry i).resolve_left hi
      obtain ⟨z, hz, rfl, h₁⟩ := hX e hi
      exact ⟨z, h₁, .inr ⟨hz, hm⟩⟩
  choose b hb hb' using key
  have hv {z : N} (hz : z = v ∨ z ∈ X ∧ ix z ≤ n) : optionMap h v z = none → z = v := fun e => by
    by_contra hne
    rw [optionMap_of_ne h hne] at e
    cases e
  refine ⟨b, ⟨?_, ?_, hb'⟩, funext hb⟩
  · obtain ⟨i, hi⟩ := ha.source
    exact ⟨i, hv (hb' i) ((hb i).symm.trans hi)⟩
  · obtain ⟨i, hi⟩ := ha.last
    have hi' : a i ≠ none := fun e => ha.ne (hi.symm.trans e)
    obtain ⟨z, hz, h₁, h₂⟩ := hX hi.symm hi'
    obtain ⟨h₃, -⟩ := (hb' i).resolve_left fun e => hi' (by rw [hb i, e, optionMap_self])
    rw [hb i, optionMap_of_ne h (hne h₃), optionMap_of_ne h (hne hz)] at h₂
    refine ⟨i, h₃, ?_⟩
    rw [hh h₃ hz (Option.some.inj h₂), h₁]

/-- Suppose that no arrow leads from `X` to `v`, and that every point `z` of `X` that is the end of
an arrow from `v` has the index of this arrow as the value `ix z`, which is at most `K`. Then a star
of index `n > K` has an error of at most `rad k`, and a star of index `n ≤ K` has an error of at
most `tol n k`. -/
theorem StarAt.err {F : Frame N} (hvX : v ∉ X) (hv : ∀ u ∈ X, ∀ n, F.mv n u ≠ v) {K : ℕ}
    (hnew : ∀ z ∈ X, ∀ m, F.mv m v = z → ix z = m ∧ m ≤ K) {b : Fin (l + 2) → N}
    (hb : StarAt X v ix n b) (k : ℕ) :
    |F.ord.p b - val (F.lab k b)| ≤ rad k ∨ n ≤ K ∧ |F.ord.p b - val (F.lab k b)| ≤ tol n k := by
  refine (F.err k b).imp_right fun ⟨v', n', hs, he⟩ => ?_
  obtain rfl : v' = v := by
    by_contra hne
    obtain ⟨i, hi⟩ := hs.source
    obtain ⟨j, hj⟩ := hb.source
    have hX : v' ∈ X := hi ▸ (hb.mem i).resolve_left fun e => hne (hi.symm.trans e)
    rcases hs.entry j with e | ⟨m, -, e⟩
    exacts [hne (e.symm.trans hj), hv v' hX m (e.trans hj)]
  have hX {i : Fin (l + 2)} {m : ℕ} (hi : F.mv m v' = b i) (hi' : b i ≠ v') :
      b i ∈ X ∧ ix (b i) = m ∧ m ≤ K :=
    have h := (hb.mem i).resolve_left hi'
    ⟨h, hnew _ h m hi⟩
  obtain ⟨i, hi⟩ := hs.last
  obtain ⟨h₁, h₂, h₃⟩ := hX hi.symm (hi ▸ hs.ne)
  obtain rfl : n = n' := hb.index_eq hvX ⟨hb.source, ⟨i, h₁, h₂⟩, fun j => by
    by_cases hj : b j = v'
    · exact .inl hj
    · obtain ⟨m, hm, e⟩ := (hs.entry j).resolve_left hj
      obtain ⟨h₁, h₂, -⟩ := hX e hj
      exact .inr ⟨h₁, h₂ ▸ hm⟩⟩
  exact ⟨h₃, he⟩

/-- If every point `z` of `X` with `ix z ≤ K` is the end of the arrow of index `ix z` from `v`, then
the stars of index at most `K` are stars in the frame. -/
theorem StarAt.isStar_of_le {mv : ℕ → N → N} (hvX : v ∉ X) {K : ℕ}
    (hold : ∀ z ∈ X, ix z ≤ K → mv (ix z) v = z) {b : Fin (l + 2) → N} (hb : StarAt X v ix n b)
    (hn : n ≤ K) : IsStar mv v n b := by
  obtain ⟨i, hi, rfl⟩ := hb.last
  have h := hold _ hi hn
  exact ⟨hb.source, ⟨i, h.symm⟩, fun e => hvX (by rwa [← e, h]), fun j =>
    (hb.entry j).imp_right fun ⟨h₁, h₂⟩ => ⟨_, h₂, hold _ h₁ (h₂.trans hn)⟩⟩

end Stars

/-! ### The labels of the tuples that contain the new point -/

/-- **Labels on the larger set.** The labels of the frame `E` are kept. For a precision of at most
`K`, the labels of the tuples that contain the new point are copied from the frame `F` as far as
possible. All other tuples get rounded values of the probabilities. -/
theorem exists_labels {N M : Type*} (F : Frame N) (E : Frame M) {Y : Set N} {h : N → Option M}
    (hh : Set.InjOn h Y) (μ : RandomOrder (Option M)) (K : ℕ) :
    ∃ c : ∀ (k : ℕ) {l : ℕ}, (Fin (l + 2) → Option M) → Label k,
      (∀ (k : ℕ) {l : ℕ} (a : Fin (l + 2) → M), c k (some ∘ a) = E.lab k a) ∧
      (∀ k ≤ K, ∀ {l : ℕ} (b : Fin (l + 2) → N), (∀ i, b i ∈ Y) → (∃ i, h (b i) = none) →
        c k (h ∘ b) = F.lab k b) ∧
      (∀ (k : ℕ) {l : ℕ} (a : Fin (l + 2) → Option M), ¬ Injective a → c k a = 0) ∧
      ∀ (k : ℕ) {l : ℕ} (a : Fin (l + 2) → Option M), (∃ i, a i = none) →
        (k ≤ K → ¬ ∃ b : Fin (l + 2) → N, (∀ i, b i ∈ Y) ∧ h ∘ b = a) →
          |μ.p a - val (c k a)| ≤ rad k := by
  classical
  let c (k : ℕ) {l : ℕ} (a : Fin (l + 2) → Option M) : Label k :=
    if h₁ : ∃ a' : Fin (l + 2) → M, some ∘ a' = a then E.lab k h₁.choose
    else if h₂ : k ≤ K ∧ ∃ b : Fin (l + 2) → N, (∀ i, b i ∈ Y) ∧ h ∘ b = a then
      F.lab k h₂.2.choose
    else if Injective a then (exists_label k ⟨μ.p_nonneg a, μ.p_le_one a⟩).choose
    else 0
  have hnone {l : ℕ} {a : Fin (l + 2) → Option M} (ha : ∃ i, a i = none) :
      ¬ ∃ a' : Fin (l + 2) → M, some ∘ a' = a := by
    rintro ⟨a', rfl⟩
    obtain ⟨i, hi⟩ := ha
    cases hi
  refine ⟨c, fun k l a => ?_, fun k hk l b hb hv => ?_, fun k l a ha => ?_, fun k l a ha ha' => ?_⟩
  · have h₁ : ∃ a' : Fin (l + 2) → M, some ∘ a' = some ∘ a := ⟨a, rfl⟩
    refine (dite_eq_left h₁).trans (congrArg _ ?_)
    exact (Option.some_injective M).comp_left h₁.choose_spec
  · have h₂ : k ≤ K ∧ ∃ b' : Fin (l + 2) → N, (∀ i, b' i ∈ Y) ∧ h ∘ b' = h ∘ b := ⟨hk, b, hb, rfl⟩
    refine (dite_eq_right (hnone hv)).trans ((dite_eq_left h₂).trans (congrArg _ ?_))
    obtain ⟨h₃, h₄⟩ := h₂.2.choose_spec
    exact funext fun i => hh (h₃ i) (hb i) (congrFun h₄ i)
  · simp only [c]
    split_ifs with h₁ h₂
    · refine E.lab_eq_zero k _ fun h' => ha ?_
      rw [← h₁.choose_spec]
      exact (Option.some_injective M).comp h'
    · refine F.lab_eq_zero k _ fun h' => ha ?_
      rw [← h₂.2.choose_spec.2]
      exact fun i j e => h' (hh (h₂.2.choose_spec.1 i) (h₂.2.choose_spec.1 j) e)
    · rfl
  · simp only [c]
    rw [dite_eq_right (hnone ha), dite_eq_right fun h₂ => ha' h₂.1 h₂.2]
    split_ifs with h₃
    · have h₄ := (exists_label k ⟨μ.p_nonneg a, μ.p_le_one a⟩).choose_spec
      linarith [rad_pos k]
    · rw [μ.p_eq_zero h₃, val_zero, sub_zero, abs_zero]
      exact (rad_pos k).le

/-- Every bound of the form `C * (3 * rad K')` becomes small for large `K'`. -/
theorem exists_precision (C : ℝ) {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∃ K' ≥ K, C * (3 * rad K') ≤ ε := by
  have h : Filter.Tendsto (fun k => C * (3 * rad k)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_rad.const_mul 3).const_mul C
  exact ((Filter.eventually_ge_atTop K).and (h.eventually_le_const hε)).exists

/-! ### The random order on the larger set -/

/-- The distance from `z` is a convex function. -/
theorem abs_mix_sub_le {t x y z A B : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hx : |x - z| ≤ A)
    (hy : |y - z| ≤ B) : |(1 - t) * x + t * y - z| ≤ (1 - t) * A + t * B := by
  rw [show (1 - t) * x + t * y - z = (1 - t) * (x - z) + t * (y - z) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · rw [abs_of_nonneg (sub_nonneg.2 ht₁)]
    exact mul_le_mul_of_nonneg_left hx (sub_nonneg.2 ht₁)
  · rw [abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left hy ht

/-- **The random order for the new point.** Let `h` be a copy of `X` in the frame `E` that is good
enough, compared with the numbers `K` and `gap K`. The points of `X` with `ix z ≤ K` are the ends of
arrows from `v` in the frame `F`; the other ones will be ends of new arrows. Then there are two
random orders `μ` and `ν` on the larger set that extend the random order of `E`. For the copies of
the stars of index `n`, the order `μ` has errors of at most `tol n k`, and a little less if `n` is
the index of a new arrow. The order `ν` has smaller errors for the old arrows. -/
theorem exists_randomOrder {N M : Type*} [DecidableEq N] {F : Frame N} {E : Frame M} {X : Finset N}
    {v : N} (hvX : v ∉ X) (hv : ∀ u ∈ X, ∀ n, F.mv n u ≠ v) {ix : N → ℕ} (hix : Set.InjOn ix X)
    {K K' : ℕ} (hnew : ∀ z ∈ X, ∀ m, F.mv m v = z → ix z = m ∧ m ≤ K)
    (hold : ∀ z ∈ X, ix z ≤ K → F.mv (ix z) v = z) (hK' : fine K ≤ K')
    (hδ : 2 ^ (X.card * X.card) * (3 * rad K') ≤ rad (X.sup ix + K + 1) / 4 * (gap K / 2))
    {h : N → M} (hh : Set.InjOn h X)
    (hlab : ∀ k ≤ K', ∀ {l : ℕ} (a : Fin (l + 2) → N), (∀ i, a i ∈ X) →
      E.lab k (h ∘ a) = F.lab k a) :
    ∃ μ ν : RandomOrder (Option M),
      (∀ {l : ℕ} (a : Fin (l + 2) → M), μ.p (some ∘ a) = E.ord.p a) ∧
      (∀ {l : ℕ} (a : Fin (l + 2) → M), ν.p (some ∘ a) = E.ord.p a) ∧
      (∀ k ≤ K, ∀ n ≤ K, ∀ {l : ℕ} (b : Fin (l + 2) → N), StarAt X v ix n b →
        |μ.p (optionMap h v ∘ b) - val (F.lab k b)| ≤ tol n k ∧
          |ν.p (optionMap h v ∘ b) - val (F.lab k b)| ≤ tol n k - gap K / 2) ∧
      ∀ k ≤ K, ∀ n > K, ∀ {l : ℕ} (b : Fin (l + 2) → N), StarAt X v ix n b →
        |μ.p (optionMap h v ∘ b) - val (F.lab k b)| ≤ tol n k - rad (n + k + 1) / 2 := by
  have hne {z : N} (hz : z ∈ X) : z ≠ v := fun e => hvX (e ▸ hz)
  -- the ends of the old arrows
  let X' := X.filter (ix · ≤ K)
  have hXX' {z : N} (hz : z ∈ X') : z ∈ X := (Finset.mem_filter.1 hz).1
  have hcard : X'.card ≤ K + 1 := by
    refine (Finset.card_le_card_of_injOn (t := Finset.range (K + 1)) ix (fun z hz => ?_)
      (hix.mono fun z hz => hXX' hz)).trans_eq (Finset.card_range _)
    exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hz).2))
  -- the weight of the correction
  set t := rad (X.sup ix + K + 1) / 4 with ht_def
  have ht : 0 < t := div_pos (rad_pos _) (by norm_num)
  have ht₁ : t ≤ 1 := by
    have := rad_antitone (Nat.zero_le (X.sup ix + K + 1))
    rw [rad_zero] at this
    linarith
  -- the random order of `F` near `v`, transported to the larger set
  obtain ⟨ρ, hρ, hρ'⟩ := RandomOrder.exists_transport F.ord E.ord hvX hh (h' := optionMap h v)
    (optionMap_self h v) (fun u hu => optionMap_of_ne h (hne hu)) (δ := 3 * rad K')
    (by linarith [rad_pos K']) fun a ha => by
      have h₁ := F.abs_err_le K' a
      have h₂ := E.abs_err_le K' (h ∘ a)
      rw [hlab K' le_rfl a ha] at h₂
      rw [abs_le] at h₁ h₂ ⊢
      constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  -- a random order with smaller errors at the old arrows, transported to the larger set
  obtain ⟨ν₀, hν₁, hν₂⟩ := F.room v K
  obtain ⟨ν, hν, hν'⟩ := RandomOrder.exists_transport ν₀ E.ord (X := X') (fun h => hvX (hXX' h))
    (hh.mono fun z hz => hXX' hz) (h' := optionMap h v) (optionMap_self h v)
    (fun u hu => optionMap_of_ne h (hne (hXX' hu))) (δ := 4 * rad (fine K))
    (by linarith [rad_pos (fine K)]) fun a ha => by
      have h₁ := hν₁ a fun i => ⟨hne (hXX' (ha i)), ix (a i), (Finset.mem_filter.1 (ha i)).2,
        hold _ (hXX' (ha i)) (Finset.mem_filter.1 (ha i)).2⟩
      have h₂ := E.abs_err_le (fine K) (h ∘ a)
      rw [hlab (fine K) hK' a fun i => hXX' (ha i)] at h₂
      rw [abs_le] at h₁ h₂ ⊢
      constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, rad_pos (fine K)]
  have hloss := pow_mul_rad_fine_le hcard
  refine ⟨FinProb.mix ⟨t, ht.le, ht₁⟩ ρ ν, ν, fun a => ?_, hν, fun k hk n hn l b hb => ?_,
    fun k hk n hn l b hb => ?_⟩
  · rw [RandomOrder.p_mix, hρ, hν]
    ring
  · have h₁ := hρ' b hb.mem
    have h₂ := hν' b fun i => (hb.entry i).imp_right fun ⟨h₁, h₂⟩ =>
      Finset.mem_filter.2 ⟨h₁, h₂.trans hn⟩
    have h₃ := hν₂ k hk n hn b (hb.isStar_of_le hvX hold hn)
    have h₄ : |F.ord.p b - val (F.lab k b)| ≤ tol n k :=
      (hb.err hvX hv hnew k).elim (fun h => h.trans (rad_le_tol n k)) And.right
    have h₅ : |ν.p (optionMap h v ∘ b) - val (F.lab k b)| ≤ tol n k - gap K / 2 := by
      have := abs_sub_le (ν.p (optionMap h v ∘ b)) (ν₀.p b) (val (F.lab k b))
      linarith
    refine ⟨?_, h₅⟩
    have h₆ : |ρ.p (optionMap h v ∘ b) - val (F.lab k b)| ≤ tol n k + t * (gap K / 2) := by
      have := abs_sub_le (ρ.p (optionMap h v ∘ b)) (F.ord.p b) (val (F.lab k b))
      linarith
    rw [RandomOrder.p_mix]
    refine (abs_mix_sub_le ht.le ht₁ h₆ h₅).trans ?_
    have := mul_nonneg (mul_nonneg ht.le ht.le) (gap_pos K).le
    linarith
  · have h₁ := hρ' b hb.mem
    have h₂ : |F.ord.p b - val (F.lab k b)| ≤ rad k :=
      (hb.err hvX hv hnew k).elim id fun h => absurd h.1 (not_le.2 hn)
    have h₃ : |ρ.p (optionMap h v ∘ b) - val (F.lab k b)| ≤ rad k + t * (gap K / 2) := by
      have := abs_sub_le (ρ.p (optionMap h v ∘ b)) (F.ord.p b) (val (F.lab k b))
      linarith
    have h₄ : |ν.p (optionMap h v ∘ b) - val (F.lab k b)| ≤ 1 + (rad k + t * (gap K / 2)) := by
      have h₅ : |ν.p (optionMap h v ∘ b) - ρ.p (optionMap h v ∘ b)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [ν.p_nonneg (optionMap h v ∘ b), ν.p_le_one (optionMap h v ∘ b),
          ρ.p_nonneg (optionMap h v ∘ b), ρ.p_le_one (optionMap h v ∘ b)]
      have := abs_sub_le (ν.p (optionMap h v ∘ b)) (ρ.p (optionMap h v ∘ b)) (val (F.lab k b))
      linarith
    -- the weight is small, compared with the additional error that is allowed for a new arrow
    have h₅ : t ≤ rad (n + k + 1) / 4 := by
      obtain ⟨i, hi, rfl⟩ := hb.last
      have h₆ := Finset.le_sup (f := ix) hi
      have h₇ : rad (X.sup ix + K + 1) ≤ rad (ix (b i) + k + 1) := rad_antitone (by omega)
      linarith
    have h₆ : gap K ≤ 1 := by
      have h₇ := gap_le K
      have h₈ := rad_antitone (Nat.zero_le (2 * K + 1))
      rw [rad_zero] at h₈
      linarith
    rw [RandomOrder.p_mix]
    refine (abs_mix_sub_le ht.le ht₁ h₃ h₄).trans ?_
    have := mul_le_mul_of_nonneg_left h₆ ht.le
    unfold tol
    linarith

/-! ### The extension by a copy of a point -/

/-- **A copy of one more point.** Let `X` be a finite part of the frame `F`, and let `v` be another
point of `F` to which no arrow leads from `X`. Let `h` be a sufficiently good copy of `X` in a frame
`E`. Then `E` can be extended by one point `none` such that `h` together with `v ↦ none` is a copy
of `X ∪ {v}`. How good the copy of `X` must be depends only on `F`, `X`, `v` and on the quality `J`,
`K` that is wanted for the copy of `X ∪ {v}`. -/
theorem Frame.extend_one {N : Type*} [DecidableEq N] (F : Frame N) {X : Finset N} {v : N}
    (hvX : v ∉ X) (hv : ∀ u ∈ X, ∀ n, F.mv n u ≠ v) (J : Finset ℕ) (K : ℕ) :
    ∃ K' : ℕ, ∀ {M : Type w} (E : Frame M) (h : N → M),
      F.toLabelling.Copies E.toLabelling J K' X h →
        ∃ E' : Frame (Option M), E.toLabelling.Embeds E'.toLabelling some ∧
          F.toLabelling.Copies E'.toLabelling J K (insert v X) (optionMap h v) := by
  -- the indices of the old arrows are at most `K₁`, and those of the new arrows are larger
  obtain ⟨ix₀, hix₀⟩ := exists_indexing F.index_inj X hvX J
  let K₁ := max K (max (J.sup id) (X.sup ix₀))
  obtain ⟨ix, hix⟩ := exists_indexing F.index_inj X hvX (Finset.range (K₁ + 1))
  have hnew : ∀ z ∈ X, ∀ m, F.mv m v = z → ix z = m ∧ m ≤ K₁ := fun z hz m e =>
    ⟨hix.eq_of_move z hz m e, by
      have h₁ := hix₀.eq_of_move z hz m e
      have h₂ := Finset.le_sup (f := ix₀) hz
      omega⟩
  have hold : ∀ z ∈ X, ix z ≤ K₁ → F.mv (ix z) v = z := fun z hz h =>
    hix.move_of_mem z hz (Finset.mem_range.2 (by omega))
  have hJ : ∀ m ∈ J, m ≤ K₁ := fun m hm =>
    (Finset.le_sup (f := id) hm).trans ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨K', hK', hδ⟩ := exists_precision (2 ^ (X.card * X.card))
    (mul_pos (div_pos (rad_pos (X.sup ix + K₁ + 1)) four_pos) (half_pos (gap_pos K₁))) (fine K₁)
  refine ⟨K', fun {M} E h hc => ?_⟩
  obtain ⟨μ, ν, hμ, hν, h₁, h₂⟩ :=
    exists_randomOrder hvX hv hix.injOn hnew hold hK' hδ hc.injOn hc.lab
  have hne {z : N} (hz : z ∈ X) : z ≠ v := fun e => hvX (e ▸ hz)
  have hinj : Set.InjOn (optionMap h v) {u | u = v ∨ u ∈ X} := by
    rintro u (rfl | hu) u' (rfl | hu') e
    · rfl
    · rw [optionMap_self, optionMap_of_ne h (hne hu')] at e
      cases e
    · rw [optionMap_self, optionMap_of_ne h (hne hu)] at e
      cases e
    · rw [optionMap_of_ne h (hne hu), optionMap_of_ne h (hne hu')] at e
      exact hc.injOn hu hu' (Option.some.inj e)
  obtain ⟨c, hc₁, hc₂, hc₀, hc₃⟩ := exists_labels F E hinj μ K₁
  have hc₂' {k n l : ℕ} (hk : k ≤ K₁) {b : Fin (l + 2) → N} (hb : StarAt X v ix n b) :
      c k (optionMap h v ∘ b) = F.lab k b :=
    hc₂ k hk b hb.mem (hb.source.imp fun i hi => by rw [hi, optionMap_self])
  -- different arrows have different ends
  have ht : ∀ n m b, newArrow X h ix n = some b → newArrow X h ix m = some b → n = m := by
    intro n m b hn hm
    obtain ⟨z, hz, rfl, rfl⟩ := (newArrow_eq_some_iff hix.injOn).1 hn
    obtain ⟨z', hz', rfl, e⟩ := (newArrow_eq_some_iff hix.injOn).1 hm
    rw [hc.injOn hz' hz e]
  -- the errors of the labels
  have err : ∀ (k : ℕ) {l : ℕ} (a : Fin (l + 2) → Option M), (∃ i, a i = none) →
      |μ.p a - val (c k a)| ≤ rad k ∨
        ∃ n, IsStar (addMove E.mv (newArrow X h ix)) none n a ∧
          |μ.p a - val (c k a)| ≤ tol n k := by
    intro k l a ha
    by_cases hinj' : Injective a
    · by_cases hka : k ≤ K₁ ∧
          ∃ b : Fin (l + 2) → N, (∀ i, b i = v ∨ b i ∈ X) ∧ optionMap h v ∘ b = a
      · obtain ⟨hk, b, hb, rfl⟩ := hka
        obtain ⟨n, hn⟩ := exists_starAt (ix := ix) hinj'.of_comp hb (ha.imp fun i hi => by
          by_contra hne'
          rw [comp_apply, optionMap_of_ne h hne'] at hi
          cases hi)
        refine .inr ⟨n, hn.isStar hvX hix.injOn, ?_⟩
        rw [hc₂' hk hn]
        rcases le_or_gt n K₁ with h₃ | h₃
        · exact (h₁ k hk n h₃ b hn).1
        · linarith [h₂ k hk n h₃ b hn, rad_pos (n + k + 1)]
      · exact .inl (hc₃ k a ha fun hk hb => hka ⟨hk, hb⟩)
    · refine .inl ?_
      rw [μ.p_eq_zero hinj', hc₀ k a hinj', val_zero, sub_zero, abs_zero]
      exact (rad_pos k).le
  -- the tuples that consist only of ends of arrows from the new point
  have targets {N₀ l : ℕ} {a : Fin (l + 2) → Option M}
      (ha : ∀ i, a i ≠ none ∧ ∃ n ≤ N₀, newArrow X h ix n = a i) :
      ∃ b : Fin (l + 2) → N, (∀ i, b i ∈ X ∧ ix (b i) ≤ N₀) ∧ a = some ∘ (h ∘ b) := by
    have key i : ∃ z, (z ∈ X ∧ ix z ≤ N₀) ∧ a i = some (h z) := by
      obtain ⟨hi, n, hn, e⟩ := ha i
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hi
      obtain ⟨z, hz, rfl, rfl⟩ := (newArrow_eq_some_iff hix.injOn).1 (e.trans hy)
      exact ⟨z, ⟨hz, hn⟩, hy⟩
    choose b hb hb' using key
    exact ⟨b, hb, funext hb'⟩
  have hoption {l : ℕ} {b : Fin (l + 2) → N} (hb : ∀ i, b i ∈ X) :
      some ∘ (h ∘ b) = optionMap h v ∘ b :=
    funext fun i => (optionMap_of_ne h (hne (hb i))).symm
  -- there is room at the new point
  have room : ∀ N₀, Labelling.HasRoom ⟨addMove E.mv (newArrow X h ix), c⟩ none N₀ := by
    intro N₀
    rcases le_or_gt N₀ K₁ with hN | hN
    · -- for small indices and precisions, the frame `F` gives the random order
      obtain ⟨ν', h₃, h₄⟩ := F.room v N₀
      have : Nonempty N := ⟨v⟩
      let π : Option M → N := invFunOn (optionMap h v) {u | u = v ∨ u ∈ X}
      have hπ : ∀ z, z = v ∨ z ∈ X → π (optionMap h v z) = z := fun z hz =>
        hinj.leftInvOn_invFunOn hz
      have hp {l : ℕ} {b : Fin (l + 2) → N} (hb : ∀ i, b i = v ∨ b i ∈ X) :
          (ν'.comap π).p (optionMap h v ∘ b) = ν'.p b := by
        rw [ν'.p_comap π fun i j e => ?_]
        · exact congrArg _ (funext fun i => hπ _ (hb i))
        · rw [comp_apply, comp_apply, hπ _ (hb i), hπ _ (hb j)] at e
          rw [comp_apply, comp_apply, e]
      refine ⟨ν'.comap π, fun a ha => ?_, fun k hk n hn l a ha => ?_⟩
      · obtain ⟨b, hb, rfl⟩ := targets ha
        dsimp only
        rw [hc₁, hc.lab (fine N₀) ((fine_monotone hN).trans hK') b fun i => (hb i).1,
          hoption fun i => (hb i).1, hp fun i => .inr (hb i).1]
        exact h₃ b fun i => ⟨hne (hb i).1, ix (b i), (hb i).2,
          hold _ (hb i).1 ((hb i).2.trans hN)⟩
      · obtain ⟨b, hb, rfl⟩ := exists_starAt_of_isStar hvX hix.injOn hc.injOn ha
        dsimp only
        rw [hp hb.mem, hc₂' (hk.trans hN) hb]
        exact h₄ k hk n hn b (hb.isStar_of_le hvX hold (hn.trans hN))
    · -- for large ones, we move a little from `μ` in the direction of `ν`
      set s := rad (2 * N₀ + 1) / 4 with hs_def
      have hs : 0 < s := div_pos (rad_pos _) (by norm_num)
      have hs₁ : s ≤ 1 := by
        have := rad_antitone (Nat.zero_le (2 * N₀ + 1))
        rw [rad_zero] at this
        linarith
      have hgap := gap_le N₀
      -- the errors change by at most `s`
      have near {l : ℕ} {a : Fin (l + 2) → Option M} {z A : ℝ} (hA : |μ.p a - z| ≤ A) :
          |(1 - s) * μ.p a + s * ν.p a - z| ≤ A + s := by
        have h₃ : |ν.p a - z| ≤ 1 + A := by
          have h₄ : |ν.p a - μ.p a| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith [ν.p_nonneg a, ν.p_le_one a, μ.p_nonneg a, μ.p_le_one a]
          linarith [abs_sub_le (ν.p a) (μ.p a) z]
        exact (abs_mix_sub_le hs.le hs₁ hA h₃).trans (by linarith)
      refine ⟨FinProb.mix ⟨s, hs.le, hs₁⟩ μ ν, fun a ha => ?_, fun k hk n hn l a ha => ?_⟩
      · obtain ⟨b, hb, rfl⟩ := targets ha
        dsimp only
        rw [RandomOrder.p_mix, hμ, hν, hc₁]
        have h₃ := E.abs_err_le (fine N₀) (h ∘ b)
        rw [show (1 - s) * E.ord.p (h ∘ b) + s * E.ord.p (h ∘ b) = E.ord.p (h ∘ b) by ring]
        linarith [rad_pos (fine N₀)]
      · obtain ⟨b, hb, rfl⟩ := exists_starAt_of_isStar hvX hix.injOn hc.injOn ha
        have hr : rad (2 * N₀ + 1) ≤ rad (n + k + 1) := rad_antitone (by omega)
        dsimp only
        rw [RandomOrder.p_mix]
        by_cases hk' : k ≤ K₁
        · rw [hc₂' hk' hb]
          rcases le_or_gt n K₁ with hn' | hn'
          · obtain ⟨h₃, h₄⟩ := h₁ k hk' n hn' b hb
            refine (abs_mix_sub_le hs.le hs₁ h₃ h₄).trans ?_
            obtain ⟨N₁, rfl⟩ : ∃ N₁, N₀ = N₁ + 1 := ⟨N₀ - 1, by omega⟩
            have h₅ := mul_le_mul_of_nonneg_left (gap_antitone (show K₁ ≤ N₁ by omega)) hs.le
            have h₆ := gap_succ N₁
            rw [show rad (2 * (N₁ + 1) + 1) = 4 * s by rw [hs_def]; ring] at h₆
            linarith
          · refine (near (h₂ k hk' n hn' b hb)).trans ?_
            linarith
        · refine (near (hc₃ k _ ?_ fun h => absurd h hk')).trans ?_
          · exact hb.source.imp fun i hi => by rw [comp_apply, hi, optionMap_self]
          · unfold tol
            linarith
  obtain ⟨E', hmv, -, hlab⟩ := E.exists_addPoint (newArrow X h ix) ht μ hμ c hc₁ hc₀ err room
  refine ⟨E', ⟨Option.some_injective M, fun n x => ?_, fun k l a => ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [hmv, addMove_some]
  · rw [hlab, hc₁]
  · simpa only [Finset.coe_insert, Set.insert_def, Finset.mem_coe] using hinj
  · intro n hn u hu hu'
    rw [hmv]
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [optionMap_self, addMove_none]
      by_cases hz : ∃ z ∈ X, ix z = n
      · obtain ⟨z, hz, rfl⟩ := hz
        rw [(newArrow_eq_some_iff hix.injOn).2 ⟨z, hz, rfl, rfl⟩, hold z hz (hJ _ hn),
          optionMap_of_ne h (hne hz)]
      · push Not at hz
        rw [newArrow_eq_none hz]
        rcases Finset.mem_insert.1 hu' with e | e
        · rw [e, optionMap_self]
        · exact absurd (hnew _ e n rfl).1 (hz _ e)
    · have hu₁ := (Finset.mem_insert.1 hu').resolve_left (hv u hu n)
      rw [optionMap_of_ne h (hne hu), optionMap_of_ne h (hne hu₁), addMove_some,
        hc.mv n hn u hu hu₁]
  · intro k hk l b hb
    have hk₁ : k ≤ K₁ := hk.trans (le_max_left _ _)
    rw [hlab]
    by_cases hbv : ∃ i, b i = v
    · exact hc₂ k hk₁ b (fun i => Finset.mem_insert.1 (hb i)) (hbv.imp fun i hi => by
        rw [hi, optionMap_self])
    · push Not at hbv
      have hbX i : b i ∈ X := (Finset.mem_insert.1 (hb i)).resolve_left (hbv i)
      rw [show optionMap h v ∘ b = some ∘ (h ∘ b) from funext fun i => optionMap_of_ne h (hbv i),
        hc₁, hc.lab k (hk₁.trans ((le_fine K₁).trans hK')) b hbX]

end P0091
