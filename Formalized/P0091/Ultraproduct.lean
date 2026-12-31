module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Formalized.P0091.Frame

/-!
# The frame of an ultraproduct

An ultraproduct of frames is a frame. The functions and the labels are given by the values that
occur almost everywhere. The random order is the limit of the random orders of the factors, where
the limit is taken for every set of linear orders.

The label of a star keeps its larger error only if the index of the star is the same almost
everywhere. Otherwise the indices tend to infinity along the ultrafilter, and so the errors are at
most `rad k` in the limit. This is the reason why the additional error of a star of index `n` has to
tend to `0` for `n → ∞`.

* `P0091.exists_tendsto_p`: the limit of random orders.
* `P0091.isStar_iff_eventually`: the stars in an ultraproduct.
* `P0091.exists_frame_ultraproduct`: the frame of an ultraproduct.
-/

@[expose] public section

namespace P0091

open Filter Topology Function Rounded

section

variable {ι : Type*} {U : Ultrafilter ι} {M : ι → Type*} {Q : Type*} {e : Q → ∀ i, M i}

/-- **The limit of random orders.** The probabilities for the coordinates of a tuple converge to the
probability for the tuple. -/
theorem exists_tendsto_p (he : ∀ q q', (∀ᶠ i in U, e q i = e q' i) → q = q')
    (μ : ∀ i, RandomOrder (M i)) : ∃ ν : RandomOrder Q, ∀ {l : ℕ} (a : Fin l → Q),
      Tendsto (fun i => (μ i).p fun j => e (a j) i) U (𝓝 (ν.p a)) := by
  obtain ⟨ν, hν⟩ := FinProb.exists_tendsto U fun i => (μ i).comap fun q => e q i
  refine ⟨ν, fun a => (hν {r | r.Chain a}).congr' ?_⟩
  have h : ∀ᶠ i in U, ∀ j j', e (a j) i = e (a j') i → a j = a j' := by
    refine eventually_all.2 fun j => eventually_all.2 fun j' => ?_
    by_cases h : a j = a j'
    · exact Eventually.of_forall fun _ _ => h
    · exact (Ultrafilter.eventually_not.2 fun h' => h (he _ _ h')).mono fun i hi hi' =>
        (hi hi').elim
  exact h.mono fun i hi => (μ i).p_comap _ hi

/-- The stars in an ultraproduct are the tuples whose coordinates are stars almost everywhere. -/
theorem isStar_iff_eventually {mv : ∀ i, ℕ → M i → M i}
    (he : ∀ q q', (∀ᶠ i in U, e q i = e q' i) → q = q') {mvQ : ℕ → Q → Q}
    (hmv : ∀ n q, ∀ᶠ i in U, e (mvQ n q) i = mv i n (e q i)) {v : Q} {n l : ℕ}
    {a : Fin (l + 2) → Q} :
    IsStar mvQ v n a ↔ ∀ᶠ i in U, IsStar (mv i) (e v i) n fun j => e (a j) i := by
  have hne : ∀ {q q'}, q ≠ q' → ∀ᶠ i in U, e q i ≠ e q' i := fun h =>
    Ultrafilter.eventually_not.2 fun h' => h (he _ _ h')
  constructor
  · intro ha
    obtain ⟨j, hj⟩ := ha.source
    obtain ⟨j', hj'⟩ := ha.last
    have h : ∀ᶠ i in U, ∀ j, e (a j) i = e v i ∨ ∃ m ≤ n, mv i m (e v i) = e (a j) i := by
      refine eventually_all.2 fun j => ?_
      rcases ha.entry j with h | ⟨m, hm, h⟩
      · exact Eventually.of_forall fun i => .inl (by rw [h])
      · exact (hmv m v).mono fun i hi => .inr ⟨m, hm, by rw [← hi, h]⟩
    filter_upwards [h, hmv n v, hne ha.ne] with i h₁ h₂ h₃
    exact ⟨⟨j, by rw [hj]⟩, ⟨j', by rw [hj', h₂]⟩, by rwa [← h₂], h₁⟩
  · intro h
    refine ⟨?_, ?_, fun h' => ?_, fun j => ?_⟩
    · obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.1 (h.mono fun i hi => hi.source)
      exact ⟨j, he _ _ hj⟩
    · obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.1 (h.mono fun i hi => hi.last)
      exact ⟨j, he _ _ ((hj.and (hmv n v)).mono fun i hi => hi.1.trans hi.2.symm)⟩
    · obtain ⟨i, h₁, h₂⟩ := (h.and (hmv n v)).exists
      exact h₁.ne (by rw [← h₂, h'])
    · refine (Ultrafilter.eventually_or.1 (h.mono fun i hi => hi.entry j)).imp (he _ _) fun h' => ?_
      obtain ⟨m, hm, h₁⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic n)).1 h'
      exact ⟨m, hm, he _ _ ((h₁.and (hmv m v)).mono fun i hi => hi.2.trans hi.1)⟩

end

/-- **The frame of an ultraproduct.** Let frames `F i` and an ultrafilter `U` be given. We describe
the ultraproduct as a set `Q` together with a map `e` that chooses a representative for every
element `q` of `Q`: elements with almost everywhere equal representatives are equal, and the
functions `mvQ n` are the functions of `F i` almost everywhere. Then there is a frame on `Q` with
these functions such that a tuple has the label `c` if and only if this is true for almost all
coordinates. -/
theorem exists_frame_ultraproduct {ι : Type*} (U : Ultrafilter ι) {M : ι → Type*}
    (F : ∀ i, Frame (M i)) {Q : Type*} (e : Q → ∀ i, M i)
    (he : ∀ q q', (∀ᶠ i in U, e q i = e q' i) → q = q') (mvQ : ℕ → Q → Q)
    (hmv : ∀ n q, ∀ᶠ i in U, e (mvQ n q) i = (F i).mv n (e q i)) :
    ∃ E : Frame Q, E.mv = mvQ ∧ ∀ (k : ℕ) {l : ℕ} (c : Label k) (a : Fin (l + 2) → Q),
      E.lab k a = c ↔ ∀ᶠ i in U, (F i).lab k (fun j => e (a j) i) = c := by
  have hne : ∀ {q q'}, q ≠ q' → ∀ᶠ i in U, e q i ≠ e q' i := fun h =>
    Ultrafilter.eventually_not.2 fun h' => h (he _ _ h')
  have hstar {v : Q} {n l : ℕ} {a : Fin (l + 2) → Q} :
      IsStar mvQ v n a ↔ ∀ᶠ i in U, IsStar (F i).mv (e v i) n fun j => e (a j) i :=
    isStar_iff_eventually he hmv
  have hrun : ∀ (w : List ℕ) q, ∀ᶠ i in U, e (run mvQ w q) i = run (F i).mv w (e q i) := by
    intro w
    induction w with
    | nil => exact fun q => Eventually.of_forall fun _ => rfl
    | cons n w ih =>
      intro q
      filter_upwards [ih (mvQ n q), hmv n q] with i h₁ h₂
      rw [run_cons, run_cons, h₁, h₂]
  have hlab (k : ℕ) {l : ℕ} (a : Fin (l + 2) → Q) :
      ∃ c : Label k, ∀ᶠ i in U, (F i).lab k (fun j => e (a j) i) = c :=
    Ultrafilter.eventually_exists_iff.1 (Eventually.of_forall fun i => ⟨_, rfl⟩)
  choose lab hlab using @hlab
  obtain ⟨μ, hμ⟩ := exists_tendsto_p he fun i => (F i).ord
  refine ⟨{
    mv := mvQ
    lab := fun k _ a => lab k a
    ord := μ
    acyclic := ?_
    index_inj := ?_
    lab_eq_zero := ?_
    err := ?_
    room := ?_ }, rfl, fun k l c a => ⟨?_, fun h => ?_⟩⟩
  · intro n w q h
    refine he _ _ ?_
    filter_upwards [hrun (n :: w) q, hmv n q] with i h₁ h₂
    rw [h₂]
    exact (F i).acyclic n w _ (by rw [← h₁, h])
  · intro n m q h hq
    obtain ⟨i, h₁, h₂, h₃⟩ := ((hmv n q).and ((hmv m q).and (hne hq))).exists
    exact (F i).index_inj n m _ (by rw [← h₁, ← h₂, h]) (by rwa [← h₁])
  · intro k l a ha
    obtain ⟨i, hi⟩ := (hlab k a).exists
    rw [← hi]
    exact (F i).lab_eq_zero k _ fun h => ha fun j j' hj => h (congrArg (e · i) hj)
  · -- stars of a constant index are stars, and otherwise the indices are unbounded
    intro k l a
    by_cases hs : ∃ j n, ∀ᶠ i in U, IsStar (F i).mv (e (a j) i) n (fun j => e (a j) i) ∧
        |(F i).ord.p (fun j => e (a j) i) - val ((F i).lab k fun j => e (a j) i)| ≤ tol n k
    · obtain ⟨j, n, h⟩ := hs
      refine .inr ⟨a j, n, hstar.2 (h.mono fun _ => And.left), ?_⟩
      refine le_of_tendsto ((hμ a).sub_const _).abs ?_
      filter_upwards [h, hlab k a] with i h₁ h₂
      rw [← h₂]
      exact h₁.2
    · refine .inl (ge_of_tendsto' (tendsto_tol k) fun N => ?_)
      refine le_of_tendsto ((hμ a).sub_const _).abs ?_
      have h : ∀ᶠ i in U, ∀ j, ∀ n ∈ Finset.range N,
          ¬ (IsStar (F i).mv (e (a j) i) n (fun j => e (a j) i) ∧
            |(F i).ord.p (fun j => e (a j) i) - val ((F i).lab k fun j => e (a j) i)| ≤ tol n k) :=
        eventually_all.2 fun j => (eventually_all_finset _).2 fun n _ =>
          Ultrafilter.eventually_not.2 fun h => hs ⟨j, n, h⟩
      filter_upwards [h, hlab k a] with i h₁ h₂
      rw [← h₂]
      rcases (F i).err k fun j => e (a j) i with h₃ | ⟨v, n, h₃, h₄⟩
      · exact h₃.trans (rad_le_tol N k)
      · obtain ⟨j, rfl⟩ := h₃.source
        refine h₄.trans (tol_antitone k (not_lt.1 fun hn => ?_))
        exact h₁ j n (Finset.mem_range.2 hn) ⟨h₃, h₄⟩
  · -- the limit of the random orders that give the room for the coordinates
    intro v N
    choose ν hν₁ hν₂ using fun i => (F i).room (e v i) N
    obtain ⟨ν', hν'⟩ := exists_tendsto_p he ν
    refine ⟨ν', fun {l} a ha => ?_, fun k hk n hn l a ha => ?_⟩
    · have h : ∀ᶠ i in U, ∀ j, e (a j) i ≠ e v i ∧ ∃ n ≤ N, (F i).mv n (e v i) = e (a j) i := by
        refine eventually_all.2 fun j => ?_
        obtain ⟨h₁, n, hn, h₂⟩ := ha j
        filter_upwards [hne h₁, hmv n v] with i h₃ h₄
        exact ⟨h₃, n, hn, h₄.symm.trans (congrArg (e · i) h₂)⟩
      refine le_of_tendsto ((hν' a).sub_const _).abs ?_
      filter_upwards [h, hlab (fine N) a] with i h₁ h₂
      rw [← h₂]
      exact hν₁ i _ h₁
    · refine le_of_tendsto ((hν' a).sub_const _).abs ?_
      filter_upwards [hstar.1 ha, hlab k a] with i h₁ h₂
      rw [← h₂]
      exact hν₂ i k hk n hn _ h₁
  · rintro rfl
    exact hlab k a
  · obtain ⟨i, h₁, h₂⟩ := (h.and (hlab k a)).exists
    exact h₂.symm.trans h₁

end P0091
