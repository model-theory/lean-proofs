module

public import Formalized.Common.Rounded.Extension
public import Formalized.P0091.Frame

/-!
# Frames with one more point

* `P0091.Frame.exists_addPoint`: conditions under which a frame can be extended by one point `none`
  with given arrows, a given random order and given labels. The random order and the labels of the
  old frame are not changed.
-/

@[expose] public section

namespace P0091

open Function Rounded

/-- **One new point.** Let `E` be a frame on `M`. We want to add a point `none` with an arrow of
index `n` to `b` whenever `t n = some b`. Every `b` occurs for at most one index `n` (`ht`). Let `μ`
be a random order on the larger set that extends the random order of `E`, and let `c` be labels that
extend the labels of `E`, such that tuples in which some point occurs twice have the label `0`
(`hc₀`). If the labels of the tuples that contain the new point have the errors that are allowed in
a frame, and if there is room at the new point, then this is a frame. -/
theorem Frame.exists_addPoint {M : Type*} (E : Frame M) (t : ℕ → Option M)
    (ht : ∀ n m b, t n = some b → t m = some b → n = m) (μ : RandomOrder (Option M))
    (hμ : ∀ {l : ℕ} (a : Fin (l + 2) → M), μ.p (some ∘ a) = E.ord.p a)
    (c : ∀ (k : ℕ) {l : ℕ}, (Fin (l + 2) → Option M) → Label k)
    (hc : ∀ (k : ℕ) {l : ℕ} (a : Fin (l + 2) → M), c k (some ∘ a) = E.lab k a)
    (hc₀ : ∀ (k : ℕ) {l : ℕ} (a : Fin (l + 2) → Option M), ¬ Injective a → c k a = 0)
    (err : ∀ (k : ℕ) {l : ℕ} (a : Fin (l + 2) → Option M), (∃ i, a i = none) →
      |μ.p a - val (c k a)| ≤ rad k ∨
        ∃ n, IsStar (addMove E.mv t) none n a ∧ |μ.p a - val (c k a)| ≤ tol n k)
    (room : ∀ N, Labelling.HasRoom ⟨addMove E.mv t, c⟩ none N) :
    ∃ E' : Frame (Option M), E'.mv = addMove E.mv t ∧ E'.ord = μ ∧
      ∀ (k : ℕ) {l : ℕ} (a : Fin (l + 2) → Option M), E'.lab k a = c k a := by
  -- a tuple without the new point comes from the old frame
  have old {l : ℕ} {a : Fin (l + 2) → Option M} (ha : ∀ i, a i ≠ none) :
      ∃ a' : Fin (l + 2) → M, a = some ∘ a' := by
    choose a' ha' using fun i => Option.ne_none_iff_exists'.1 (ha i)
    exact ⟨a', funext ha'⟩
  have hs : Injective (some : M → Option M) := Option.some_injective M
  refine ⟨{
    mv := addMove E.mv t
    lab := c
    ord := μ
    acyclic := E.acyclic.option fun _ _ => rfl
    index_inj := ?_
    lab_eq_zero := hc₀
    err := fun k _ a => ?_
    room := fun v N => ?_ }, rfl, rfl, fun _ _ _ => rfl⟩
  · rintro n m (_ | a) h hne
    · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hne
      exact ht n m b hb (h.symm.trans hb)
    · exact E.index_inj n m a (Option.some.inj h) fun e => hne (congrArg some e)
  · by_cases ha : ∃ i, a i = none
    · exact (err k a ha).imp id fun ⟨n, h⟩ => ⟨none, n, h⟩
    · obtain ⟨a, rfl⟩ := old (not_exists.1 ha)
      rw [hc, hμ]
      exact (E.err k a).imp id fun ⟨v, n, h, h'⟩ => ⟨some v, n, h.map hs fun _ _ => rfl, h'⟩
  · cases v with
    | none => exact room N
    | some m =>
      obtain ⟨ν, h₁, h₂⟩ := E.room m N
      have hν {l : ℕ} (a : Fin (l + 2) → M) :
          (ν.comap fun x : Option M => x.getD m).p (some ∘ a) = ν.p a :=
        ν.p_comap _ fun _ _ e => congrArg some e
      refine ⟨ν.comap fun x => x.getD m, fun a ha => ?_, fun k hk n hn _ a ha => ?_⟩
      · obtain ⟨a, rfl⟩ := old (a := a) fun i e => by
          obtain ⟨-, n, -, h⟩ := ha i
          rw [e] at h
          cases h
        dsimp only
        rw [hν, hc]
        refine h₁ a fun i => ⟨fun e => (ha i).1 (congrArg some e), ?_⟩
        obtain ⟨-, n, hn, h⟩ := ha i
        exact ⟨n, hn, Option.some.inj h⟩
      · obtain ⟨a, rfl⟩ := old (a := a) fun i e => by
          rcases ha.entry i with h | ⟨n, -, h⟩ <;> rw [e] at h <;> cases h
        dsimp only
        rw [hν, hc]
        obtain ⟨m', hm', ha'⟩ := ha.of_map hs fun _ _ => rfl
        obtain rfl := Option.some.inj hm'
        exact h₂ k hk n hn a ha'

end P0091
