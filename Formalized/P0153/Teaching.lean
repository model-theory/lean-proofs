module

public import Mathlib.Data.Fintype.Pi
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Minimal

/-!
# A member of a family of sets that is determined by few of its values

Let `F` be a nonempty finite family of subsets of a nonempty set `Y`. A subset is given by its
characteristic function `Y → Bool`. The main result `P0153.exists_teaching` says: if no `x` points
of `Y` are shattered by `F`, then there is a member `c` of `F` with a *teaching sequence* whose
length depends only on `x`. This is a sequence of points of `Y` such that `c` is the only member of
`F` with the same values as `c` on these points. In other words, the recursive teaching dimension
is bounded in terms of the VC-dimension.

This theorem and its proof are due to X. Chen, Y. Cheng and B. Tang, *On the recursive teaching
dimension of VC classes*, Advances in Neural Information Processing Systems 29 (2016), 2164–2171;
see also S. Eshel and I. Kaplan, *On uniform definability of types over finite sets for NIP
formulas*, J. Math. Log. 21 (2021), no. 3, 2150015, Remark 12. The length that the proof gives is
exponential in `x`. Much shorter sequences exist (L. Hu, R. Wu, T. Li and L. Wang, *Quadratic upper
bound for recursive teaching dimension of finite VC classes*, Proceedings of Machine Learning
Research 65 (2017), 1147–1156), but this is not needed here.

The proof is an induction on `x`. Suppose that no `x + 1` points are shattered by `F`. Take a
sequence `s` of `2 ^ x * (x - 1) + 1` points and a member `c` of `F` such that the number of the
members of `F` that agree with `c` on `s` is as small as possible. These members shatter no `x`
points (`P0153.exists_restriction`), so by induction one of them has a teaching sequence `t` in the
family of these members. Then `t` and `s` together form a teaching sequence for it in `F`.
-/

@[expose] public section

universe u

namespace P0153

/-- All `2 ^ x` patterns occur on the points `a` in the family `F`. In other words, the points `a`
are shattered by `F`. -/
def AllPatterns {Y : Type*} {x : ℕ} (F : Finset (Y → Bool)) (a : Fin x → Y) : Prop :=
  ∀ p : Fin x → Bool, ∃ c ∈ F, c ∘ a = p

open Finset in
/-- If no `x + 1` points are shattered by `F`, then there are a member `c` of `F` and a sequence `s`
of bounded length such that no `x` points are shattered by the members of `F` that agree with `c` on
`s`.

We choose `c` and `s` such that the number of these members is as small as possible. Suppose that
they shatter the points `a`, and let `g p` be one of them with the pattern `p` on `a`. For every
`i`, some pattern does not occur in `F` on the `x + 1` points `a, s i`. So there is a pattern `P i`
on `a` such that all members of `F` with this pattern have the same value at `s i`. This is the
value of `c`, because `g (P i)` is one of these members. By the choice of the length of `s` there is
a pattern `p` with `P i = p` for `x` different indices `i`. We replace the points `s i` for these
`i` by the points `a`. The members of `F` that agree with `g p` on the new sequence agree with `c`
on `s`, and `g q` for `q ≠ p` is not among them. So there are fewer of them, a contradiction. -/
theorem exists_restriction {Y : Type*} [Nonempty Y] {x : ℕ} (hx : 0 < x) {F : Finset (Y → Bool)}
    (hF : F.Nonempty) (h : ∀ a : Fin (x + 1) → Y, ¬ AllPatterns F a) :
    ∃ c ∈ F, ∃ s : Fin (2 ^ x * (x - 1) + 1) → Y, ∀ a : Fin x → Y, ∃ p : Fin x → Bool,
      ∀ c' ∈ F, c' ∘ s = c ∘ s → c' ∘ a ≠ p := by
  classical
  let N (q : (Fin (2 ^ x * (x - 1) + 1) → Y) × (Y → Bool)) : Finset (Y → Bool) :=
    {c' ∈ F | c' ∘ q.1 = q.2 ∘ q.1}
  obtain ⟨⟨s, c⟩, hc, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun q : (Fin (2 ^ x * (x - 1) + 1) → Y) × (Y → Bool) => q.2 ∈ F) (fun q => #(N q))
    ⟨(fun _ => Classical.arbitrary Y, hF.choose), hF.choose_spec⟩
  refine ⟨c, hc, s, ?_⟩
  by_contra! hcon
  obtain ⟨a, ha⟩ := hcon
  choose g hgF hgs hga using ha
  have hP (i) : ∃ p : Fin x → Bool, ∀ c' ∈ F, c' ∘ a = p → c' (s i) = c (s i) := by
    have hi := h (Fin.snoc a (s i))
    unfold AllPatterns at hi
    push Not at hi
    obtain ⟨p, hp⟩ := hi
    have hp' (c') (hc' : c' ∈ F) (hc'a : c' ∘ a = Fin.init p) : c' (s i) ≠ p (Fin.last x) :=
      fun hlast => hp c' hc' (by rw [Fin.comp_snoc, hc'a, hlast, Fin.snoc_init_self])
    refine ⟨Fin.init p, fun c' hc' hc'a => ?_⟩
    have h₁ := hp' c' hc' hc'a
    have h₂ := hp' _ (hgF (Fin.init p)) (hga _)
    rw [show g (Fin.init p) (s i) = c (s i) from congrFun (hgs (Fin.init p)) i] at h₂
    rw [Bool.eq_not_of_ne h₁, Bool.eq_not_of_ne h₂]
  choose P hP using hP
  obtain ⟨p, hp⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (n := x - 1) P (by simp)
  obtain ⟨e, he⟩ : ∃ e : Fin x ↪ Fin (2 ^ x * (x - 1) + 1), ∀ j, P (e j) = p := by
    obtain ⟨f⟩ : Nonempty (Fin x ↪ {i // P i = p}) := by
      refine Function.Embedding.nonempty_of_card_le ?_
      rw [Fintype.card_fin, Fintype.card_subtype]
      omega
    exact ⟨f.trans (Function.Embedding.subtype _), fun j => (f j).2⟩
  -- the new sequence
  let s' := Function.extend e a s
  have hs'₁ (j) : s' (e j) = a j := e.injective.extend_apply _ _ _
  have hs'₂ (i) (hi : ¬ ∃ j, e j = i) : s' i = s i := Function.extend_apply' _ _ _ hi
  have ha' {c'} (hc' : c' ∘ s' = g p ∘ s') : c' ∘ a = p := by
    rw [← hga p]
    ext j : 1
    simpa [hs'₁] using congrFun hc' (e j)
  have hlt : #(N (s', g p)) < #(N (s, c)) := by
    refine card_lt_card ((ssubset_iff_of_subset fun c' hc' => ?_).2 ?_)
    · obtain ⟨hc'F, hc's⟩ := mem_filter.1 hc'
      refine mem_filter.2 ⟨hc'F, funext fun i => ?_⟩
      by_cases hi : ∃ j, e j = i
      · obtain ⟨j, rfl⟩ := hi
        exact hP _ c' hc'F ((ha' hc's).trans (he j).symm)
      · have := congrFun hc's i
        simp only [Function.comp_apply, hs'₂ i hi] at this
        exact this.trans (congrFun (hgs p) i)
    · refine ⟨g fun j => !p j, mem_filter.2 ⟨hgF _, hgs _⟩, fun hmem => ?_⟩
      have := congrFun ((hga _).symm.trans (ha' (mem_filter.1 hmem).2)) ⟨0, hx⟩
      simp at this
  exact hlt.not_ge (hmin (hgF p) hlt.le)

/-- **Teaching sequences.** For every `x > 0` there is a number `K` such that the following holds
for every nonempty finite family `F` of subsets of a nonempty set `Y`. If no `x` points are
shattered by `F`, then there are a member `c` of `F` and a sequence `t` of `K` points of `Y` such
that `c` is the only member of `F` that agrees with `c` on `t`. -/
theorem exists_teaching (x : ℕ) (hx : 0 < x) : ∃ K : ℕ, ∀ {Y : Type u} [Nonempty Y]
    (F : Finset (Y → Bool)), F.Nonempty → (∀ a : Fin x → Y, ¬ AllPatterns F a) →
      ∃ c ∈ F, ∃ t : Fin K → Y, ∀ c' ∈ F, c' ∘ t = c ∘ t → c' = c := by
  classical
  induction x, hx using Nat.le_induction with
  | base =>
    -- no point is shattered, so that `F` has only one member
    refine ⟨0, fun {Y} _ F ⟨c, hc⟩ h => ⟨c, hc, Fin.elim0, fun c' hc' _ => funext fun y => ?_⟩⟩
    by_contra hne
    refine h (fun _ => y) fun p => ?_
    by_cases hp : p 0 = c y
    · exact ⟨c, hc, funext fun i => by rw [Subsingleton.elim i 0, hp]; rfl⟩
    · refine ⟨c', hc', funext fun i => ?_⟩
      rw [Subsingleton.elim i 0, Bool.eq_not_of_ne hp]
      exact Bool.eq_not_of_ne hne
  | succ x hx ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨K + (2 ^ x * (x - 1) + 1), fun {Y} _ F hF h => ?_⟩
    obtain ⟨c, hc, s, hs⟩ := exists_restriction hx hF h
    obtain ⟨c₁, hc₁, t, ht⟩ := hK (F.filter fun c' => c' ∘ s = c ∘ s)
      ⟨c, Finset.mem_filter.2 ⟨hc, rfl⟩⟩ fun a ha => by
        obtain ⟨p, hp⟩ := hs a
        obtain ⟨c', hc', hc'a⟩ := ha p
        exact hp c' (Finset.mem_filter.1 hc').1 (Finset.mem_filter.1 hc').2 hc'a
    obtain ⟨hc₁F, hc₁s⟩ := Finset.mem_filter.1 hc₁
    refine ⟨c₁, hc₁F, Fin.append t s, fun c' hc' hc't => ?_⟩
    have h₁ : c' ∘ t = c₁ ∘ t := funext fun i => by
      simpa using congrFun hc't (Fin.castAdd _ i)
    have h₂ : c' ∘ s = c₁ ∘ s := funext fun i => by
      simpa using congrFun hc't (Fin.natAdd _ i)
    exact ht c' (Finset.mem_filter.2 ⟨hc', h₂.trans hc₁s⟩) h₁

end P0153
