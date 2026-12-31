module

public import Formalized.Common.Rounded.Frame
public import Formalized.P0091.Labels
public import Formalized.P0091.RandomOrder
import Mathlib.Analysis.Normed.Group.Real

/-!
# Frames: random orders with labels and arrows

A *labelling* on a set `M` consists of functions `mv n : M → M` for `n : ℕ` and of a label of every
precision `k` for every tuple of length at least two. There is an *arrow* of index `n` from `x` to
`mv n x` if `mv n x ≠ x`. This is the part of a structure that the first-order language sees.

A *frame* is a labelling together with a random order `ord` on `M` such that the label of precision
`k` of a tuple `a` is a rounded value of the probability `ord.p a` that `a` is increasing.
In general the error is at most `rad k`. But if the tuple is a *star*, that is, if it consists of a
point `v` and of ends of arrows from `v`, then the error may be a little larger, namely
`tol n k = rad k + rad (n + k + 1)`, where `n` is the largest index of these arrows.

If all errors in a star are as large as they are allowed to be, then a small perturbation of the
random order is not possible any more. So we require that there is always some *room*: for every
point `v` and for every stage `N` there is another random order that has a smaller error at the
stars with source `v` and with indices up to `N`, for the precisions up to `N`. Only finitely many
of these stars have no repeated entry, and the others have the label and the probability `0`. In the
extension of structures, a small convex combination with this random order corrects the errors.

* `P0091.Labelling`, `P0091.IsStar`, `P0091.Labelling.HasRoom`, `P0091.Frame`: the definitions.
* `P0091.Frame.abs_err_le`, `P0091.Frame.p_eq_of_lab_eq`: all errors are at most
  `3 / 2 * rad k`, and so the labels determine the probabilities.
* `P0091.Labelling.Embeds`, `P0091.Frame.comap`: embeddings and restrictions.
* `P0091.Frame.exists_relabel`: the labels of tuples that are not contained in stars may be changed
  together with the random order.
* `P0091.Frame.exists_ofLin`: every linear order gives a frame without arrows.
-/

@[expose] public noncomputable section

namespace P0091

open Function Rounded

/-! ### Definitions -/

/-- Functions `mv n` and labels of every precision for all tuples of length at least two. -/
structure Labelling (M : Type*) where
  /-- The functions. There is an *arrow* of index `n` from `x` to `mv n x` if `mv n x ≠ x`. -/
  mv : ℕ → M → M
  /-- The label of precision `k` of a tuple of length at least two. -/
  lab : ∀ (k : ℕ) {l : ℕ}, (Fin (l + 2) → M) → Label k

/-- The tuple `a` is a *star* of index `n` with the source `v`: its entries are `v` and ends of
arrows from `v`, and `n` is the largest index of these arrows. -/
structure IsStar {M : Type*} (mv : ℕ → M → M) (v : M) (n : ℕ) {l : ℕ} (a : Fin (l + 2) → M) :
    Prop where
  source : ∃ i, a i = v
  last : ∃ i, a i = mv n v
  ne : mv n v ≠ v
  entry : ∀ i, a i = v ∨ ∃ m ≤ n, mv m v = a i

/-- **There is room at the point `v` up to the stage `N`**: some random order `ν` realizes the
labels of all stars with the source `v` with an error that is smaller than the allowed error
`tol n k` by at least `gap N`, for all indices `n` and precisions `k` up to `N`. Moreover, `ν` is
very close to the labels of precision `fine N` for the tuples that consist only of ends of arrows
from `v` with indices up to `N`. -/
def Labelling.HasRoom {M : Type*} (A : Labelling M) (v : M) (N : ℕ) : Prop :=
  ∃ ν : RandomOrder M,
    (∀ {l : ℕ} (a : Fin (l + 2) → M), (∀ i, a i ≠ v ∧ ∃ n ≤ N, A.mv n v = a i) →
      |ν.p a - val (A.lab (fine N) a)| ≤ 2 * rad (fine N)) ∧
    ∀ k ≤ N, ∀ n ≤ N, ∀ {l : ℕ} (a : Fin (l + 2) → M), IsStar A.mv v n a →
      |ν.p a - val (A.lab k a)| ≤ tol n k - gap N

/-- A *frame* on `M`: a labelling together with a random order whose rounded probabilities are the
labels. -/
structure Frame (M : Type*) extends Labelling M where
  /-- The random order. -/
  ord : RandomOrder M
  /-- There is no directed cycle of arrows. -/
  acyclic : Acyclic mv
  /-- There is at most one arrow from `x` to `y`. -/
  index_inj : ∀ n m x, mv n x = mv m x → mv n x ≠ x → n = m
  /-- A tuple in which some point occurs twice has the label `0`. -/
  lab_eq_zero : ∀ (k : ℕ) {l : ℕ} (a : Fin (l + 2) → M), ¬ Injective a → lab k a = 0
  /-- The error of a label of precision `k` is at most `rad k`, or at most `tol n k` if the tuple is
  a star of index `n`. -/
  err : ∀ (k : ℕ) {l : ℕ} (a : Fin (l + 2) → M), |ord.p a - val (lab k a)| ≤ rad k ∨
    ∃ v n, IsStar mv v n a ∧ |ord.p a - val (lab k a)| ≤ tol n k
  /-- There is always some room for corrections. -/
  room : ∀ v N, toLabelling.HasRoom v N

variable {M M' M'' : Type*}

/-! ### Labels and probabilities -/

namespace Frame

/-- All errors in a frame are at most `3 / 2 * rad k`. -/
theorem abs_err_le (F : Frame M) (k : ℕ) {l : ℕ} (a : Fin (l + 2) → M) :
    |F.ord.p a - val (F.lab k a)| ≤ 3 / 2 * rad k := by
  rcases F.err k a with h | ⟨v, n, -, h⟩
  · linarith [rad_pos k]
  · exact h.trans (tol_le n k)

/-- The labels determine the probabilities. -/
theorem p_eq_of_lab_eq {F : Frame M} {F' : Frame M'} {l l' : ℕ} {a : Fin (l + 2) → M}
    {a' : Fin (l' + 2) → M'} (h : ∀ k, val (F.lab k a) = val (F'.lab k a')) :
    F.ord.p a = F'.ord.p a' :=
  eq_of_forall_norm_sub_le (C := 3 / 2) (a := fun k => val (F.lab k a)) (F.abs_err_le · a)
    fun k => by rw [h k]; exact F'.abs_err_le k a'

end Frame

/-! ### Embeddings and restrictions -/

/-- The map `i` embeds the labelling `A` into the labelling `B`: it is injective, and it respects
the functions and the labels. -/
structure Labelling.Embeds (A : Labelling M) (B : Labelling M') (i : M → M') : Prop where
  injective : Injective i
  mv : ∀ n x, i (A.mv n x) = B.mv n (i x)
  lab : ∀ (k : ℕ) {l : ℕ} (a : Fin (l + 2) → M), B.lab k (i ∘ a) = A.lab k a

theorem Labelling.Embeds.refl (A : Labelling M) : A.Embeds A id :=
  ⟨injective_id, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem Labelling.Embeds.trans {A : Labelling M} {B : Labelling M'} {C : Labelling M''}
    {i : M → M'} {j : M' → M''} (hj : B.Embeds C j) (hi : A.Embeds B i) : A.Embeds C (j ∘ i) where
  injective := hj.injective.comp hi.injective
  mv n x := by rw [comp_apply, hi.mv, hj.mv, comp_apply]
  lab k _ a := (hj.lab k (i ∘ a)).trans (hi.lab k a)

/-- Injective maps that respect the functions map stars to stars. -/
theorem IsStar.map {mv : ℕ → M → M} {mv' : ℕ → M' → M'} {f : M → M'} (hf : Injective f)
    (h : ∀ n x, f (mv n x) = mv' n (f x)) {v : M} {n l : ℕ} {a : Fin (l + 2) → M}
    (ha : IsStar mv v n a) : IsStar mv' (f v) n (f ∘ a) where
  source := ha.source.imp fun _ hi => congrArg f hi
  last := ha.last.imp fun _ hi => (congrArg f hi).trans (h n v)
  ne e := ha.ne (hf ((h n v).trans e))
  entry i := (ha.entry i).imp (congrArg f) fun ⟨m, hm, e⟩ =>
    ⟨m, hm, (h m v).symm.trans (congrArg f e)⟩

/-- Injective maps that respect the functions reflect stars. The source of the star is in the image,
because it is an entry of the tuple. -/
theorem IsStar.of_map {mv : ℕ → M → M} {mv' : ℕ → M' → M'} {f : M → M'} (hf : Injective f)
    (h : ∀ n x, f (mv n x) = mv' n (f x)) {v' : M'} {n l : ℕ} {a : Fin (l + 2) → M}
    (ha : IsStar mv' v' n (f ∘ a)) : ∃ v, f v = v' ∧ IsStar mv v n a := by
  obtain ⟨i, hi⟩ := ha.source
  refine ⟨a i, hi, ⟨⟨i, rfl⟩, ?_, fun e => ha.ne ?_, fun j => ?_⟩⟩
  · exact ha.last.imp fun j hj => hf (by rw [h, ← comp_apply (f := f) (g := a), hj, ← hi]; rfl)
  · rw [← hi, comp_apply, ← h, e]
  · refine (ha.entry j).imp (fun e => hf (e.trans hi.symm)) fun ⟨m, hm, e⟩ => ⟨m, hm, hf ?_⟩
    rw [h, show f (a i) = v' from hi, e]
    rfl

namespace Frame

/-- The restriction of a frame along an injective map that respects the functions. -/
def comap (F : Frame M) (f : M' → M) (hf : Injective f) (mv' : ℕ → M' → M')
    (h : ∀ n x, f (mv' n x) = F.mv n (f x)) : Frame M' where
  mv := mv'
  lab k _ a := F.lab k (f ∘ a)
  ord := F.ord.comap f
  acyclic := F.acyclic.of_map f h fun n x e => hf ((h n x).trans e)
  index_inj n m x e hx := F.index_inj n m (f x) (by rw [← h, ← h, e]) fun e' =>
    hx (hf ((h n x).trans e'))
  lab_eq_zero k _ a ha := F.lab_eq_zero k _ fun h' => ha h'.of_comp
  err k _ a := by
    rw [F.ord.p_comap f fun i j e => hf e]
    refine (F.err k (f ∘ a)).imp id fun ⟨v, n, hs, he⟩ => ?_
    obtain ⟨v, -, hs⟩ := hs.of_map hf h
    exact ⟨v, n, hs, he⟩
  room v N := by
    obtain ⟨ν, h₁, h₂⟩ := F.room (f v) N
    refine ⟨ν.comap f, fun a ha => ?_, fun k hk n hn _ a ha => ?_⟩
    · rw [ν.p_comap f fun i j e => hf e]
      refine h₁ (f ∘ a) fun i => ⟨fun e => (ha i).1 (hf e), ?_⟩
      obtain ⟨n, hn, e⟩ := (ha i).2
      exact ⟨n, hn, (h n v).symm.trans (congrArg f e)⟩
    · rw [ν.p_comap f fun i j e => hf e]
      exact h₂ k hk n hn (f ∘ a) (ha.map hf h)

/-! ### Changing the labels -/

/-- **Relabelling.** We replace the random order of a frame by `μ`, and its labels by `c`. This is
possible if every tuple either keeps its labels and its probability, or satisfies the following: the
new labels are rounded values of the new probability with the smaller error `rad k`, and the tuple
is not contained in the set that consists of a point and of all ends of arrows from this point.
Moreover, tuples in which some point occurs twice must get the label `0` (`hc`). -/
theorem exists_relabel (F : Frame M) (μ : RandomOrder M)
    (c : ∀ (k : ℕ) {l : ℕ}, (Fin (l + 2) → M) → Label k)
    (hc : ∀ (k : ℕ) {l : ℕ} (a : Fin (l + 2) → M), ¬ Injective a → c k a = 0)
    (h : ∀ (k : ℕ) {l : ℕ} (a : Fin (l + 2) → M),
      c k a = F.lab k a ∧ μ.p a = F.ord.p a ∨
        |μ.p a - val (c k a)| ≤ rad k ∧ ¬ ∃ v, ∀ i, a i = v ∨ ∃ n, F.mv n v = a i) :
    ∃ F' : Frame M, F'.mv = F.mv ∧ (∀ (k : ℕ) {l : ℕ} (a : Fin (l + 2) → M), F'.lab k a = c k a) ∧
      F'.ord = μ := by
  refine ⟨{
    mv := F.mv
    lab := c
    ord := μ
    acyclic := F.acyclic
    index_inj := F.index_inj
    lab_eq_zero := hc
    err := fun k _ a => ?_
    room := fun v N => ?_ }, rfl, fun _ _ _ => rfl, rfl⟩
  · rcases h k a with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
    · rw [h₁, h₂]
      exact F.err k a
    · exact .inl h₁
  · obtain ⟨ν, h₁, h₂⟩ := F.room v N
    refine ⟨ν, fun a ha => ?_, fun k hk n hn _ a ha => ?_⟩
    · rcases h (fine N) a with ⟨h₃, -⟩ | ⟨-, h₃⟩
      · dsimp only
        rw [h₃]
        exact h₁ a ha
      · exact (h₃ ⟨v, fun i => .inr ((ha i).2.imp fun _ => And.right)⟩).elim
    · rcases h k a with ⟨h₃, -⟩ | ⟨-, h₃⟩
      · dsimp only
        rw [h₃]
        exact h₂ k hk n hn a ha
      · exact (h₃ ⟨v, fun i => (ha.entry i).imp id fun ⟨m, _, e⟩ => ⟨m, e⟩⟩).elim

/-! ### Linear orders as frames -/

/-- **Every linear order gives a frame without arrows.** The label of a tuple stands for `1` if the
tuple is increasing, and it is `0` otherwise. -/
theorem exists_ofLin (r : Lin M) : ∃ F : Frame M, (∀ n x, F.mv n x = x) ∧
    ∀ (k : ℕ) {l : ℕ} (a : Fin (l + 2) → M), (r.Chain a → F.lab k a = Fin.last _) ∧
      (¬ r.Chain a → F.lab k a = 0) := by
  classical
  refine ⟨{
    mv := fun _ x => x
    lab := fun k _ a => if r.Chain a then Fin.last _ else 0
    ord := FinProb.dirac r
    acyclic := fun _ _ _ _ => rfl
    index_inj := fun _ _ _ _ h => (h rfl).elim
    lab_eq_zero := fun k _ a ha => ite_eq_right fun h => ha h.injective
    err := fun k _ a => .inl ?_
    room := fun v N => ⟨FinProb.dirac r, fun a ha => ?_, fun _ _ _ _ _ _ ha => (ha.ne rfl).elim⟩ },
    fun _ _ => rfl, fun k _ a => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩⟩
  · rw [RandomOrder.p, FinProb.dirac_apply]
    by_cases h : r.Chain a
    · simpa [h] using (rad_pos k).le
    · simpa [h] using (rad_pos k).le
  · obtain ⟨h, _, _, h'⟩ := ha 0
    exact (h h'.symm).elim

/-- There is a frame on every set. -/
theorem nonempty (M : Type*) : Nonempty (Frame M) := by
  let r : Lin M :=
    { lt := WellOrderingRel
      irrefl := irrefl_of WellOrderingRel
      trans := fun _ _ _ => trans_of WellOrderingRel
      total := fun x y h =>
        (trichotomous_of WellOrderingRel x y).imp id fun h' => h'.resolve_left h }
  exact (exists_ofLin r).nonempty

end Frame

end P0091
