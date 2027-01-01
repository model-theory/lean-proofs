module

public import Formalized.P0009.Mirror
import Mathlib.Data.Fintype.Powerset
import TauCeti.Combinatorics.Ramsey.Simultaneous

/-!
# Blocks of nodes in the binary tree

The nodes of the binary tree are the finite sequences of zeros and ones. Let `F C S` be a relation
between sets `C` and `S` of nodes. A *cut* of a chain `h 0, h 1, …, h (n - 1)` of nodes is a number
`i < n` such that `F` holds for `{h 0, …, h i}` and `{h (i + 1), …, h (n - 1)}`. Suppose that every
chain of length `n` has a cut. Then for every `k` there are a number `i < n` and a sequence of `k`
blocks. A block consists of a node `m q`, of nodes `c q 0, …, c q i`, and of nodes
`r q (i + 1), …, r q (n - 1)`, and the following is true for all `q < q'`:
* the nodes `c q' t` lie above `m q`;
* the nodes `r q l` are not comparable with `m q'`;
* the relation `F` holds for the nodes `c q t` of the block `q` and the nodes `r q' l` of the block
  `q'`.

* `P0009.exists_blocks`: this statement.

For the proof we take a long chain with copies as in `Formalized.P0009.Mirror`. By Ramsey's theorem
it has a long subsequence of which all subsequences of length `n` have the same cuts. Let `i` be one
of them. We divide the subsequence into blocks of length `n`. The node `m q` is the first node of
its block, the nodes `c q t` belong to the block, and the nodes `r q l` are copies.
-/

@[expose] public section

open Set

namespace P0009

/-- **Blocks.** Let `F` be a relation between sets of nodes such that every chain of `n` nodes has a
cut. Then for every `k` there are a number `i < n` and `k` blocks, each with a node `m q`, nodes
`c q t` for `t ≤ i`, and nodes `r q l` for `i < l < n`, such that, for `q < q' < k`, the nodes
`c q' t` lie above `m q`, the nodes `r q l` and `m q'` are not comparable, and `F` holds for the
nodes `c q t` and the nodes `r q' l`. -/
theorem exists_blocks (F : Set (List Bool) → Set (List Bool) → Prop) (n : ℕ)
    (hF : ∀ h : ℕ → List Bool, (∀ i j, i ≤ j → h i <+: h j) →
      ∃ i < n, F (h '' Iic i) (h '' Ioo i n)) (k : ℕ) :
    ∃ i < n, ∃ (m : ℕ → List Bool) (c r : ℕ → ℕ → List Bool), ∀ q q', q < q' → q' < k →
      (∀ t ≤ i, m q <+: c q' t) ∧ (∀ l ∈ Ioo i n, ¬ r q l <+: m q' ∧ ¬ m q' <+: r q l) ∧
        F (c q '' Iic i) (r q' '' Ioo i n) := by
  -- a long chain with copies, and a homogeneous subsequence `a 0, a 1, …, a (n * (k + 1) - 1)`
  obtain ⟨N, -, hN⟩ := Fin.exists_orderEmbedding_simultaneous_ramsey n (n * (k + 1))
    fun j => Set (Fin j)
  obtain ⟨h, r, -, hmono, hinc, hmirror⟩ := exists_chain F N ∅ finite_empty []
  obtain ⟨e, he⟩ := hN fun j s => {i | F (h '' ((fun x => (s x : ℕ)) '' Iic i))
    (h '' ((fun x => (s x : ℕ)) '' Ioi i))}
  let a : ℕ → ℕ := fun x => if hx : x < n * (k + 1) then e ⟨x, hx⟩ else N + x
  have ha' (x : ℕ) (hx : x < n * (k + 1)) : a x = e ⟨x, hx⟩ := dite_eq_left hx
  have haN (x : ℕ) (hx : x < n * (k + 1)) : a x < N := ha' x hx ▸ (e ⟨x, hx⟩).2
  have ha : StrictMono a := by
    intro x y hxy
    by_cases hy : y < n * (k + 1)
    · rw [ha' x (hxy.trans hy), ha' y hy]
      exact e.strictMono hxy
    · have hy' : a y = N + y := dite_eq_right hy
      by_cases hx : x < n * (k + 1)
      · have := haN x hx
        omega
      · have hx' : a x = N + x := dite_eq_right hx
        omega
  -- all subsequences of length `n` of the homogeneous subsequence have the same cuts
  have key {f g : ℕ → ℕ} (hf : StrictMono f) (hg : StrictMono g) (hf' : ∀ x < n, f x < n * (k + 1))
      (hg' : ∀ x < n, g x < n * (k + 1)) {i : ℕ} (hi : i < n)
      (H : F (h '' ((a ∘ f) '' Iic i)) (h '' ((a ∘ f) '' Ioo i n))) :
      F (h '' ((a ∘ g) '' Iic i)) (h '' ((a ∘ g) '' Ioo i n)) := by
    let s {f : ℕ → ℕ} (hf : StrictMono f) (hf' : ∀ x < n, f x < n * (k + 1)) :
        Fin n ↪o Fin (n * (k + 1)) :=
      OrderEmbedding.ofStrictMono (fun x => ⟨f x, hf' x x.2⟩) fun x y hxy => hf hxy
    have hs {f : ℕ → ℕ} (hf : StrictMono f) (hf' : ∀ x < n, f x < n * (k + 1)) (x : Fin n) :
        (((s hf hf').trans e) x : ℕ) = a (f x) := (ha' _ (hf' x x.2)).symm
    have h₁ {f : ℕ → ℕ} (hf : StrictMono f) (hf' : ∀ x < n, f x < n * (k + 1)) :
        (fun x : Fin n => (((s hf hf').trans e) x : ℕ)) '' Iic ⟨i, hi⟩ = (a ∘ f) '' Iic i := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, (hs hf hf' x).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, lt_of_le_of_lt hx hi⟩, hx, hs hf hf' _⟩
    have h₂ {f : ℕ → ℕ} (hf : StrictMono f) (hf' : ∀ x < n, f x < n * (k + 1)) :
        (fun x : Fin n => (((s hf hf').trans e) x : ℕ)) '' Ioi ⟨i, hi⟩ = (a ∘ f) '' Ioo i n := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, ⟨hx, x.2⟩, (hs hf hf' x).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx.2⟩, hx.1, hs hf hf' _⟩
    have := Set.ext_iff.1 (he n le_rfl (s hf hf') (s hg hg')) ⟨i, hi⟩
    simp only [mem_ofPred_eq, h₁, h₂] at this
    exact this.1 H
  -- the chain `h (a 0), h (a 1), …` has a cut `i`
  have hk (x : ℕ) (hx : x < n) : x < n * (k + 1) :=
    hx.trans_le (Nat.le_mul_of_pos_right n k.succ_pos)
  obtain ⟨i, hi, hFi⟩ := hF (h ∘ a) fun x y hxy => hmono _ _ (ha.monotone hxy)
  rw [image_comp, image_comp] at hFi
  refine ⟨i, hi, fun q => h (a (n * q)), fun q t => h (a (n * q + t)),
    fun q l => r (a (n * q)) (a (n * q + l)), fun q q' hq hq' => ?_⟩
  have hqq' : n * q + n ≤ n * q' := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hq)
  have hqk : n * q' + n ≤ n * (k + 1) := Nat.mul_le_mul_left n (Nat.succ_le_succ hq'.le)
  refine ⟨fun t _ => hmono _ _ (ha.monotone (by omega)), fun l hl => ?_, ?_⟩
  · have hl : i < l ∧ l < n := hl
    exact hinc _ _ ⟨ha (by omega), (haN _ (by omega)).le⟩ _ ⟨ha (by omega), (haN _ (by omega)).le⟩
  · -- the chain that consists of the first nodes of block `q` and the last nodes of block `q'`
    let g (x : ℕ) : ℕ := if x ≤ i then n * q + x else n * q' + x
    have hg : StrictMono g := fun x y hxy => by
      simp only [g]
      split_ifs <;> omega
    have hg' (x : ℕ) (hx : x < n) : g x < n * (k + 1) := by
      simp only [g]
      split_ifs <;> omega
    have hgi := key strictMono_id hg hk hg' hi hFi
    have e₁ : (a ∘ g) '' Iic i = (fun t => a (n * q + t)) '' Iic i :=
      image_congr fun x hx => congrArg a (ite_eq_left hx)
    have e₂ : (a ∘ g) '' Ioo i n = (fun l => a (n * q' + l)) '' Ioo i n :=
      image_congr fun x hx => congrArg a (ite_eq_right (not_le_of_gt hx.1))
    rw [e₁, e₂, hmirror (a (n * q')) _ ?_ _ ?_, image_image, image_image] at hgi
    · exact hgi
    · refine subset_union_of_subset_right (image_mono ?_) _
      rintro _ ⟨t, ht, rfl⟩
      have ht : t ≤ i := ht
      exact ha.monotone (by omega)
    · rintro _ ⟨l, hl, rfl⟩
      have hl : i < l ∧ l < n := hl
      exact ⟨ha (by omega), (haN _ (by omega)).le⟩

end P0009
