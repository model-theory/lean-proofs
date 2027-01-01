module

public import Formalized.Common.NSOP1.ForkingCalculus
import Formalized.Common.NSOP1.Transfer
import Formalized.Common.FiniteTrees
import Formalized.Common.Supersimple
import Mathlib.Data.Fintype.Pigeonhole

/-!
# A local rank for simple theories

Let `φᵢ(x; yᵢ)` be a finite family of formulas and let `k` be a number. For a set `X` of tuples the
local rank is at least `0` if `X` is not empty. It is at least `n + 1` if there are one formula
`φᵢ(x; yᵢ)` of the family and parameters `c₀, c₁, …` such that no tuple satisfies `k` of the
formulas `φᵢ(x; cⱼ)`, and such that the rank of `X ∩ φᵢ(M; cⱼ)` is at least `n` for every `j`.

In a simple theory the rank of the set of all tuples is finite, for every family and every `k`. If a
formula with parameters in `C` has a solution and forks over `C`, then for some family and some `k`
the rank of the set of its solutions is infinite. So in a simple theory no type over a set `C` forks
over `C`. This is the existence axiom.

* `FirstOrder.Language.LocalRankGE`: the local rank of a set of tuples is at least `n`.
* `FirstOrder.Language.LocalRankGE.mono`, `FirstOrder.Language.LocalRankGE.image`: the rank grows
  with the set, and it is invariant under automorphisms.
* `FirstOrder.Language.LocalRankGE.exists_inter`: if finitely many sets cover `X`, then the
  intersection of `X` with one of them has the same rank.
* `FirstOrder.Language.LocalRankGE.exists_single`: if the rank with respect to a finite family is at
  least `∑ mᵢ`, then for some `i` the rank with respect to `φᵢ` alone is at least `mᵢ`.
* `FirstOrder.Language.LocalRankGE.succ_of_conjOver`: if `X` is invariant over `C`, and conjugates
  of `d` over `C` show that `φᵢ(x; d)` divides over `C`, then the rank of `X` is larger than the
  rank of `X ∩ φᵢ(M; d)`.
* `FirstOrder.Language.Theory.IsSimple.exists_not_localRankGE`: in a model of a simple theory the
  rank of the set of all tuples is finite.
* `FirstOrder.Language.Theory.IsSimple.hasExistence`: every simple theory satisfies the existence
  axiom, that is, no type over a set `C` forks over `C`.

See B. Kim, *Forking in simple unstable theories*, J. London Math. Soc. 57 (1998), 257–267, and
B. Kim and A. Pillay, *Simple theories*, Ann. Pure Appl. Logic 88 (1997), 149–164.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂} {ι : Type u₂} {K : ι → Type u₃}
  {M : Type w} [L.Structure M]

/-- If no tuple satisfies `k` of the formulas `φ(x; c₀), φ(x; c₁), …`, then no tuple satisfies `k'`
of them, for every `k' ≥ k`. -/
theorem Formula.not_exists_of_card_le {φ : L.Formula (α ⊕ β)} {c : ℕ → β → M} {k k' : ℕ}
    (hk : k ≤ k')
    (h : ∀ s : Finset ℕ, s.card = k → ¬ ∃ a : α → M, ∀ j ∈ s, φ.Realize (Sum.elim a (c j)))
    (s : Finset ℕ) (hs : s.card = k') : ¬ ∃ a : α → M, ∀ j ∈ s, φ.Realize (Sum.elim a (c j)) := by
  rintro ⟨a, ha⟩
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (hk.trans hs.ge)
  exact h t ht ⟨a, fun j hj => ha j (hts hj)⟩

/-- The **local rank** of the set `X` of tuples with respect to the formulas `φᵢ(x; yᵢ)` and the
number `k` is at least `n`. It is at least `0` if `X` is not empty. It is at least `n + 1` if there
are `i` and `c₀, c₁, …` such that no tuple satisfies `k` of the formulas `φᵢ(x; cⱼ)` and such that
the rank of `X ∩ φᵢ(M; cⱼ)` is at least `n` for every `j`. -/
def LocalRankGE (φ : ∀ i, L.Formula (α ⊕ K i)) (k : ℕ) : ℕ → Set (α → M) → Prop
  | 0, X => X.Nonempty
  | n + 1, X => ∃ (i : ι) (c : ℕ → K i → M),
      (∀ s : Finset ℕ, s.card = k → ¬ ∃ a : α → M, ∀ j ∈ s, (φ i).Realize (Sum.elim a (c j))) ∧
      ∀ j, LocalRankGE φ k n {a ∈ X | (φ i).Realize (Sum.elim a (c j))}

section

variable {φ : ∀ i, L.Formula (α ⊕ K i)} {k n : ℕ} {X Y : Set (α → M)}

/-- The definition of the local rank for the numbers `n + 1`. -/
theorem localRankGE_succ_iff : LocalRankGE φ k (n + 1) X ↔ ∃ (i : ι) (c : ℕ → K i → M),
    (∀ s : Finset ℕ, s.card = k → ¬ ∃ a : α → M, ∀ j ∈ s, (φ i).Realize (Sum.elim a (c j))) ∧
      ∀ j, LocalRankGE φ k n {a ∈ X | (φ i).Realize (Sum.elim a (c j))} := Iff.rfl

namespace LocalRankGE

/-- The rank grows with the set. -/
theorem mono (h : LocalRankGE φ k n X) (hXY : X ⊆ Y) : LocalRankGE φ k n Y := by
  induction n generalizing X Y with
  | zero => exact Set.Nonempty.mono hXY h
  | succ n ih =>
    obtain ⟨i, c, hk, hc⟩ := localRankGE_succ_iff.1 h
    exact ⟨i, c, hk, fun j => ih (hc j) fun a ha => ⟨hXY ha.1, ha.2⟩⟩

/-- A set whose rank is at least `n` is not empty. -/
theorem nonempty (h : LocalRankGE φ k n X) : X.Nonempty := by
  induction n generalizing X with
  | zero => exact h
  | succ n ih =>
    obtain ⟨i, c, -, hc⟩ := localRankGE_succ_iff.1 h
    obtain ⟨a, ha⟩ := ih (hc 0)
    exact ⟨a, ha.1⟩

/-- If the rank is at least `n + 1`, then it is at least `n`. -/
theorem of_succ (h : LocalRankGE φ k (n + 1) X) : LocalRankGE φ k n X := by
  induction n generalizing X with
  | zero => exact h.nonempty
  | succ n ih =>
    obtain ⟨i, c, hk, hc⟩ := localRankGE_succ_iff.1 h
    exact ⟨i, c, hk, fun j => ih (hc j)⟩

/-- If the rank is at least `n`, then it is at least every smaller number. -/
theorem of_le {m : ℕ} (h : LocalRankGE φ k n X) (hm : m ≤ n) : LocalRankGE φ k m X := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih h.of_succ

/-- The rank is invariant under automorphisms. -/
theorem image (h : LocalRankGE φ k n X) (σ : M ≃[L] M) :
    LocalRankGE φ k n ((fun a => σ ∘ a) '' X) := by
  induction n generalizing X with
  | zero => exact Set.Nonempty.image _ h
  | succ n ih =>
    obtain ⟨i, c, hk, hc⟩ := localRankGE_succ_iff.1 h
    refine ⟨i, fun j => σ ∘ c j, fun s hs ⟨a, ha⟩ => hk s hs ⟨σ.symm ∘ a, fun j hj => ?_⟩,
      fun j => (ih (hc j)).mono ?_⟩
    · exact (Equiv.realize_sumElim_symm σ a (c j)).2 (ha j hj)
    · rintro _ ⟨a, ⟨ha, ha'⟩, rfl⟩
      refine ⟨⟨a, ha, rfl⟩, ?_⟩
      rwa [← Sum.comp_elim, StrongHomClass.realize_formula]

/-- If finitely many sets cover `X`, then the intersection of `X` with one of them has the same
rank as `X`. -/
theorem exists_inter {r : ℕ} {Y : Fin r → Set (α → M)} (h : LocalRankGE φ k n X)
    (hY : ∀ a ∈ X, ∃ l, a ∈ Y l) : ∃ l, LocalRankGE φ k n (X ∩ Y l) := by
  induction n generalizing X with
  | zero =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨l, hl⟩ := hY a ha
    exact ⟨l, a, ha, hl⟩
  | succ n ih =>
    obtain ⟨i, c, hk, hc⟩ := localRankGE_succ_iff.1 h
    choose l hl using fun j => ih (hc j) fun a ha => hY a ha.1
    -- the same set `Y l₀` belongs to infinitely many of the parameters
    obtain ⟨l₀, hl₀⟩ := Finite.exists_infinite_fiber l
    let g : ℕ ↪ l ⁻¹' {l₀} := Infinite.natEmbedding _
    refine ⟨l₀, i, fun j => c (g j), fun s hs ⟨a, ha⟩ =>
      hk (s.map (g.trans (.subtype _))) (by rwa [Finset.card_map]) ⟨a, fun j hj => ?_⟩, fun j => ?_⟩
    · obtain ⟨j', hj', rfl⟩ := Finset.mem_map.1 hj
      exact ha j' hj'
    · have hj := hl (g j)
      rw [show l (g j) = l₀ from (g j).2] at hj
      exact hj.mono fun a ha => ⟨⟨ha.1.1, ha.2⟩, ha.1.2⟩

/-- If the rank with respect to a finite family is at least the sum of numbers `mᵢ`, then for some
`i` the rank with respect to the formula `φᵢ` alone is at least `mᵢ`. -/
theorem exists_single [Fintype ι] [Nonempty ι] (m : ι → ℕ) (h : LocalRankGE φ k (∑ i, m i) X) :
    ∃ i, LocalRankGE (fun _ : Unit => φ i) k (m i) X := by
  classical
  induction hN : ∑ i, m i generalizing m X with
  | zero =>
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨i, ?_⟩
    rw [Finset.sum_eq_zero_iff.1 hN i (Finset.mem_univ i)]
    exact h.nonempty
  | succ N ih =>
    have hX := h.nonempty
    rw [hN] at h
    obtain ⟨i, c, hk, hc⟩ := localRankGE_succ_iff.1 h
    rcases Nat.eq_zero_or_eq_succ_pred (m i) with h₀ | hm
    · exact ⟨i, by rw [h₀]; exact hX⟩
    generalize (m i).pred = p at hm
    -- after the first step the number that belongs to `φᵢ` is smaller
    let m' := Function.update m i p
    have hm' : ∑ i', m' i' = N := by
      have h₁ := Finset.add_sum_erase Finset.univ m (Finset.mem_univ i)
      have h₂ := Finset.add_sum_erase Finset.univ m' (Finset.mem_univ i)
      have h₃ : ∑ i' ∈ Finset.univ.erase i, m' i' = ∑ i' ∈ Finset.univ.erase i, m i' :=
        Finset.sum_congr rfl fun i' h => Function.update_of_ne (Finset.ne_of_mem_erase h) _ _
      have h₄ : m' i = p := Function.update_self _ _ _
      omega
    choose f hf using fun j => ih m' (hm'.symm ▸ hc j) hm'
    by_cases hother : ∃ j, f j ≠ i
    · obtain ⟨j, hj⟩ := hother
      refine ⟨f j, ?_⟩
      have := hf j
      rw [show m' (f j) = m (f j) from Function.update_of_ne hj _ _] at this
      exact this.mono fun a ha => ha.1
    · push Not at hother
      refine ⟨i, ?_⟩
      rw [hm]
      refine ⟨(), c, hk, fun j => ?_⟩
      have := hf j
      rwa [hother j, show m' i = p from Function.update_self _ _ _] at this

/-- Let `X` be invariant under all automorphisms over `C`, and let `c₀, c₁, …` be conjugates of `d`
over `C` such that no tuple satisfies `k` of the formulas `φᵢ(x; cⱼ)`. Then the rank of `X` is
larger than the rank of `X ∩ φᵢ(M; d)`. -/
theorem succ_of_conjOver {C : Set M} {i : ι} {d : K i → M} {c : ℕ → K i → M}
    (hX : ∀ σ : M ≃[L] M, σ.Fixes C → ∀ a ∈ X, σ ∘ a ∈ X) (hc : ∀ j, L.ConjOver C d (c j))
    (hk : ∀ s : Finset ℕ, s.card = k →
      ¬ ∃ a : α → M, ∀ j ∈ s, (φ i).Realize (Sum.elim a (c j)))
    (h : LocalRankGE φ k n {a ∈ X | (φ i).Realize (Sum.elim a d)}) :
    LocalRankGE φ k (n + 1) X := by
  refine ⟨i, c, hk, fun j => ?_⟩
  obtain ⟨σ, hσ, hσd⟩ := hc j
  refine (h.image σ).mono ?_
  rintro _ ⟨a, ⟨ha, ha'⟩, rfl⟩
  refine ⟨hX σ hσ a ha, ?_⟩
  rwa [← hσd, ← Sum.comp_elim, StrongHomClass.realize_formula]

/-- If the rank with respect to one formula `φ` is at least `r`, then there is a tree of height `r`
for this formula: no tuple satisfies `k` of the formulas that belong to the children of one node,
and every path is satisfied by an element of `X`. -/
theorem exists_tree [Nonempty M] {φ : L.Formula (α ⊕ β)} {r : ℕ}
    (h : LocalRankGE (fun _ : Unit => φ) k r X) :
    ∃ b : List ℕ → β → M, (∀ s : List ℕ, s.length < r → ∀ I : Finset ℕ, I.card = k →
        ¬ ∃ a : α → M, ∀ i ∈ I, φ.Realize (Sum.elim a (b (s ++ [i])))) ∧
      ∀ s : List ℕ, s.length ≤ r → ∃ a ∈ X, ∀ t, t <+: s → t ≠ [] →
        φ.Realize (Sum.elim a (b t)) := by
  induction r generalizing X with
  | zero =>
    obtain ⟨a, ha⟩ := h
    refine ⟨fun _ _ => Classical.arbitrary M, fun s hs => absurd hs (Nat.not_lt_zero _),
      fun s hs => ⟨a, ha, fun t ht hne => ?_⟩⟩
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hs)] at ht
    exact absurd (List.prefix_nil.1 ht) hne
  | succ r ih =>
    -- a tree of height `r` for each of the parameters
    obtain ⟨-, c, hk, hc⟩ := localRankGE_succ_iff.1 h
    choose b hb hb' using fun i => ih (hc i)
    refine ⟨fun s => match s with
      | [] => fun _ => Classical.arbitrary M
      | [i] => c i
      | i :: j :: s => b i (j :: s), ?_, ?_⟩
    · rintro (_ | ⟨i, s⟩) hs I hI
      · exact hk I hI
      · have := hb i s (Nat.lt_of_succ_lt_succ hs) I hI
        rcases s with _ | ⟨j, s⟩
        exacts [this, this]
    · rintro (_ | ⟨i, s⟩) hs
      · obtain ⟨a, ha, -⟩ := hb' 0 [] (Nat.zero_le _)
        exact ⟨a, ha.1, fun t ht hne => absurd (List.prefix_nil.1 ht) hne⟩
      · obtain ⟨a, ha, ha'⟩ := hb' i s (Nat.le_of_succ_le_succ hs)
        refine ⟨a, ha.1, fun t ht hne => ?_⟩
        rcases t with _ | ⟨i', _ | ⟨j, t⟩⟩
        · exact absurd rfl hne
        · obtain rfl : i' = i := (List.cons_prefix_cons.1 ht).1
          exact ha.2
        · obtain ⟨rfl, ht'⟩ := List.cons_prefix_cons.1 ht
          exact ha' _ ht' (List.cons_ne_nil _ _)

end LocalRankGE

end

namespace Theory.IsSimple

variable {T : L.Theory}

/-- In a model of a simple theory the local rank of the set of all tuples with respect to one
formula is finite. Otherwise the formula has trees of every finite height, and by compactness it
has the tree property. -/
theorem exists_not_localRankGE_single (hT : T.IsSimple) [Nonempty M] [M ⊨ T] {n m : ℕ}
    (φ : L.Formula (Fin n ⊕ Fin m)) (k : ℕ) :
    ∃ r, ¬ LocalRankGE (fun _ : Unit => φ) k r (univ : Set (Fin n → M)) := by
  by_contra! h
  refine hT n m φ (Theory.hasTreeProperty_of_forall k fun r => ?_)
  obtain ⟨b, hb, hb'⟩ := (h r).exists_tree
  choose! a ha using hb'
  -- the tree and the tuples that satisfy its paths lie in a small elementary submodel
  obtain ⟨N, _, f, hf⟩ := exists_elementaryEmbedding_of_countable (L := L) M
    ((countable_range fun p : List ℕ × Fin m => b p.1 p.2).union
      (countable_range fun p : List ℕ × Fin n => a p.1 p.2))
  choose b' hb' using fun s j => hf (.inl ⟨(s, j), rfl⟩)
  choose a' ha' using fun s j => hf (.inr ⟨(s, j), rfl⟩)
  replace hb' (s : List ℕ) : f ∘ b' s = b s := funext (hb' s)
  replace ha' (s : List ℕ) : f ∘ a' s = a s := funext (ha' s)
  refine ⟨N, inferInstance, f.elementarilyEquivalent.nonempty_iff.2 inferInstance,
    f.elementarilyEquivalent.theory_model_iff.2 inferInstance, b', fun s hs I hI ⟨x, hx⟩ => ?_,
    fun s hs => ⟨a' s, fun t ht hne => ?_⟩⟩
  · refine hb s hs I hI ⟨f ∘ x, fun i hi => ?_⟩
    rw [← hb', ← Sum.comp_elim, f.map_formula]
    exact hx i hi
  · rw [← f.map_formula, Sum.comp_elim, ha', hb']
    exact (ha s hs).2 t ht hne

/-- In a model of a **simple** theory the local rank of the set of all tuples, with respect to a
finite family of formulas and a number `k`, is finite. -/
theorem exists_not_localRankGE (hT : T.IsSimple) [Nonempty M] [M ⊨ T] [Finite ι] {n : ℕ}
    {K : ι → ℕ} (φ : ∀ i, L.Formula (Fin n ⊕ Fin (K i))) (k : ℕ) :
    ∃ r, ¬ LocalRankGE φ k r (univ : Set (Fin n → M)) := by
  cases nonempty_fintype ι
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, fun ⟨i, _⟩ => hι.elim i⟩
  · choose r hr using fun i => hT.exists_not_localRankGE_single (M := M) (φ i) k
    exact ⟨∑ i, r i, fun h => (h.exists_single r).elim hr⟩

/-- **Existence.** In a monster model of a simple theory no type over a set `C` forks over `C`. -/
theorem forkIndep_empty (hT : T.IsSimple) [Nonempty M] [M ⊨ T] {κ : Cardinal.{w}}
    [BigMonster L κ M] [RegularUncountable κ] (C A : Set M) : L.ForkIndep C A ∅ := by
  intro n m φ a b _ hb hφ hf
  -- the formula `φ(x; b)` forks over the finite set of its parameters
  have hb : range b ⊆ C := range_subset_iff.2 fun i => by simpa using hb i
  obtain ⟨r, K, ψ, d, hd, hψ⟩ := forks_iff_exists_divides.1 (hf.mono hb)
  choose k c hc hk using fun l => Formula.divides_iff_exists_conjOver.1 (hd l)
  replace hk (l : Fin r) := Formula.not_exists_of_card_le (Finset.le_sup (Finset.mem_univ l)) (hk l)
  -- so the rank of the set of its solutions is infinite
  have key (N : ℕ) : LocalRankGE ψ (Finset.univ.sup k) N {x | φ.Realize (Sum.elim x b)} := by
    induction N with
    | zero => exact ⟨a, hφ⟩
    | succ N ih =>
      obtain ⟨l, hl⟩ := ih.exists_inter (Y := fun l => {x | (ψ l).Realize (Sum.elim x (d l))}) hψ
      refine .succ_of_conjOver (fun σ hσ x hx => ?_) (hc l) (hk l) hl
      rw [Equiv.fixes_range_iff] at hσ
      rw [mem_ofPred_eq, ← hσ, ← Sum.comp_elim, StrongHomClass.realize_formula]
      exact hx
  obtain ⟨N, hN⟩ := hT.exists_not_localRankGE (M := M) ψ (Finset.univ.sup k)
  exact hN ((key N).mono (subset_univ _))

/-- **Every simple theory satisfies the existence axiom**: in all its models, no type over a set `C`
forks over `C`. -/
theorem hasExistence (hT : T.IsSimple) : T.HasExistence := by
  intro M _ _ _ A m a hf
  obtain ⟨𝕄, _, f, κ, _, _, _, _⟩ :=
    exists_elementaryEmbedding_bigMonster.{u, v, max u v, 0} (L := L) M A (Fin 0)
  have : Nonempty 𝕄 := .map f inferInstance
  have : 𝕄 ⊨ T := f.elementarilyEquivalent.theory_model_iff.1 inferInstance
  have h := hT.forkIndep_empty (f '' A) (range (f ∘ a))
  rw [forkIndep_range_iff, union_empty] at h
  exact h ((typeForks_comp_iff f).2 hf)

end Theory.IsSimple

end FirstOrder.Language
