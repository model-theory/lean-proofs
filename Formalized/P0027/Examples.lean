module

public import Formalized.P0027.Family
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# P0027: examples and degenerate cases

This file contains some facts on the notions of `Formalized.P0027.Defs`. They show that the
definitions agree with the usual ones, and that the theorem in `Formalized.P0027.Family` is not true
for a trivial reason. They are not used in the proof.

* An arithmetically closed family is a Boolean algebra of sets that contains all finite sets
  (`P0027.ArithClosed.compl_mem`, `P0027.ArithClosed.inter_mem`, `P0027.ArithClosed.mem_of_finite`).
* `P0027.ArithClosed.graph_mem_iff`: for the question whether a function `h` belongs to an
  arithmetically closed family, it makes no difference whether the pairs `(n, h n)` are coded by
  Cantor's pairing function, as in Lean, or by the numbers `2 ^ n * 3 ^ (h n)`, as in the paper.
* `P0027.isUltrafilterOn_iff`: if `S` is arithmetically closed, then the ultrafilters on `S` in the
  sense of `P0027.IsUltrafilterOn` are the restrictions to `S` of the ultrafilters on `ℕ` that
  contain no finite set. In particular, there is always one (`P0027.exists_isUltrafilterOn`). If `S`
  is the family of all sets, then we get the ultrafilters on `ℕ` that are not principal
  (`P0027.isUltrafilterOn_univ_iff`).
* `P0027.exists_isMinimalOn`: there is a minimal ultrafilter on every *countable* arithmetically
  closed family. This fact is well known. So the condition of minimality can be satisfied, and a
  family without minimal ultrafilters has to be uncountable
  (`P0027.uncountable_of_forall_not_isMinimalOn`).
-/

@[expose] public section

open Set Filter

namespace P0027

variable {S : Set (Set ℕ)}

/-! ### Arithmetically closed families are Boolean algebras -/

theorem ArithClosed.compl_mem (hS : ArithClosed S) {A : Set ℕ} (hA : A ∈ S) : Aᶜ ∈ S :=
  hS.primrecClosed.compl A hA

theorem ArithClosed.inter_mem (hS : ArithClosed S) {A B : Set ℕ} (hA : A ∈ S) (hB : B ∈ S) :
    A ∩ B ∈ S :=
  hS.primrecClosed.inter A hA B hB

theorem ArithClosed.union_mem (hS : ArithClosed S) {A B : Set ℕ} (hA : A ∈ S) (hB : B ∈ S) :
    A ∪ B ∈ S := by
  rw [← compl_compl (A ∪ B), compl_union]
  exact hS.compl_mem (hS.inter_mem (hS.compl_mem hA) (hS.compl_mem hB))

theorem ArithClosed.mem_of_finite (hS : ArithClosed S) {A : Set ℕ} (hA : A.Finite) : A ∈ S := by
  have := hS.primrecClosed
  refine in_mem.1 (In.congr (P := fun n => n ∈ hA.toFinset.toList) (by belongs) fun n => ?_)
  simp

theorem ArithClosed.univ_mem (hS : ArithClosed S) : Set.univ ∈ S := by
  rw [← compl_empty]
  exact hS.compl_mem (hS.mem_of_finite finite_empty)

/-- The coding of pairs makes no difference: a function belongs to an arithmetically closed family
in the sense of the definitions in `Formalized.P0027.Defs` if and only if the set of the numbers
`2 ^ n * 3 ^ (h n)` belongs to the family. -/
theorem ArithClosed.graph_mem_iff (hS : ArithClosed S) (h : ℕ → ℕ) :
    (range fun n => Nat.pair n (h n)) ∈ S ↔ (range fun n => 2 ^ n * 3 ^ h n) ∈ S := by
  have := hS.primrecClosed
  rw [← inF_iff_graph_mem]
  constructor
  · intro hh
    exact in_mem.1 (show In S fun w => ∃ n, 2 ^ n * 3 ^ h n = w by belongs)
  · intro hG
    have h1 : In S fun p : ℕ × ℕ => 2 ^ p.1 * 3 ^ p.2 ∈ range fun n => 2 ^ n * 3 ^ h n :=
      in_set hG (by belongs)
    refine h1.congr fun p => ⟨fun hp => ⟨p.1, by simp only [hp]⟩, ?_⟩
    rintro ⟨n, hn⟩
    have val (a b : ℕ) :
        (2 ^ a * 3 ^ b).factorization 2 = a ∧ (2 ^ a * 3 ^ b).factorization 3 = b := by
      rw [Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_pow,
        Nat.factorization_pow, Nat.prime_two.factorization, Nat.prime_three.factorization]
      simp
    have h2 := val n (h n)
    have h3 := val p.1 p.2
    simp only at hn
    rw [hn] at h2
    rw [h3.1.symm.trans h2.1, h3.2.symm.trans h2.2]

/-! ### Ultrafilters -/

/-- If `S` is arithmetically closed, then the ultrafilters on `S` without finite sets are the
restrictions to `S` of the ultrafilters on `ℕ` without finite sets. -/
theorem isUltrafilterOn_iff (hS : ArithClosed S) {U : Set (Set ℕ)} :
    IsUltrafilterOn S U ↔ ∃ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ cofinite ∧ U = {A ∈ S | A ∈ V} := by
  constructor
  · intro hU
    have huniv : Set.univ ∈ U := by
      rcases hU.mem_or_compl _ hS.univ_mem with h | h
      · exact h
      · exact absurd (by simp) (hU.infinite _ h)
    -- the filter on `ℕ` that `U` generates, and an ultrafilter that contains it
    let F : Filter ℕ :=
      { sets := {B | ∃ A ∈ U, A ⊆ B}
        univ_sets := ⟨_, huniv, subset_rfl⟩
        sets_of_superset := fun ⟨A, hA, h⟩ h' => ⟨A, hA, h.trans h'⟩
        inter_sets := fun ⟨A, hA, h⟩ ⟨B, hB, h'⟩ =>
          ⟨A ∩ B, hU.inter A hA B hB, inter_subset_inter h h'⟩ }
    have hF : F.NeBot := ⟨fun h => by
      obtain ⟨A, hA, hA'⟩ : (∅ : Set ℕ) ∈ F := h ▸ mem_bot
      exact hU.infinite A hA (finite_empty.subset hA')⟩
    have hFU : ∀ A ∈ U, A ∈ Ultrafilter.of F := fun A hA =>
      Ultrafilter.of_le F ⟨A, hA, subset_rfl⟩
    refine ⟨Ultrafilter.of F, fun B hB => ?_, Set.ext fun A =>
      ⟨fun hA => ⟨hU.subset hA, hFU A hA⟩, fun ⟨hA, h⟩ => ?_⟩⟩
    · have hfin : Bᶜ.Finite := mem_cofinite.1 hB
      rcases hU.mem_or_compl _ (hS.mem_of_finite hfin) with h | h
      · exact absurd hfin (hU.infinite _ h)
      · exact hFU B (by rwa [compl_compl] at h)
    · rcases hU.mem_or_compl A hA with h' | h'
      · exact h'
      · exact absurd h (Ultrafilter.compl_mem_iff_notMem.1 (hFU _ h'))
  · rintro ⟨V, hV, rfl⟩
    refine ⟨fun A hA => hA.1, fun A hA B hB hAB => ⟨hB, mem_of_superset hA.2 hAB⟩,
      fun A hA B hB => ⟨hS.inter_mem hA.1 hB.1, inter_mem hA.2 hB.2⟩, fun A hA => ?_,
      fun A hA hfin => ?_⟩
    · rcases V.mem_or_compl_mem A with h | h
      exacts [.inl ⟨hA, h⟩, .inr ⟨hS.compl_mem hA, h⟩]
    · exact V.compl_notMem_iff.2 hA.2 (hV hfin.compl_mem_cofinite)

/-- The case of all sets: these are the ultrafilters on `ℕ` that are not principal. -/
theorem isUltrafilterOn_univ_iff {U : Set (Set ℕ)} : IsUltrafilterOn Set.univ U ↔
    ∃ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ cofinite ∧ U = {A | A ∈ V} := by
  simpa using isUltrafilterOn_iff (S := Set.univ) (fun _ _ => mem_univ _) (U := U)

/-- On every arithmetically closed family there is an ultrafilter without finite sets. -/
theorem exists_isUltrafilterOn (hS : ArithClosed S) : ∃ U, IsUltrafilterOn S U :=
  ⟨_, (isUltrafilterOn_iff hS).2 ⟨hyperfilter ℕ, hyperfilter_le_cofinite, rfl⟩⟩

/-! ### Countable families -/

/-- Let `D ∈ S` be an infinite set, and let `h` be a function that belongs to `S`. Then `h` is
constant or one-to-one on some infinite set `D' ∈ S` with `D' ⊆ D`. -/
theorem exists_infinite_subset [PrimrecClosed S] {D : Set ℕ} (hD : D ∈ S) (hinf : D.Infinite)
    {h : ℕ → ℕ} (hh : InF S h) : ∃ D' ∈ S, D' ⊆ D ∧ D'.Infinite ∧
      ((∃ k, ∀ n ∈ D', h n = k) ∨ InjOn h D') := by
  by_cases hk : ∃ k, {n ∈ D | h n = k}.Infinite
  · obtain ⟨k, hk⟩ := hk
    exact ⟨{n | n ∈ D ∧ h n = k}, in_mem.1 (show In S fun n => n ∈ D ∧ h n = k by belongs),
      fun n hn => hn.1, hk, .inl ⟨k, fun n hn => hn.2⟩⟩
  · push Not at hk
    -- the least elements of the fibres of `h` on `D`
    let D' : Set ℕ := {n | n ∈ D ∧ ∀ m, m < n → m ∈ D → ¬ h m = h n}
    have hD' : D' ∈ S :=
      in_mem.1 (show In S fun n => n ∈ D ∧ ∀ m, m < n → m ∈ D → ¬ h m = h n by belongs)
    refine ⟨D', hD', fun n hn => hn.1, fun hfin => ?_, .inr fun n hn m hm hnm => ?_⟩
    · refine hinf ((hfin.biUnion fun n _ => hk (h n)).subset fun n hn => ?_)
      classical
      have hex : ∃ m, m ∈ D ∧ h m = h n := ⟨n, hn, rfl⟩
      obtain ⟨h1, h2⟩ := Nat.find_spec hex
      exact mem_biUnion (show Nat.find hex ∈ D' from
        ⟨h1, fun m hm hmD he => Nat.find_min hex hm ⟨hmD, he.trans h2⟩⟩) ⟨hn, h2.symm⟩
    · rcases lt_trichotomy n m with hlt | rfl | hlt
      exacts [absurd hnm (hm.2 n hlt hn.1), rfl, absurd hnm.symm (hn.2 m hlt hm.1)]

/-- There is a minimal ultrafilter on every countable arithmetically closed family. The proof goes
through all functions in the family and chooses a decreasing sequence of infinite sets. -/
theorem exists_isMinimalOn (hS : ArithClosed S) (hc : S.Countable) : ∃ U, IsMinimalOn S U := by
  classical
  have := hS.primrecClosed
  -- an enumeration of the functions that belong to `S`
  have hcount : {h : ℕ → ℕ | InF S h}.Countable := by
    refine MapsTo.countable_of_injOn (f := fun h : ℕ → ℕ => range fun n => Nat.pair n (h n))
      (fun h hh => inF_iff_graph_mem.1 hh) (fun h _ h' _ he => funext fun n => ?_) hc
    have he' : (range fun n => Nat.pair n (h n)) = range fun n => Nat.pair n (h' n) := he
    obtain ⟨m, hm⟩ : Nat.pair n (h n) ∈ range fun n => Nat.pair n (h' n) := he' ▸ ⟨n, rfl⟩
    obtain ⟨rfl, h2⟩ := Nat.pair_eq_pair.1 hm
    exact h2.symm
  obtain ⟨H, hH⟩ := hcount.exists_eq_range ⟨id, InF.prim Primrec.id⟩
  have hHS (n : ℕ) : InF S (H n) := by
    have : H n ∈ range H := ⟨n, rfl⟩
    rwa [← hH] at this
  -- a decreasing sequence of infinite sets
  have step : ∀ (n : ℕ) (D : {D : Set ℕ // D ∈ S ∧ D.Infinite}),
      ∃ D' : {D : Set ℕ // D ∈ S ∧ D.Infinite}, D'.1 ⊆ D.1 ∧
        ((∃ k, ∀ m ∈ D'.1, H n m = k) ∨ InjOn (H n) D'.1) := fun n D => by
    obtain ⟨D', h1, h2, h3, h4⟩ := exists_infinite_subset D.2.1 D.2.2 (hHS n)
    exact ⟨⟨D', h1, h3⟩, h2, h4⟩
  choose next hnext using step
  let D : ℕ → {D : Set ℕ // D ∈ S ∧ D.Infinite} := fun n =>
    Nat.rec ⟨Set.univ, hS.univ_mem, infinite_univ⟩ (fun n D => next n D) n
  have hD : Antitone fun n => (D n).1 := antitone_nat_of_succ_le fun n => (hnext n (D n)).1
  have key (h : ℕ → ℕ) (hh : InF S h) :
      ∃ n, (∃ k, ∀ m ∈ (D n).1, h m = k) ∨ InjOn h (D n).1 := by
    obtain ⟨n, rfl⟩ : h ∈ range H := hH ▸ hh
    exact ⟨n + 1, (hnext n (D n)).2⟩
  refine ⟨{A | A ∈ S ∧ ∃ n, (D n).1 ⊆ A}, ⟨⟨fun A hA => hA.1,
    fun A hA B hB hAB => ⟨hB, hA.2.imp fun n h => h.trans hAB⟩, ?_, fun A hA => ?_, ?_⟩,
    fun h hh => ?_⟩⟩
  · rintro A ⟨hA, n, hn⟩ B ⟨hB, m, hm⟩
    exact ⟨hS.inter_mem hA hB, max n m, subset_inter ((hD (le_max_left _ _)).trans hn)
      ((hD (le_max_right _ _)).trans hm)⟩
  · -- the characteristic function of `A` is constant on some set of the sequence
    let h : ℕ → ℕ := fun n => if n ∈ A then 1 else 0
    have hh : InF S h := by
      refine In.congr (P := fun p : ℕ × ℕ => (p.1 ∈ A ∧ p.2 = 1) ∨ (¬ p.1 ∈ A ∧ p.2 = 0))
        (by belongs) fun p => ?_
      by_cases hp : p.1 ∈ A <;> simp [h, hp, eq_comm]
    obtain ⟨n, ⟨k, hk⟩ | hinj⟩ := key h hh
    · by_cases hk1 : k = 1
      · refine .inl ⟨hA, n, fun m hm => ?_⟩
        by_contra hmA
        have := hk m hm
        simp [h, hmA, hk1] at this
      · refine .inr ⟨hS.compl_mem hA, n, fun m hm hmA => hk1 ?_⟩
        have := hk m hm
        simp only [h, hmA, ite_true] at this
        exact this.symm
    · refine absurd (Finite.of_injOn (t := {0, 1}) (fun m _ => ?_) hinj (toFinite _)) (D n).2.2
      by_cases hm : m ∈ A <;> simp [h, hm]
  · rintro A ⟨-, n, hn⟩
    exact (D n).2.2.mono hn
  · obtain ⟨n, hn⟩ := key h (inF_iff_graph_mem.2 hh)
    exact ⟨(D n).1, ⟨(D n).2.1, n, subset_rfl⟩, hn⟩

/-- If there is no minimal ultrafilter on an arithmetically closed family, then the family is
uncountable. -/
theorem uncountable_of_forall_not_isMinimalOn (hS : ArithClosed S) (h : ∀ U, ¬ IsMinimalOn S U) :
    ¬ S.Countable := fun hc =>
  let ⟨U, hU⟩ := exists_isMinimalOn hS hc
  h U hU

end P0027
