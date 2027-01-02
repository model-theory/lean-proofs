module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Prime.Factorial
public import PaperLib.NumberTheory.CongruentPrimes.ProgressionClusters
public import PaperLib.NumberTheory.CongruentPrimes.AdmissibleModulusLift

/-!
# Prime translates with no intervening primes outside the tuple

The Maynard–Tao theorem gives many prime values in one translate of a sufficiently large
admissible tuple. A congruence from the sieve of Banks, Freiberg and Turnage-Butterbaugh
excludes extra primes. We use both results in the forms proved in PaperLib.

The notion of a run follows S. Z. Fazekas and F. Manea, *Which Skolem Relations Can Be Added
to Addition?*, <https://hexagonmath.org/abs/2612.13159>, v1, ancillary file
`Skolem/UnaryDense.lean`, definition `Run`. The original is copyright the authors and
distributed under CC BY 4.0, <https://creativecommons.org/licenses/by/4.0/>.
Here we specialize it to primality and use a structure with named fields.
-/

@[expose] public section

namespace P0151

/-- The first `k + 1` values of `a` list consecutive primes in increasing order. -/
structure PrimeRun (k : ℕ) (a : ℕ → ℕ) : Prop where
  increasing : ∀ i < k, a i < a (i + 1)
  mem_iff : ∀ x : ℕ, (x.Prime ∧ a 0 ≤ x ∧ x ≤ a k) ↔ ∃ i ≤ k, a i = x

/-- The number of slots and the modulus are fixed before the shifts are chosen. -/
def Cluster (k K q : ℕ) : Prop :=
  ∀ S : Finset ℕ, S.card = K → (∀ t ∈ S, 0 < t ∧ q ∣ t) →
    ∃ n : ℕ, k + 1 ≤ (S.filter fun t => Nat.Prime (n + t)).card ∧
      ∀ s ∈ S, ∀ t : ℕ, 0 < t → t ≤ s → Nat.Prime (n + t) → t ∈ S

/-- Sieve out the remaining positions using the extra slot 0.
We ask for one extra hit since 0 itself might be hit. -/
theorem clusters (k : ℕ) : ∃ K q, 0 < K ∧ 0 < q ∧ Cluster k K q := by
  obtain ⟨K, hk, many⟩ := Nat.maynard_tao_admissible_prime_clusters_modEq_ge (k + 2)
  let q := (K + 1).factorial
  refine ⟨K, q, by omega, Nat.factorial_pos _, ?_⟩
  intro S hS hs
  let H := insert (0 : ℕ) S
  have h0 : 0 ∈ H := Finset.mem_insert_self _ _
  have hc : H.card = K + 1 := by
    have ne : 0 ∉ S := fun h => (hs 0 h).1.false
    exact (Finset.card_insert_of_notMem ne).trans (by rw [hS])
  have hd : ∀ t ∈ H, q ∣ t := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | h
    · exact dvd_zero _
    · exact (hs _ h).2
  have adm : H.IsPrimeAdmissible := by
    rw [Finset.isPrimeAdmissible_iff_le_card]
    intro p hp prime
    have dv : p ∣ q := Nat.dvd_factorial prime.pos ((Finset.mem_Icc.mp hp).2.trans hc.le)
    have sub : H.image (· % p) ⊆ {0} := by
      intro r hr
      obtain ⟨s, h, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_singleton.mpr (Nat.mod_eq_zero_of_dvd (dv.trans (hd s h)))
    exact (Finset.card_le_card sub).trans_lt (by simpa using prime.one_lt)
  obtain ⟨W, b, P, hW, _, _, cop, cut⟩ :=
    Nat.exists_bftb_composite_sieve_modulus (Nat.factorial_pos (K + 1))
      (Nat.coprime_one_left q) h0 (by omega) hd
  obtain ⟨n, hn, eq, count⟩ := many H (by omega) adm hW cop P
  refine ⟨n, ?_, ?_⟩
  · let hits := fun U : Finset ℕ => U.filter (fun t => Nat.Prime (n + t))
    have sub : hits H ⊆ insert 0 (hits S) := by
      intro s h
      obtain ⟨mem, p⟩ := Finset.mem_filter.mp h
      rcases Finset.mem_insert.mp mem with rfl | h'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h', p⟩)
    have le := count.trans ((Finset.card_le_card sub).trans (Finset.card_insert_le _ _))
    exact Nat.le_of_succ_le_succ le
  · intro s mem t pos le p
    have hs' : s ∈ H := Finset.mem_insert_of_mem mem
    have bound := le.trans (H.le_max' _ hs')
    have x := cut hn eq (Finset.mem_Icc.mpr ⟨Nat.le_add_right n t,
      Nat.add_le_add_left bound n⟩) p
    rw [Nat.add_sub_cancel_left] at x
    exact (Finset.mem_insert.mp x).resolve_left pos.ne'

/-- Keep the first `k + 1` hits in the tuple. No other prime lies between them. -/
theorem Cluster.window {k K q : ℕ} (C : Cluster k K q) {S : Finset ℕ}
    (hS : S.card = K) (hs : ∀ t ∈ S, 0 < t ∧ q ∣ t) :
    ∃ n a, PrimeRun k a ∧ ∀ i ≤ k, ∃ t ∈ S, a i = n + t := by
  obtain ⟨n, hT, cut⟩ := C S hS hs
  let T := S.filter fun t => Nat.Prime (n + t)
  let F := T.orderIsoOfFin rfl
  let G (i : ℕ) : ℕ := if h : i < T.card then (F ⟨i, h⟩).val else 0
  have hk : k < T.card := hT
  have eq (i : ℕ) (h : i < T.card) : G i = (F ⟨i, h⟩).val := by simp [G, h]
  have mem (i : ℕ) (hi : i ≤ k) : G i ∈ S ∧ Nat.Prime (n + G i) := by
    rw [eq i (hi.trans_lt hk)]
    exact Finset.mem_filter.mp (F _).property
  have mono (i j : ℕ) (h : i ≤ j) (l : j ≤ k) : G i ≤ G j := by
    rw [eq i ((h.trans l).trans_lt hk), eq j (l.trans_lt hk)]
    exact F.monotone (Fin.mk_le_mk.mpr h)
  refine ⟨n, fun i => n + G i, ⟨?_, ?_⟩, fun i hi => ⟨G i, (mem i hi).1, rfl⟩⟩
  · intro i hi
    apply Nat.add_lt_add_left
    rw [eq i (by omega), eq (i + 1) (by omega)]
    exact F.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
  · intro x
    constructor
    · rintro ⟨prime, lo, up⟩
      have pos := (hs _ (mem 0 (Nat.zero_le k)).1).1
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ x by omega)
      have hit : t ∈ T :=
        Finset.mem_filter.mpr ⟨cut _ (mem k le_rfl).1 t (by omega) (by omega) prime, prime⟩
      obtain ⟨j, hj⟩ := F.surjective ⟨t, hit⟩
      have e : (F j).val = t := congrArg Subtype.val hj
      have le : j ≤ (⟨k, hk⟩ : Fin T.card) := by
        apply F.le_iff_le.mp
        change (F j).val ≤ (F ⟨k, hk⟩).val
        rw [e, ← eq k hk]
        omega
      exact ⟨j.val, le, congrArg (n + ·) ((eq j.val j.isLt).trans e)⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(mem i hi).2, Nat.add_le_add_left (mono 0 i (Nat.zero_le i) hi) n,
        Nat.add_le_add_left (mono i k hi le_rfl) n⟩

end P0151
