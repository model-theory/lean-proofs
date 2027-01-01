module

public import Formalized.Common.FiniteArrays
public import Formalized.Common.Indiscernible
public import Formalized.P0103.Defs
import Formalized.Common.ResilienceTransfer
import Formalized.P0046.OneVariable
import Formalized.P0046.RowPattern
import Formalized.P0103.TwoInconsistent

/-!
# Resilience and ULCFS imply NTP₂

* `FirstOrder.Language.Theory.IsNTP2.isResilient`: NTP₂ theories are resilient. This is a theorem of
  A. Chernikov; see `Formalized.Common.ResilienceTransfer`.
* `FirstOrder.Language.Theory.IsResilientFor.not_hasTreePropertyTwo`: resilient formulas do not have
  the tree property of the second kind (I. Ben Yaacov and A. Chernikov, *An independence theorem for
  NTP₂ theories*, J. Symb. Log. 79 (2014), Proposition 4.11).
* `FirstOrder.Language.Theory.not_hasULCFSFor_of_forall_isArray`: a formula with arrays that have
  any finite number of mutually indiscernible rows does not have ULCFS (A. Chernikov and C. Jiang,
  Proposition 9.15).
* `FirstOrder.Language.Theory.isNTP2_of_forall_hasULCFSFor_two`: if all formulas `φ(x; y)`, where
  `x` is a single variable, have ULCFS for `k = 2`, then the theory is NTP₂.
-/

@[expose] public section

universe u v w

open Set

namespace FirstOrder.Language.Theory

variable {L : Language.{u, v}} {T : L.Theory}

/-- **NTP₂ theories are resilient.** -/
theorem IsNTP2.isResilient (hT : T.IsNTP2) : T.IsResilient :=
  fun _ _ _ _ _ _ _ _ _ h₀ ha hb h s => hT.exists_forall_realize_of_entries h₀ ha hb h s

/-- **Resilient formulas do not have the tree property of the second kind.** -/
theorem IsResilientFor.not_hasTreePropertyTwo {n m : ℕ} {φ : L.Formula (Fin n ⊕ Fin m)}
    (h : T.IsResilientFor φ) : ¬ T.HasTreePropertyTwo φ := by
  rintro ⟨M, _, _, _, hM⟩
  obtain ⟨κ, 𝕄, _, e, k, b, _, _, _, hb, hk, hpath⟩ := hM.exists_bigMonster ℕ ℕ
  have : Nonempty 𝕄 := Nonempty.map e inferInstance
  have : 𝕄 ⊨ T := e.elementarilyEquivalent.theory_model_iff.1 inferInstance
  -- the first formulas in the rows divide over each other
  obtain ⟨a, ha, ⟨x, hx⟩, hdiv⟩ := exists_seq_of_forall_exists_dividesWith (κ := κ) (φ := φ)
    (k := k) fun r => by
      refine ⟨fun i => b i 0, ?_, fun i => ⟨fun j => b i j, fun j => ?_, hk i⟩⟩
      · obtain ⟨x, hx⟩ := hpath fun _ => 0
        exact ⟨x, fun i => hx i⟩
      · refine ((hb i).mono ?_).conjOver (κ := κ) 0 j
        rintro _ ⟨i', hi', l, rfl⟩
        exact .inr ⟨i', fun h => hi' (Fin.ext h), 0, l, rfl⟩
  obtain ⟨c, hc, hc₀, hck⟩ := hdiv.exists_isIndiscernibleSeq
  obtain ⟨y, hy⟩ := h 𝕄 a c hc₀ ha hc (fun s => ⟨x, fun i _ => hx i⟩) (Finset.range k)
  exact hck _ (Finset.card_range k) ⟨y, hy⟩

/-- **Resilient theories are NTP₂.** -/
theorem IsResilient.isNTP2 (h : T.IsResilient) : T.IsNTP2 :=
  fun m n φ => (h m n φ).not_hasTreePropertyTwo

/-- **ULCFS excludes arrays.** Suppose that for every `N` there is an array for `φ(x; y)` and `k`
with `N` mutually indiscernible infinite rows in a model of `T`. Then `φ(x; y)` does not have ULCFS
for `k`. -/
theorem not_hasULCFSFor_of_forall_isArray {α β : Type} {φ : L.Formula (α ⊕ β)} {k : ℕ}
    (h : ∀ N : ℕ, ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T)
      (b : Fin N → ℕ → β → M), L.MutuallyIndiscernible ∅ b ∧ φ.IsArray k b) :
    ¬ T.HasULCFSFor φ k := by
  classical
  rintro ⟨Δ, n, hn, H⟩
  obtain ⟨M, _, _, _, b, hb, hrow, hpath⟩ := h (n + 1)
  -- the first `n` columns, and a common solution of the formulas in the first column
  let B : Finset (β → M) := Finset.univ.image fun p : Fin (n + 1) × Fin n => b p.1 p.2
  have hB (i : Fin (n + 1)) (j : Fin n) : b i j ∈ B :=
    Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))
  obtain ⟨a, ha⟩ := hpath fun _ => 0
  obtain ⟨C, hCB, hC, hdiv⟩ := H M B a
  -- a row that contributes nothing to `C`
  have hrows (c : C) : ∃ p : Fin (n + 1) × Fin n, b p.1 p.2 = c.1 := by
    simpa [B] using hCB c.2
  choose p hp using hrows
  obtain ⟨i, hi⟩ : ∃ i, ∀ c, (p c).1 ≠ i := by
    by_contra! H'
    have := Fintype.card_le_of_surjective (fun c => (p c).1) H'
    rw [Fintype.card_fin, Fintype.card_coe] at this
    omega
  refine hdiv (b i 0) (hB i ⟨0, hn⟩) (ha i) ⟨fun j => b i j, ?_, fun j => hB i j, fun _ => rfl,
    fun s hs => ?_⟩
  · refine (((hb i).mono ?_).isIndiscernibleFor Δ).comp Fin.val_strictMono
    rintro _ ⟨c, hc, l, rfl⟩
    exact .inr ⟨(p ⟨c, hc⟩).1, hi _, (p ⟨c, hc⟩).2, l, congr_fun (hp ⟨c, hc⟩) l⟩
  · simpa using hrow i (s.map Fin.valEmbedding) (by rwa [Finset.card_map])

/-- **ULCFS for one variable and `k = 2` implies NTP₂.** -/
theorem isNTP2_of_forall_hasULCFSFor_two
    (h : ∀ (m : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin m)), T.HasULCFSFor φ 2) : T.IsNTP2 := by
  by_contra hT
  obtain ⟨m, φ, hφ⟩ := exists_hasTreePropertyTwo_fin_one hT
  obtain ⟨m', ψ, hψ⟩ := hφ.exists_isArray_two
  exact not_hasULCFSFor_of_forall_isArray hψ (h m' ψ)

end FirstOrder.Language.Theory
