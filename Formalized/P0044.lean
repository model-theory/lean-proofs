module

public import Formalized.Common.Forking
public import Formalized.Common.NSOP1.Entries
import Formalized.Common.NTP2
import Formalized.P0046.OneVariable
import Formalized.P0046.RowPattern
import Formalized.P0103.Converse

/-!
# P0044: resilience is preserved under reducts

I. Ben Yaacov and A. Chernikov asked in *An independence theorem for NTP₂ theories*, J. Symb. Log. 79
(2014), Question 4.14(ii), whether reducts of resilient theories are resilient. The answer is yes.
A theory is resilient if and only if it is NTP₂, and every reduct of an NTP₂ theory is NTP₂.

The first of these two facts is the difficult one. That NTP₂ theories are resilient is a theorem of
A. Chernikov, with a proof in Lean (<https://github.com/archernikov/ntp2-resilience>); the part that
is needed is copied to `Formalized/Vendor/NTP2Resilience`. The converse is in the paper of Ben Yaacov
and Chernikov. The second fact follows at once from the definition, see `Formalized.Common.NTP2`.

The definition of resilient theories is the one of the source, with two sequences that are indexed by
the integers. The one in `Formalized.P0103.Defs` has the second sequence indexed by the natural
numbers. By `P0044.isResilient_iff_isNTP2` the two are equivalent.

* `P0044.isResilient_iff_isNTP2`: resilient theories are the same as NTP₂ theories.
* `P0044.question`: the answer.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v u' v' w

namespace P0044

variable {L : Language.{u, v}} {T : L.Theory}

/-- The theory `T` is **resilient** (I. Ben Yaacov and A. Chernikov, *An independence theorem for
NTP₂ theories*, J. Symb. Log. 79 (2014), Definition 4.8). Let `(a i)` and `(b j)`, for `i, j ∈ ℤ`,
be indiscernible sequences of tuples in a model of `T` with `a 0 = b 0`, where `(b j)` is
indiscernible over the entries of all `a i` with `i ≠ 0`. If the set of the formulas `φ(x; a i)` is
consistent, then so is the set of the formulas `φ(x; b j)`. Here a set of formulas is consistent if
any finitely many of them have a common solution. -/
def IsResilient (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (M : Type (max u v)) [L.Structure M] [Nonempty M]
    [M ⊨ T] (a b : ℤ → Fin n → M), a 0 = b 0 → L.IsIndiscernibleSeq ∅ a →
      L.IsIndiscernibleSeq (entries a {0}ᶜ) b →
      (∀ s : Finset ℤ, ∃ x : Fin m → M, ∀ i ∈ s, φ.Realize (Sum.elim x (a i))) →
        ∀ s : Finset ℤ, ∃ x : Fin m → M, ∀ j ∈ s, φ.Realize (Sum.elim x (b j))

/-- A theory is resilient if and only if it is NTP₂. That NTP₂ theories are resilient is a theorem
of A. Chernikov, see `Formalized.Common.Resilience`. -/
theorem isResilient_iff_isNTP2 : IsResilient T ↔ T.IsNTP2 := by
  constructor
  · rintro h m n φ ⟨M, _, _, _, hM⟩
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
    obtain ⟨d, hd, hdc⟩ := hc.exists_extend (I := ℤ) Nat.strictMono_cast
    obtain ⟨y, hy⟩ := h m n φ 𝕄 a d (hc₀.symm.trans (hdc 0).symm) ha hd
      (fun s => ⟨x, fun i _ => hx i⟩) ((Finset.range k).image (↑))
    exact hck _ (Finset.card_range k) ⟨y, fun j hj => hdc j ▸ hy j (Finset.mem_image_of_mem _ hj)⟩
  · classical
    intro h m n φ M _ _ _ a b h₀ ha hb hφ s
    -- the members of `b` with indices in `s` have the type of members with indices in `ℕ`
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ j ∈ s, 0 ≤ j + N := by
      refine ⟨s.sup Int.natAbs, fun j hj => ?_⟩
      have := Finset.le_sup (f := Int.natAbs) hj
      omega
    obtain ⟨x, hx⟩ := h.isResilient m n φ M a (fun j : ℕ => b j) h₀.symm ha
      (hb.comp_strictMono Nat.strictMono_cast) hφ (s.image fun j : ℤ => (j + N).toNat)
    have key := (hb.mono (empty_subset _)).sameTypeOver (J := s) (e := fun j => j.1 + N)
      (e' := fun j => j.1) (by simp)
    obtain ⟨y, hy⟩ := (sameTypeOver_empty_iff.1 key).exists_forall_realize_sumElim
      (Finset.univ.image fun j : s => φ.relabel (Sum.elim .inr fun l => .inl (j, l))) (x := x) (by
        simp only [Finset.mem_image, forall_exists_index, and_imp]
        rintro _ j - rfl
        rw [Formula.realize_relabel, Sum.comp_elim]
        have := hx _ (Finset.mem_image_of_mem _ j.2)
        rwa [Int.toNat_of_nonneg (hN j j.2)] at this)
    refine ⟨y, fun j hj => ?_⟩
    have := hy _ (Finset.mem_image_of_mem _ (Finset.mem_univ ⟨j, hj⟩))
    rwa [Formula.realize_relabel, Sum.comp_elim] at this

/-- **Resilience is preserved under reducts.** Let `M` be a model of the resilient theory `T`, and
let `M` also be a structure for the language `L₀`, whose symbols are interpreted by means of the map
`f : L₀ → L` of languages. Then the complete theory of `M` in the language `L₀` is resilient. -/
theorem question {L₀ : Language.{u', v'}} (f : L₀ →ᴸ L) (hT : IsResilient T) {M : Type w}
    [Nonempty M] [L₀.Structure M] [L.Structure M] [f.IsExpansionOn M] [M ⊨ T] :
    IsResilient (L₀.completeTheory M) :=
  isResilient_iff_isNTP2.2 (((isResilient_iff_isNTP2.1 hT).mono fun _ hθ =>
    Theory.realize_sentence_of_mem T hθ).completeTheory_of_isExpansionOn f)

end P0044
