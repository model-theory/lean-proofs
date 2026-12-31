module

public import Formalized.Common.ResilienceTransfer
import Formalized.Common.FiniteArrays
import Formalized.Common.IndiscernibleLimits
import Mathlib.Data.Finset.Sort

/-!
# Many rows that extend one indiscernible sequence

Let `T` be an NTP₂ theory, let `(eᵢ)`, for `i ∈ ℤ`, be an indiscernible sequence of small tuples in
a monster model of `T`, and let `(fⱼ)`, for `j ∈ ℕ`, be a sequence with `f₀ = e₀` that is
indiscernible over all `eᵢ` with `i ≠ 0`. Then there are arbitrarily many rows, all of the type of
`(fⱼ)`, such that all paths through these rows have the type of `(e₀, e₁, …)`. This is a part of the
proof of Proposition 4.5 in I. Ben Yaacov and A. Chernikov, *An independence theorem for NTP₂
theories*, J. Symb. Log. 79 (2014), 135–153; the assumption that they need is true because NTP₂
theories are resilient. I. Kaplan and P. Simon use it in the same way; see Remark 4.2(3) in *Some
NIP-like phenomena in NTP₂*, Münster Lectures in Mathematics 5, EMS Press, 2026, 171–191
(arXiv:1707.05087v2).

The rows are constructed one after the other. Suppose that we have `N` rows and a sequence `z` that
continues all paths through these rows. We put a copy of the sequence `(eᵢ)`, for `i ∈ ℤ`, between
the rows and `z`. This copy is indiscernible over the rows and `z`. By resilience there are
conjugates of the rows and of `z` over which all `fⱼ` have the type that `e₀` had before. So we can
take `(fⱼ)` as the next row.

* `FirstOrder.Language.Theory.IsNTP2.exists_forall_conj`: resilience for complete types.
* `FirstOrder.Language.IsIndiscernibleSeq.exists_insert`: a copy of `(eᵢ)` is put in front of `z`.
* `FirstOrder.Language.exists_rows_of_isIndiscernibleSeq`: **the existence of the rows**.
* `FirstOrder.Language.exists_rows_of_pairs`: rows for a sequence of pairs. In addition, all paths
  through these rows are conjugate to each other.
* `FirstOrder.Language.exists_forall_exists_not_exists_realize`: if the tuples `fⱼ` are given
  together with parameters `bⱼ` for a formula that is inconsistent along the sequence `(bⱼ)`, then
  there are parameters `b'ₗ` for the tuples `eₗ` such that the formula is inconsistent along
  `(b'ₗ)`.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type w} [L.Structure 𝕄] {κ : Cardinal.{w}}
  [BigMonster L κ 𝕄] [RegularUncountable κ] {γ : Type u₁} [SmallerThan κ γ]

include κ

/-- **Resilience for complete types.** Let `𝕄` be a monster model of the NTP₂ theory `T`, let
`(e i)`, for `i ∈ ℤ`, be a sequence of small tuples that is indiscernible over the small tuple `x`,
and let `(f j)`, for `j ∈ ℕ`, be a sequence with `f 0 = e 0` that is indiscernible over the entries
of all `e i` with `i ≠ 0`. Then there is a tuple `x'` such that all pairs `x', f j` are conjugate to
the pair `x, e 0`. -/
theorem Theory.IsNTP2.exists_forall_conj (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T] {δ : Type u₂}
    [SmallerThan κ δ] {x : δ → 𝕄} {e : ℤ → γ → 𝕄} {f : ℕ → γ → 𝕄} (h₀ : f 0 = e 0)
    (he : L.IsIndiscernibleSeq (range x) e) (hf : L.IsIndiscernibleSeq (entries e {0}ᶜ) f) :
    ∃ x' : δ → 𝕄, ∀ j, ∃ σ : 𝕄 ≃[L] 𝕄, σ ∘ x = x' ∧ σ ∘ e 0 = f j := by
  obtain ⟨x', hx'⟩ := hT.exists_forall_realize_of_set (κ := κ)
    {χ : L.Formula (δ ⊕ γ) | χ.Realize (Sum.elim x (e 0))} h₀ (he.mono (empty_subset _)) hf
    ⟨x, fun i χ hχ => by
      have := (he.conjOver 0 i).realize_iff (χ.relabel Sum.swap) (d := x) mem_range_self
      rw [Formula.realize_relabel, Formula.realize_relabel, Sum.elim_swap, Sum.elim_swap] at this
      exact this.1 hχ⟩
  refine ⟨x', fun j => ?_⟩
  obtain ⟨σ, -, hσ⟩ := conjOver_iff_sameTypeOver.2 (sameTypeOver_empty_iff.2
    (SameType.of_forall_imp fun χ hχ => hx' j χ hχ))
  rw [Sum.comp_elim] at hσ
  exact ⟨σ, congrArg (· ∘ Sum.inl) hσ, congrArg (· ∘ Sum.inr) hσ⟩

/-- **Insertion of a sequence.** Let `z` be a sequence of small tuples that is indiscernible over
the small set `H`, and let `e` be an indiscernible sequence, indexed by `ℤ`, whose members with
numbers `0, 1, …` are conjugate to `z`. Then there is an automorphism `θ` such that `e` is
indiscernible over the image under `θ` of `H` and `z`, and such that `e 0` can be put in front of
the image of `z`: an automorphism that agrees with `θ` on `H` maps the sequence `z 0, z 1, z 2, …`
to the sequence `e 0, θ (z 0), θ (z 1), …`. -/
theorem IsIndiscernibleSeq.exists_insert {H : Set 𝕄} [SmallerThan κ H] {z : ℕ → γ → 𝕄}
    {e : ℤ → γ → 𝕄} (hz : L.IsIndiscernibleSeq H z) (he : L.IsIndiscernibleSeq ∅ e)
    {ρ : 𝕄 ≃[L] 𝕄} (hρ : ∀ i : ℕ, ρ ∘ e i = z i) :
    ∃ θ τ : 𝕄 ≃[L] 𝕄, L.IsIndiscernibleSeq (θ '' (H ∪ entries z univ)) e ∧
      (∀ c ∈ H, τ c = θ c) ∧ τ ∘ z 0 = e 0 ∧ ∀ i, τ ∘ z (i + 1) = θ ∘ z i := by
  -- the sequence `z` is continued to the left by a sequence of the order type of `ℤ`
  have : Countable (ℤ ⊕ₗ ℕ) := inferInstanceAs (Countable (ℤ ⊕ ℕ))
  obtain ⟨y, hy, hyz⟩ : ∃ y : ℤ ⊕ₗ ℕ → γ → 𝕄, L.IsIndiscernibleSeq H y ∧
    ∀ i, y (toLex (.inr i)) = z i := hz.exists_extend Sum.Lex.inr_strictMono
  have h₁ : L.IsIndiscernibleSeq (H ∪ entries z univ) fun i : ℤ => y (toLex (.inl i)) := by
    have := (IsIndiscernibleSeq.restrict_union_entries (e := y) (S := univ)
      (T := range (toLex ∘ .inl)) (W := range (toLex ∘ .inr))
      (hy.comp_strictMono (Subtype.val_strictMono _)) (subset_univ _) (subset_univ _) (by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
        exact Sum.Lex.inl_lt_inr i j)).comp_strictMono
      (e := fun i : ℤ => ⟨toLex (.inl i), i, rfl⟩) fun i j hij => Sum.Lex.inl_strictMono hij
    refine this.mono (union_subset_union_right _ ?_)
    rintro _ ⟨i, -, k, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, k, congr_fun (hyz i) k⟩
  -- the new part is conjugate to `e`
  obtain ⟨σ, -, hσ⟩ := hy.exists_fixes (e := fun i : ℕ => toLex (.inr i))
    (e' := fun i : ℕ => toLex (.inl (i : ℤ))) (by simp)
  obtain ⟨π, -, hπ⟩ := (he.image (σ.comp ρ)).exists_fixes_of_eq
    ((h₁.mono (empty_subset _)).mono (image_empty _).subset) (g := ((↑) : ℕ → ℤ))
    Nat.strictMono_cast fun i => by rw [Equiv.comp_comp, hρ, ← hyz, hσ]
  -- a shift
  obtain ⟨τ, hτ, hτz⟩ := hy.exists_fixes (e := fun i : ℕ => toLex (.inr i))
    (e' := fun i : ℕ => i.casesOn (toLex (.inl 0)) fun i => toLex (.inr i)) (by
      rintro (_ | i) (_ | j) <;> simp)
  let θ : 𝕄 ≃[L] 𝕄 := (π.comp (σ.comp ρ)).symm
  have hθ (i : ℤ) : θ ∘ y (toLex (.inl i)) = e i := by
    rw [← hπ i]
    exact Equiv.symm_comp_comp (π.comp (σ.comp ρ)) (e i)
  refine ⟨θ, θ.comp τ, ?_, fun c hc => congrArg θ (hτ c hc), ?_, fun i => ?_⟩
  · have := h₁.image θ
    simpa only [hθ] using this
  · rw [Equiv.comp_comp, ← hyz, hτz]
    exact hθ 0
  · rw [Equiv.comp_comp, ← hyz, hτz, ← hyz]

/-- Let `h 0, …, h (N - 1)` be rows of small tuples and `z` a sequence such that all sequences
`h 0 (η 0), …, h (N - 1) (η (N - 1)), z 0, z 1, …` are conjugate to the indiscernible sequence
`e 0, e 1, …`. Then `z` can be replaced by a sequence with the same property that is indiscernible
over the entries of all rows. -/
theorem exists_isIndiscernibleSeq_of_paths {e : ℕ → γ → 𝕄} (he : L.IsIndiscernibleSeq ∅ e) {N : ℕ}
    {h : ℕ → ℕ → γ → 𝕄} {z : ℕ → γ → 𝕄} (hz : ∀ η : ℕ → ℕ, ∃ σ : 𝕄 ≃[L] 𝕄,
      (∀ l < N, σ ∘ e l = h l (η l)) ∧ ∀ i, σ ∘ e (N + i) = z i) :
    ∃ z' : ℕ → γ → 𝕄, L.IsIndiscernibleSeq (range fun p : ℕ × ℕ × γ => h p.1 p.2.1 p.2.2) z' ∧
      ∀ η : ℕ → ℕ, ∃ σ : 𝕄 ≃[L] 𝕄,
        (∀ l < N, σ ∘ e l = h l (η l)) ∧ ∀ i, σ ∘ e (N + i) = z' i := by
  obtain ⟨z', hz'⟩ := exists_isExtraction L z (range fun p : ℕ × ℕ × γ => h p.1 p.2.1 p.2.2)
  refine ⟨z', hz'.isIndiscernibleSeq, fun η => ?_⟩
  obtain ⟨σ, hσ, hσz⟩ := hz η
  -- the given sequence is indiscernible over the members of the path
  have h₁ : L.IsIndiscernibleSeq (entries (fun l => h l (η l)) (Iio N)) z := by
    have := ((he.tail N).mono subset_union_right).image σ
    rw [image_entries, entries_congr hσ] at this
    simpa only [hσz] using this
  obtain ⟨τ, hτ, hτz⟩ := hz'.exists_fixes h₁ (by
    rintro _ ⟨l, -, k, rfl⟩
    exact ⟨(l, η l, k), rfl⟩)
  refine ⟨τ.comp σ, fun l hl => ?_, fun i => ?_⟩
  · rw [Equiv.comp_comp, hσ l hl]
    exact hτ.comp_eq fun k => ⟨l, hl, k, rfl⟩
  · rw [Equiv.comp_comp, hσz, hτz]

/-- The rows of `FirstOrder.Language.exists_rows_of_isIndiscernibleSeq`, together with a sequence
that continues all paths. -/
theorem exists_rows_and_tail (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T] {e : ℤ → γ → 𝕄}
    {f : ℕ → γ → 𝕄} (h₀ : f 0 = e 0) (he : L.IsIndiscernibleSeq ∅ e)
    (hf : L.IsIndiscernibleSeq (entries e {0}ᶜ) f) (N : ℕ) :
    ∃ (h : ℕ → ℕ → γ → 𝕄) (z : ℕ → γ → 𝕄), (∀ l < N, ∃ σ : 𝕄 ≃[L] 𝕄, ∀ j, σ ∘ f j = h l j) ∧
      ∀ η : ℕ → ℕ, ∃ σ : 𝕄 ≃[L] 𝕄,
        (∀ l < N, σ ∘ e (l : ℕ) = h l (η l)) ∧ ∀ i, σ ∘ e (N + i : ℕ) = z i := by
  have he' : L.IsIndiscernibleSeq ∅ fun i : ℕ => e i := he.comp_strictMono Nat.strictMono_cast
  induction N with
  | zero =>
    exact ⟨fun _ _ => e 0, fun i => e i, fun l hl => absurd hl l.not_lt_zero, fun _ =>
      ⟨.refl L 𝕄, fun l hl => absurd hl l.not_lt_zero, fun i => by rw [zero_add]; rfl⟩⟩
  | succ N ih =>
    obtain ⟨h, z₀, hrow, hz₀⟩ := ih
    obtain ⟨z, hz, hpath⟩ := exists_isIndiscernibleSeq_of_paths he' hz₀
    -- a copy of `e` is put between the rows and the sequence `z`
    obtain ⟨ρ, hρ⟩ : ∃ ρ : 𝕄 ≃[L] 𝕄, ∀ i : ℕ, ρ ∘ e i = z i := by
      obtain ⟨σ, -, hσ⟩ := hpath 0
      obtain ⟨τ, -, hτ⟩ := he'.exists_fixes (e := id) (e' := fun i => N + i) (by simp)
      exact ⟨σ.comp τ, fun i => by rw [Equiv.comp_comp, ← hσ, ← hτ, id]⟩
    obtain ⟨θ, τ, hθ, hτ, hτ₀, hτz⟩ := hz.exists_insert he hρ
    -- by resilience `e 0` can be replaced by the members of `f`, which form the new row
    obtain ⟨x, hx⟩ := hT.exists_forall_conj (κ := κ) (x := θ ∘ Sum.elim
      (fun p : ℕ × ℕ × γ => h p.1 p.2.1 p.2.2) fun p : ℕ × γ => z p.1 p.2) h₀ (by
        rwa [range_comp, Sum.elim_range, ← entries_univ]) hf
    choose σ hσ hσf using hx
    let h' (l j : ℕ) : γ → 𝕄 := if l = N then f j else fun k => x (.inl (l, j, k))
    have hN (j : ℕ) : h' N j = f j := ite_eq_left rfl
    have hlt {l : ℕ} (hl : l < N) (j : ℕ) : h' l j = fun k => x (.inl (l, j, k)) :=
      ite_eq_right hl.ne
    refine ⟨h', fun i k => x (.inr (i, k)), fun l hl => ?_, fun η => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
      · obtain ⟨π, hπ⟩ := hrow l hl
        refine ⟨((σ 0).comp θ).comp π, fun j => ?_⟩
        rw [hlt hl, Equiv.comp_comp, hπ]
        exact funext fun k => congr_fun (hσ 0) (.inl (l, j, k))
      · exact ⟨.refl L 𝕄, fun j => (hN j).symm⟩
    · obtain ⟨π, hπ, hπz⟩ := hpath η
      refine ⟨((σ (η N)).comp τ).comp π, fun l hl => ?_, fun i => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
        · rw [hlt hl, Equiv.comp_comp, hπ l hl]
          exact funext fun k => (congrArg (σ (η N)) (hτ _ ⟨(l, η l, k), rfl⟩)).trans
            (congr_fun (hσ (η N)) (.inl (l, η l, k)))
        · rw [hN, Equiv.comp_comp, show π ∘ e l = z 0 from hπz 0, Equiv.comp_comp, hτ₀, hσf]
      · rw [Equiv.comp_comp, show N + 1 + i = N + (i + 1) by omega, hπz, Equiv.comp_comp, hτz]
        exact funext fun k => congr_fun (hσ (η N)) (.inr (i, k))

/-- **Many rows.** Let `𝕄` be a monster model of the NTP₂ theory `T`, let `(e i)`, for `i ∈ ℤ`, be
an indiscernible sequence of small tuples, and let `(f j)`, for `j ∈ ℕ`, be a sequence with
`f 0 = e 0` that is indiscernible over the entries of all `e i` with `i ≠ 0`. Then for every number
`N` there are `N` rows of tuples `h l j` such that every row is conjugate to the sequence `f`, and
every path `h 0 (η 0), …, h (N - 1) (η (N - 1))` is conjugate to `e 0, …, e (N - 1)`. -/
theorem exists_rows_of_isIndiscernibleSeq (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T] {e : ℤ → γ → 𝕄}
    {f : ℕ → γ → 𝕄} (h₀ : f 0 = e 0) (he : L.IsIndiscernibleSeq ∅ e)
    (hf : L.IsIndiscernibleSeq (entries e {0}ᶜ) f) (N : ℕ) :
    ∃ h : Fin N → ℕ → γ → 𝕄, (∀ l, ∃ σ : 𝕄 ≃[L] 𝕄, ∀ j, σ ∘ f j = h l j) ∧
      ∀ η : Fin N → ℕ, ∃ σ : 𝕄 ≃[L] 𝕄, ∀ l : Fin N, σ ∘ e (l : ℕ) = h l (η l) := by
  obtain ⟨h, z, hrow, hpath⟩ := exists_rows_and_tail hT h₀ he hf N
  refine ⟨fun l => h l, fun l => hrow l l.2, fun η => ?_⟩
  obtain ⟨σ, hσ, -⟩ := hpath fun l => if hl : l < N then η ⟨l, hl⟩ else 0
  exact ⟨σ, fun l => by simpa using hσ l l.2⟩

/-- **Rows of pairs.** Let `e` be an indiscernible sequence of small tuples, indexed by `ℤ`, and let
`(f j, b j)`, for `j ∈ ℕ`, be a sequence of pairs with `f 0 = e 0` that is indiscernible over the
entries of all `e i` with `i ≠ 0`. Suppose that no `k` of the formulas `φ(x; b j)` have a common
solution. Then for every number `N` there are `N` rows of pairs `g l j` with the following
properties. The first components of the pairs `g 0 0, …, g (N - 1) 0` are conjugate to
`e 0, …, e (N - 1)`. All pairs are conjugate to `(f 0, b 0)`. No `k` of the formulas that belong to
the second components of the members of one row have a common solution. All paths
`g 0 (η 0), …, g (N - 1) (η (N - 1))` are conjugate to each other. -/
theorem exists_rows_of_pairs (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T] {n m : ℕ}
    {φ : L.Formula (Fin n ⊕ Fin m)} {k : ℕ} {e : ℤ → γ → 𝕄} {f : ℕ → γ → 𝕄} {b : ℕ → Fin m → 𝕄}
    (h₀ : f 0 = e 0) (he : L.IsIndiscernibleSeq ∅ e)
    (hf : L.IsIndiscernibleSeq (entries e {0}ᶜ) fun j => Sum.elim (f j) (b j))
    (hk : ∀ s : Finset ℕ, s.card = k →
      ¬ ∃ a : Fin n → 𝕄, ∀ j ∈ s, φ.Realize (Sum.elim a (b j))) (N : ℕ) :
    ∃ g : Fin N → ℕ → γ ⊕ Fin m → 𝕄,
      (∃ τ : 𝕄 ≃[L] 𝕄, ∀ l : Fin N, τ ∘ e (l : ℕ) = g l 0 ∘ Sum.inl) ∧
      (∀ l j, ∃ τ : 𝕄 ≃[L] 𝕄, τ ∘ Sum.elim (f 0) (b 0) = g l j) ∧
      (∀ l (s : Finset ℕ), s.card = k →
        ¬ ∃ a : Fin n → 𝕄, ∀ j ∈ s, φ.Realize (Sum.elim a (g l j ∘ Sum.inr))) ∧
      ∀ η : Fin N → ℕ, ∃ τ : 𝕄 ≃[L] 𝕄, ∀ l, τ ∘ g l 0 = g l (η l) := by
  classical
  -- rows of pairs that are conjugate to the given sequence of pairs
  obtain ⟨h, hrow, hpath⟩ := exists_rows_of_isIndiscernibleSeq hT h₀ he (hf.comp_right Sum.inl) N
  choose σ hσ using hrow
  let d (j : ℕ) (x : Fin N × (γ ⊕ Fin m)) : 𝕄 := σ x.1 (Sum.elim (f j) (b j) x.2)
  -- an indiscernible limit of the sequence of the columns
  have : Countable (Fin N ×ₗ ℕ) := inferInstanceAs (Countable (Fin N × ℕ))
  obtain ⟨a, 𝒱, ha, h𝒱, hlim⟩ :=
    exists_isIndiscernibleSeq_realizesLimit (L := L) (fun _ => d) (Fin N ×ₗ ℕ)
  let g (l : Fin N) (j : ℕ) (y : γ ⊕ Fin m) : 𝕄 := a (toLex (l, j)) (l, y)
  refine ⟨g, ?_, fun l j => ?_, fun l s hs => ?_, fun η => ?_⟩
  · -- the limit of the types of the paths in the rows for `f`
    have := (hlim.comp fun x : Fin N × γ => (toLex (x.1, 0), (x.1, Sum.inl x.2)))
      |>.conjOver_of_eventually (C := ∅) Subset.rfl (c := fun x : Fin N × γ => e (x.1 : ℕ) x.2) (by
        rw [Ultrafilter.map_map]
        refine Filter.eventually_map.2 (.of_forall fun p => ?_)
        obtain ⟨τ, hτ⟩ := hpath fun l => p.2.2 (toLex (l, 0))
        exact ⟨τ, fun _ hc => absurd hc (notMem_empty _), funext fun x =>
          (congr_fun (hτ x.1) x.2).trans (congr_fun (hσ x.1 _) x.2).symm⟩)
    obtain ⟨τ, -, hτ⟩ := this
    exact ⟨τ, fun l => funext fun y => congr_fun hτ (l, y)⟩
  · -- the limit of the types of the pairs
    have := (hlim.comp fun y : γ ⊕ Fin m => (toLex (l, j), (l, y)))
      |>.conjOver_of_eventually (C := ∅) Subset.rfl (c := Sum.elim (f 0) (b 0)) (by
        rw [Ultrafilter.map_map]
        refine Filter.eventually_map.2 (.of_forall fun p => ?_)
        obtain ⟨τ, -, hτ⟩ := hf.conjOver 0 (p.2.2 (toLex (l, j)))
        exact ⟨(σ l).comp τ, fun _ hc => absurd hc (notMem_empty _), by
          rw [Equiv.comp_comp, hτ]
          rfl⟩)
    obtain ⟨τ, -, hτ⟩ := this
    exact ⟨τ, hτ⟩
  · -- a common solution gives a common solution for `k` of the formulas `φ(x; b j)`
    rintro ⟨x, hx⟩
    have h₄ := (hlim.realize_formula_iff ((φ.commonSolution s).relabel
      fun y : s × Fin m => (toLex (l, (y.1 : ℕ)), (l, Sum.inr y.2)))).1 (by
        rw [Formula.realize_relabel, Formula.realize_commonSolution]
        exact ⟨x, fun j => hx j j.2⟩)
    obtain ⟨p, hp, hp'⟩ :=
      ((Filter.eventually_map.1 h₄).and (h𝒱 (s.image fun j => toLex (l, j)))).exists
    rw [Formula.realize_relabel, Formula.realize_commonSolution] at hp
    obtain ⟨y, hy⟩ := hp
    have hmem {j : ℕ} (hj : j ∈ s) : toLex (l, j) ∈ p.1 := hp'.1 (Finset.mem_image_of_mem _ hj)
    refine hk (s.image fun j => p.2.2 (toLex (l, j))) ?_ ⟨(σ l).symm ∘ y, fun j hj => ?_⟩
    · rw [Finset.card_image_of_injOn, hs]
      exact fun i hi j hj hij =>
        congrArg (fun z => (ofLex z).2) (hp'.2.1.injOn (hmem hi) (hmem hj) hij)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      exact ((σ l).realize_sumElim_symm y _).2 (hy ⟨i, hi⟩)
  · -- the indices of two paths are ordered in the same way
    obtain ⟨τ, -, hτ⟩ := ha.exists_fixes (e := fun l => toLex (l, 0))
      (e' := fun l => toLex (l, η l)) fun l l' => by
        simp only [Prod.Lex.toLex_lt_toLex]
        refine or_congr_right ⟨fun h => absurd h.2 (lt_irrefl _), ?_⟩
        rintro ⟨rfl, h⟩
        exact absurd h (lt_irrefl _)
    exact ⟨τ, fun l => funext fun y => congr_fun (hτ l) (l, y)⟩

/-- **Inconsistent parameters along the sequence.** Let `𝕄` be a monster model of the NTP₂ theory
`T`, let `(e i)`, for `i ∈ ℤ`, be an indiscernible sequence of small tuples, and let `(f j, b j)`,
for `j ∈ ℕ`, be a sequence of pairs with `f 0 = e 0` that is indiscernible over the entries of all
`e i` with `i ≠ 0`. Suppose that no `k` of the formulas `φ(x; b j)` have a common solution. Then
there is a number `q` with the following property: for every number `N` there are tuples `b' l`, for
`l < N`, such that `(e l, b' l)` is conjugate to `(f 0, b 0)` for all `l`, and no `q` of the
formulas `φ(x; b' l)` have a common solution. -/
theorem exists_forall_exists_not_exists_realize (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T] {n m : ℕ}
    {φ : L.Formula (Fin n ⊕ Fin m)} {k : ℕ} {e : ℤ → γ → 𝕄} {f : ℕ → γ → 𝕄} {b : ℕ → Fin m → 𝕄}
    (h₀ : f 0 = e 0) (he : L.IsIndiscernibleSeq ∅ e)
    (hf : L.IsIndiscernibleSeq (entries e {0}ᶜ) fun j => Sum.elim (f j) (b j))
    (hk : ∀ s : Finset ℕ, s.card = k →
      ¬ ∃ a : Fin n → 𝕄, ∀ j ∈ s, φ.Realize (Sum.elim a (b j))) :
    ∃ q : ℕ, ∀ N : ℕ, ∃ b' : Fin N → Fin m → 𝕄,
      (∀ l : Fin N, ∃ σ : 𝕄 ≃[L] 𝕄, σ ∘ f 0 = e (l : ℕ) ∧ σ ∘ b 0 = b' l) ∧
      ∀ s : Finset (Fin N), s.card = q →
        ¬ ∃ a : Fin n → 𝕄, ∀ l ∈ s, φ.Realize (Sum.elim a (b' l)) := by
  classical
  -- the number `q` is a bound for the size of arrays
  obtain ⟨q, hq⟩ := hT.exists_forall_not_isArray φ k
  refine ⟨q, fun N => ?_⟩
  obtain ⟨g, ⟨τ, hτ⟩, h₂, h₃, h₄⟩ := exists_rows_of_pairs hT h₀ he hf hk N
  refine ⟨fun l => τ.symm ∘ g l 0 ∘ Sum.inr, fun l => ?_, fun s hs => ?_⟩
  · obtain ⟨ρ, hρ⟩ := h₂ l 0
    rw [Sum.comp_elim] at hρ
    refine ⟨τ.symm.comp ρ, ?_, ?_⟩
    · rw [Equiv.comp_comp, show ρ ∘ f 0 = g l 0 ∘ Sum.inl from congrArg (· ∘ Sum.inl) hρ, ← hτ,
        Equiv.symm_comp_comp]
    · rw [Equiv.comp_comp, show ρ ∘ b 0 = g l 0 ∘ Sum.inr from congrArg (· ∘ Sum.inr) hρ]
  · -- a common solution of `q` of the formulas gives an array of size `q`
    rintro ⟨x, hx⟩
    refine hq 𝕄 (fun i j => g (s.orderEmbOfFin hs i) j ∘ Sum.inr) ⟨fun i t ht => ?_, fun F => ?_⟩
    · rintro ⟨y, hy⟩
      exact h₃ _ (t.map Fin.valEmbedding) (by simpa using ht) ⟨y, fun j hj => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
        exact hy i hi⟩
    · obtain ⟨ρ, hρ⟩ := h₄ (Function.extend (s.orderEmbOfFin hs) (fun i => (F i : ℕ)) 0)
      refine ⟨ρ ∘ τ ∘ x, fun i => ?_⟩
      have h₅ : ρ ∘ g (s.orderEmbOfFin hs i) 0 ∘ Sum.inr =
          g (s.orderEmbOfFin hs i) (F i) ∘ Sum.inr := by
        rw [← Function.comp_assoc, hρ, (s.orderEmbOfFin hs).injective.extend_apply]
      have := ((ρ.comp τ).sameType _ φ).1 (hx _ (s.orderEmbOfFin_mem hs i))
      rwa [Sum.comp_elim, Equiv.comp_comp, Equiv.comp_comp, Equiv.comp_symm_comp, h₅] at this

end FirstOrder.Language
