module

public import Formalized.Common.StrictOrder
public import Formalized.Vendor.PaperLib.ModelTheory.Stability
import Formalized.Common.Monster
import Formalized.Common.SaturatedReduct

/-!
# The strict order property and the strong order properties

The strict order property (SOP) is defined in `Formalized.Common.StrictOrder`. Here we define the
strong order properties, for a formula `φ(x; y)` whose variables are divided into the tuples `x` and
`y`, in the usual way, and compare the two notions. See S. Shelah, *Toward classifying unstable
theories*, Ann. Pure Appl. Logic 80 (1996), Section 2.

* `FirstOrder.Language.Theory.HasStrongOrderProperty`: the property SOPₙ of a formula `φ(x; y)`,
  where `x` and `y` have the same length. There is an infinite sequence `b₀, b₁, …` such that
  `φ(bᵢ; bⱼ)` holds for all `i < j`, but there is no directed cycle of length `n`, that is, no
  tuples `a₀, …, aₙ₋₁` such that `φ(a₀; a₁), φ(a₁; a₂), …, φ(aₙ₋₁; a₀)` hold.
* `FirstOrder.Language.Theory.IsStable.isNSOP`, `FirstOrder.Language.Theory.IsNSOP.of_not`: stable
  theories are NSOP, and a theory that does not have SOPₙ for some `n ≥ 3` is NSOP. These two
  well-known facts are not used in the proof of the main theorem. They connect the definitions.
* `FirstOrder.Language.Theory.IsNSOP.completeTheory_of_isExpansionOn`: NSOP passes to reducts.

Simple theories and NTP₂ theories are defined in `Formalized.Common.Forking`.
-/

@[expose] public section

universe u v w w' u₁ u₂

open Cardinal

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-! ### Definitions -/

/-- The formula `φ(x; y)`, where `x` and `y` have the same length, has the **`n`-strong order
property** SOPₙ in `M`: there are tuples `b₀, b₁, …` such that `φ(bᵢ; bⱼ)` holds for all `i < j`,
but there is no directed cycle of length `n`. A cycle is given as a sequence `a₀, a₁, …` with
`aₙ = a₀`. -/
def Formula.HasStrongOrderPropertyIn (φ : L.Formula (α ⊕ α)) (n : ℕ) (M : Type w)
    [L.Structure M] : Prop :=
  (∃ b : ℕ → α → M, ∀ i j, i < j → φ.Realize (Sum.elim (b i) (b j))) ∧
    ¬ ∃ a : ℕ → α → M, a n = a 0 ∧ ∀ i < n, φ.Realize (Sum.elim (a i) (a (i + 1)))

namespace Theory

variable (T : L.Theory)

/-- The theory `T` has the **`n`-strong order property** SOPₙ: some formula `φ(x; y)` in finitely
many variables has it in a model of `T`. (This property is considered for `n ≥ 3`. For `n = 1` and
`n = 2` it is not the property that is called SOP₁ or SOP₂ in the literature; for SOP₁ see
`Theory.HasSOPOne`.) -/
def HasStrongOrderProperty (n : ℕ) : Prop :=
  ∃ (m : ℕ) (φ : L.Formula (Fin m ⊕ Fin m)) (M : Type (max u v)) (_ : L.Structure M)
    (_ : Nonempty M) (_ : M ⊨ T), φ.HasStrongOrderPropertyIn n M

end Theory

/-! ### Elementary extensions -/

/-- The strict order property passes to elementary extensions. -/
theorem Formula.HasStrictOrderPropertyIn.of_elementaryEmbedding [Finite α]
    {φ : L.Formula (α ⊕ β)} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (h : φ.HasStrictOrderPropertyIn M) (e : M ↪ₑ[L] N) : φ.HasStrictOrderPropertyIn N := by
  obtain ⟨b, hb⟩ := h
  refine ⟨fun i => e ∘ b i, fun i j hij => ?_⟩
  rw [← Formula.realize_ssubset, ← Sum.comp_elim, e.map_formula, Formula.realize_ssubset]
  exact hb i j hij

/-! ### Relations to other properties -/

/-- A formula with the strict order property has the order property: we choose `aᵢ` in the set
`φ(M; bᵢ₊₁)`, but not in the set `φ(M; bᵢ)`. -/
theorem Formula.HasStrictOrderPropertyIn.hasOrderPropertyIn {φ : L.Formula (α ⊕ β)} {M : Type w}
    [L.Structure M] (h : φ.HasStrictOrderPropertyIn M) : φ.HasOrderPropertyIn M := by
  obtain ⟨b, hb⟩ := h
  choose a ha ha' using fun i => Set.exists_of_ssubset (hb i (i + 1) i.lt_succ_self)
  have hmono : Monotone fun i => {x : α → M | φ.Realize (Sum.elim x (b i))} :=
    monotone_nat_of_le_succ fun i => (hb i (i + 1) i.lt_succ_self).subset
  exact ⟨a, b, fun i j => ⟨fun h => not_le.1 fun hij => ha' i (hmono hij h),
    fun hij => hmono (Nat.succ_le_of_lt hij) (ha i)⟩⟩

/-- Stable theories are NSOP. -/
theorem Theory.IsStable.isNSOP {T : L.Theory} (h : T.IsStable) : T.IsNSOP :=
  fun m n φ ⟨M, h₁, h₂, h₃, hφ⟩ => h m n φ ⟨M, h₁, h₂, h₃, hφ.hasOrderPropertyIn⟩

/-- The strict order property implies all strong order properties, because the strict inclusion of
the sets `φ(M; y)` has no directed cycles. -/
theorem Formula.HasStrictOrderPropertyIn.hasStrongOrderPropertyIn [Finite α]
    {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M] (h : φ.HasStrictOrderPropertyIn M) {n : ℕ}
    (hn : 1 ≤ n) : φ.ssubset.HasStrongOrderPropertyIn n M := by
  obtain ⟨b, hb⟩ := h
  refine ⟨⟨b, fun i j hij => Formula.realize_ssubset.2 (hb i j hij)⟩, ?_⟩
  rintro ⟨a, ha, h⟩
  have key : ∀ i < n, {x : α → M | φ.Realize (Sum.elim x (a 0))} ⊂
      {x | φ.Realize (Sum.elim x (a (i + 1)))} := by
    intro i
    induction i with
    | zero => exact fun hi => Formula.realize_ssubset.1 (h 0 hi)
    | succ i ih =>
      exact fun hi => (ih (by omega)).trans (Formula.realize_ssubset.1 (h (i + 1) hi))
  have := key (n - 1) (by omega)
  rw [Nat.sub_add_cancel hn, ha] at this
  exact this.ne rfl

/-- A theory that does not have the property SOPₙ, for some `n ≥ 1` in the sense of
`Theory.HasStrongOrderProperty`, is NSOP. -/
theorem Theory.IsNSOP.of_not {T : L.Theory} {n : ℕ} (hn : 1 ≤ n)
    (h : ¬ T.HasStrongOrderProperty n) : T.IsNSOP :=
  fun _ r _ ⟨M, h₁, h₂, h₃, hφ⟩ => h ⟨r, _, M, h₁, h₂, h₃, hφ.hasStrongOrderPropertyIn hn⟩

/-! ### Larger theories and reducts -/

/-- A theory that contains an NSOP theory is NSOP. -/
theorem Theory.IsNSOP.mono {T T' : L.Theory} (h : T.IsNSOP) (hT : T ⊆ T') : T'.IsNSOP := by
  rintro m n φ ⟨M, _, _, hM, hφ⟩
  exact h m n φ ⟨M, inferInstance, inferInstance, hM.mono hT, hφ⟩

/-- **NSOP passes to reducts.** Let `M` be a structure for the language `L'`, and also for the
language `L`, whose symbols are interpreted by means of the map `f : L → L'` of languages. If the
complete theory of `M` in the language `L'` is NSOP, then so is its complete theory in the language
`L`. -/
theorem Theory.IsNSOP.completeTheory_of_isExpansionOn {L L' : Language.{0, 0}} (f : L →ᴸ L')
    {M : Type} [Nonempty M] [L.Structure M] [L'.Structure M] [f.IsExpansionOn M]
    (h : (L'.completeTheory M).IsNSOP) : (L.completeTheory M).IsNSOP := by
  rintro m n φ ⟨N, _, _, _, hφ⟩
  -- a saturated elementary extension of `M` in the language `L'`, into which `N` embeds
  let κ : Cardinal.{0} := Order.succ (max ℵ₀ #N)
  obtain ⟨𝕄, _, ⟨e⟩, h𝕄⟩ := exists_isMonster.{0, 0, 0, 0} (L := L') M κ
  have hκ : ℵ₀ ≤ κ := (le_max_left _ _).trans (Order.lt_succ _).le
  let : L.Structure 𝕄 := f.reduct 𝕄
  have : f.IsExpansionOn 𝕄 := LHom.isExpansionOn_reduct f 𝕄
  have : Nonempty 𝕄 := Nonempty.map e inferInstance
  have hM𝕄 : M ≅[L] 𝕄 := elementarilyEquivalent_iff.2 fun θ => by
    rw [← f.realize_onSentence M θ, ← f.realize_onSentence 𝕄 θ]
    exact e.elementarilyEquivalent.realize_sentence _
  have hNM : N ≅[L] M := (completeTheory.isComplete L M).models_elementarily_equivalent N M
  obtain ⟨g⟩ := (h𝕄.isSaturated.of_isExpansionOn f hκ).exists_elementaryEmbedding hκ
    (N := N) (by simp [κ]) (hNM.trans hM𝕄)
  have h𝕄' : 𝕄 ⊨ L'.completeTheory M := e.elementarilyEquivalent.theory_model_iff.1 inferInstance
  refine h m n (f.onFormula φ) ⟨𝕄, inferInstance, inferInstance, h𝕄', ?_⟩
  simpa only [Formula.HasStrictOrderPropertyIn, LHom.realize_onFormula] using
    hφ.of_elementaryEmbedding g

end FirstOrder.Language
