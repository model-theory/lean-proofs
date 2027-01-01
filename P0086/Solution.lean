module

public import Formalized.P0086.Tame.BoundedTFAE
public import Formalized.P0086.Tame.DefectExample
public import Formalized.P0086.Tame.HahnSeries
public import Formalized.P0086.Tame.Main
public import Mathlib.Algebra.Field.ZMod
import Formalized.Common.NTP2
import Formalized.P0086.Tame.BoundedModels

/-!
# A tame valued field is NTP₂ if and only if its residue field is

The theorems of `P0086.Challenge` with their proofs. The definitions are repeated here, except for
the definition of NTP₂, which comes from `Formalized.Common.Forking`. The library describes a valued
field by its valuation ring, and it uses the structures of the library TauCeti, where the relation
symbol stands for "`y = a x` for some `a` in the valuation ring". This file shows that both
descriptions agree. The proofs of the theorems are in the files `Main`, `HahnSeries`, `BoundedTFAE`
and `DefectExample` of the directory `Formalized/P0086/Tame`. The comparison of the two files checks
that the definitions are the same as in `P0086.Challenge`.
-/

@[expose] public noncomputable section

universe u v w u₁ u₂

namespace P0086

open FirstOrder FirstOrder.Language HahnField TauCeti
open scoped HahnSeries WithZero

/-! ### Fields and valued fields as structures -/

/-- The theory of the field `K` in the language of rings: the set of all sentences that are true in
`K`. The symbols `+`, `·`, `-`, `0`, `1` have their usual meaning (`compatibleRingOfRing`). -/
def fieldTheory (K : Type u) [Field K] : Language.ring.Theory :=
  letI := Ring.compatibleRingOfRing K
  Language.ring.completeTheory K

/-- The relation symbol `≼`, with 2 arguments. -/
inductive ValRel : ℕ → Type
  | le : ValRel 2

/-- The **language of valued fields**: the union (`sum`) of the language of rings with the language
that has the relation symbol `≼` and no function symbols. -/
abbrev valuedFieldLang : Language := Language.ring.sum ⟨fun _ => Empty, ValRel⟩

/-- The field `K` with the valuation `v` as a structure: the symbols of the language of rings have
their usual meaning, and `x ≼ y` means that `v x ≤ v y`. In Lean, the two arguments are the entries
`x 0` and `x 1` of a pair `x`. The valuation ring is definable, because an element `z` belongs to it
if and only if `1 ≼ z`. (F.-V. Kuhlmann, *The algebra and model theory of tame valued fields*,
arXiv:1304.0194v2, page 2. There the two arguments have the other order, and there is one more
symbol, for the inverse.) -/
@[instance_reducible]
def valuedFieldStructure {K : Type u} [Field K] {Γ : Type w} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (v : AddValuation K (WithTop Γ)) : valuedFieldLang.Structure K :=
  letI := Ring.compatibleRingOfRing K
  letI : Language.Structure ⟨fun _ => Empty, ValRel⟩ K :=
    { funMap := fun f => f.elim
      RelMap := fun | .le, x => v (x 0) ≤ v (x 1) }
  Language.sumStructure _ _ K

/-- The theory of the valued field `(K, v)`: all sentences that are true in the structure above. -/
def valuedFieldTheory {K : Type u} [Field K] {Γ : Type w} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (v : AddValuation K (WithTop Γ)) : valuedFieldLang.Theory :=
  letI := valuedFieldStructure v
  valuedFieldLang.completeTheory K

/-! ### Tame valued fields -/

section

variable {K : Type u} [Field K] {Γ : Type w} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

/-- The **valuation ring** of `v`: the ring of the elements `x` of `K` with `v x ≥ 0`. -/
def valuationRing (v : AddValuation K (WithTop Γ)) : ValuationSubring K where
  carrier := {x | 0 ≤ v x}
  mul_mem' := fun {x y} (hx : 0 ≤ v x) (hy : 0 ≤ v y) =>
    (add_nonneg hx hy).trans_eq (v.map_mul x y).symm
  one_mem' := v.map_one.ge
  add_mem' := fun hx hy => v.map_le_add hx hy
  zero_mem' := le_top.trans_eq v.map_zero.symm
  neg_mem' := fun {x} (hx : 0 ≤ v x) => hx.trans_eq (v.map_neg x).symm
  mem_or_inv_mem' := fun x => by
    rcases le_total 0 (v x) with h | h
    · exact Or.inl h
    · right
      have hx : x ≠ 0 := by
        rintro rfl
        rw [v.map_zero] at h
        exact WithTop.coe_ne_top (top_le_iff.1 h)
      calc 0 = v x + v x⁻¹ := by rw [← v.map_mul, mul_inv_cancel₀ hx, v.map_one]
        _ ≤ 0 + v x⁻¹ := add_le_add h le_rfl
        _ = v x⁻¹ := zero_add _

/-- The **residue field** of `v`. -/
abbrev ResidueField (v : AddValuation K (WithTop Γ)) : Type u :=
  IsLocalRing.ResidueField (valuationRing v)

/-- Let `L` be an extension of the field `K`, and let `v` and `w` be valuations of `K` and `L`. The
valued field `(L, w)` is an **immediate extension** of `(K, v)` if `w` extends `v` and the value
group and the residue field remain the same. (Since the value group remains the same, one can take
the values of `w` in the group `Γ`.) -/
structure IsImmediateExtension {L : Type u₁} [Field L] [Algebra K L]
    (v : AddValuation K (WithTop Γ)) (w : AddValuation L (WithTop Γ)) : Prop where
  /-- The valuation `w` extends `v`. -/
  map_algebraMap : ∀ x : K, w (algebraMap K L x) = v x
  /-- Every value of an element of `L` is the value of an element of `K`. -/
  exists_eq : ∀ y : L, ∃ x : K, v x = w y
  /-- Every element of the valuation ring of `w` has the same residue as some element of `K`. -/
  exists_sub_pos : ∀ y : L, 0 ≤ w y → ∃ x : K, 0 < w (y - algebraMap K L x)

/-- The valued field `(K, v)` is **algebraically maximal**: if an algebraic extension of `K`, with
some valuation, is an immediate extension of `(K, v)`, then it is equal to `K`. -/
def IsAlgebraicallyMaximal (v : AddValuation K (WithTop Γ)) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (w : AddValuation L (WithTop Γ)),
    IsImmediateExtension v w → Function.Surjective (algebraMap K L)

/-- The valued field `(K, v)` is **tame**. If its residue field has the characteristic `0`, this
means that it is henselian. If its residue field has the characteristic `p > 0`, it means that the
valued field is algebraically maximal, that the value group is `p`-divisible, that is, every value
is the sum of `p` copies of a value, and that the residue field is perfect. (F.-V. Kuhlmann, *The
algebra and model theory of tame valued fields*, arXiv:1304.0194v2. The definition there, on page 2,
uses the finite extensions of `K`. By Theorem 3.2 there both are equivalent.) -/
def IsTameValuedField (v : AddValuation K (WithTop Γ)) : Prop :=
  (CharZero (ResidueField v) → HenselianLocalRing (valuationRing v)) ∧
    ∀ p : ℕ, p.Prime → CharP (ResidueField v) p →
      IsAlgebraicallyMaximal v ∧ (∀ x : K, ∃ y : K, v x = p • v y) ∧ PerfectField (ResidueField v)

end

/-! ### Extensions of a field -/

section

variable (K : Type u) [Field K]

/-- The **Artin–Schreier extensions** of a field `K` of characteristic `p`, in its algebraic
closure: the Galois extensions of degree `p`. -/
def artinSchreierExtensions (p : ℕ) : Set (IntermediateField K (AlgebraicClosure K)) :=
  {E | IsGalois K E ∧ Module.finrank K E = p}

/-- The field `K` is **bounded**: for every `n ≥ 1` it has only finitely many extensions of degree
`n` in its algebraic closure. -/
def IsBounded : Prop :=
  ∀ n : ℕ, n ≠ 0 →
    {E : IntermediateField K (AlgebraicClosure K) | Module.finrank K E = n}.Finite

end

/-! ### Valuations and valuation rings -/

section

variable {K : Type u} [Field K] {Γ : Type w} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

theorem mem_valuationRing {v : AddValuation K (WithTop Γ)} {x : K} :
    x ∈ valuationRing v ↔ 0 ≤ v x := Iff.rfl

/-- The valuation of the valuation ring of `v` is the valuation `v`, with the reversed order. -/
theorem valuation_valuationRing_le_iff (v : AddValuation K (WithTop Γ)) (x y : K) :
    (valuationRing v).valuation x ≤ (valuationRing v).valuation y ↔ v y ≤ v x := by
  have h : valuationRing v = (AddValuation.toValuation v).valuationSubring :=
    ValuationSubring.ext _ _ fun _ => Iff.rfl
  rw [h]
  exact ((AddValuation.toValuation v).isEquiv_valuation_valuationSubring x y).symm

theorem valuation_valuationRing_eq_iff (v : AddValuation K (WithTop Γ)) (x y : K) :
    (valuationRing v).valuation x = (valuationRing v).valuation y ↔ v x = v y := by
  rw [le_antisymm_iff, le_antisymm_iff, valuation_valuationRing_le_iff,
    valuation_valuationRing_le_iff, and_comm]

theorem valuation_valuationRing_lt_one_iff (v : AddValuation K (WithTop Γ)) (x : K) :
    (valuationRing v).valuation x < 1 ↔ 0 < v x := by
  rw [← map_one (valuationRing v).valuation, ← not_le, ← not_le, valuation_valuationRing_le_iff,
    v.map_one]

/-! ### The structures of the statement file and those of the library -/

/-- The language `valuedFieldLang` as a copy of the language of valued fields in TauCeti. -/
def toValLang : valuedFieldLang →ᴸ valLang where
  onFunction := fun
    | _, .inl f => .inl f
  onRelation := fun
    | _, .inr .le => .inr .dvd

/-- The language of valued fields in TauCeti as a copy of the language `valuedFieldLang`. -/
def ofValLang : valLang →ᴸ valuedFieldLang where
  onFunction := fun
    | _, .inl f => .inl f
  onRelation := fun
    | _, .inr .dvd => .inr .le

/-- In the structures of the library the relation symbol compares the values. -/
theorem relMap_valDvd_valuationRing_iff (v : AddValuation K (WithTop Γ)) (x : Fin 2 → K) :
    @Structure.RelMap valLang K (valuationRing v).valStructure 2 valDvd x ↔ v (x 0) ≤ v (x 1) := by
  rw [ValuationSubring.valStructure_relMap_valDvd_iff_exists]
  constructor
  · rintro ⟨a, ha, h⟩
    rw [← h, v.map_mul]
    exact le_add_of_nonneg_left ha
  · intro h
    rcases eq_or_ne (x 0) 0 with h0 | h0
    · rw [h0, v.map_zero, top_le_iff, v.top_iff] at h
      exact ⟨0, zero_mem _, by rw [h, zero_mul]⟩
    · refine ⟨x 1 / x 0, ?_, div_mul_cancel₀ _ h0⟩
      rw [← ValuationSubring.valuation_le_one_iff, map_div₀,
        div_le_one₀ (pos_iff_ne_zero.2 ((map_ne_zero _).2 h0))]
      exact (valuation_valuationRing_le_iff v _ _).2 h

/-- The theory of the valued field in the statement file is NTP₂ if and only if the theory of the
valued field in the library is. -/
theorem isNTP2_valuedFieldTheory_iff (v : AddValuation K (WithTop Γ)) :
    (valuedFieldTheory v).IsNTP2 ↔
      (letI := (valuationRing v).valStructure; valLang.completeTheory K).IsNTP2 := by
  let := valuedFieldStructure v
  let := (valuationRing v).valStructure
  have h1 : toValLang.IsExpansionOn K := by
    refine ⟨?_, ?_⟩
    · rintro n (f | f) x
      · exact congrFun ((valuationRing v).valStructure_funMap f) x
      · exact f.elim
    · rintro n (r | r) x
      · exact r.elim
      · cases r
        exact propext (relMap_valDvd_valuationRing_iff v x)
  have h2 : ofValLang.IsExpansionOn K := by
    refine ⟨?_, ?_⟩
    · rintro n (f | f) x
      · exact (congrFun ((valuationRing v).valStructure_funMap f) x).symm
      · exact f.elim
    · rintro n (r | r) x
      · exact r.elim
      · cases r
        exact (propext (relMap_valDvd_valuationRing_iff v x)).symm
  exact ⟨Theory.IsNTP2.completeTheory_of_isExpansionOn ofValLang,
    Theory.IsNTP2.completeTheory_of_isExpansionOn toValLang⟩

/-! ### Immediate extensions -/

/-- A valuation ring of an extension that gives an immediate extension comes from a valuation with
values in the same group. -/
theorem exists_isImmediateExtension {L : Type u₁} [Field L] [Algebra K L]
    {v : AddValuation K (WithTop Γ)} {W : ValuationSubring L}
    (h : (valuationRing v).IsImmediate W) :
    ∃ w : AddValuation L (WithTop Γ), IsImmediateExtension v w := by
  have hW (x y : K) : W.valuation (algebraMap K L x) ≤ W.valuation (algebraMap K L y) ↔
      v y ≤ v x := by
    rw [← valuation_valuationRing_le_iff, ← h.comap_eq, ValuationSubring.valuation_comap_le_iff]
  choose g hg using h.exists_valuation_eq
  have hgK (x : K) : v (g (algebraMap K L x)) = v x :=
    le_antisymm ((hW _ _).1 (hg _).ge) ((hW _ _).1 (hg _).le)
  have hgle (y z : L) : v (g y) ≤ v (g z) ↔ W.valuation z ≤ W.valuation y := by
    rw [← hW, hg, hg]
  have hg1 : v (g 1) = 0 := by rw [← map_one (algebraMap K L), hgK, v.map_one]
  have h0 (y : L) : 0 ≤ v (g y) ↔ W.valuation y ≤ 1 := by rw [← hg1, hgle, map_one]
  have h1 (y : L) : 0 < v (g y) ↔ W.valuation y < 1 := by
    rw [← hg1, ← not_le, hgle, map_one, not_le]
  let w : AddValuation L (WithTop Γ) := AddValuation.of (fun y => v (g y))
    (by rw [← map_zero (algebraMap K L), hgK, v.map_zero]) hg1
    (fun y z => by
      rw [min_le_iff, hgle, hgle]
      exact le_max_iff.1 (W.valuation.map_add y z))
    (fun y z => by
      rw [← v.map_mul]
      refine le_antisymm ((hW _ _).1 ?_) ((hW _ _).1 ?_) <;>
        rw [hg, map_mul, map_mul, map_mul, hg, hg])
  refine ⟨w, hgK, fun y => ⟨g y, rfl⟩, fun y hy => ?_⟩
  obtain ⟨x, hx⟩ := h.exists_valuation_sub_lt_one y ((W.valuation_le_one_iff y).1 ((h0 y).1 hy))
  exact ⟨x, (h1 _).2 hx⟩

/-- The valuation rings of an immediate extension. -/
theorem IsImmediateExtension.isImmediate {L : Type u₁} [Field L] [Algebra K L]
    {v : AddValuation K (WithTop Γ)} {w : AddValuation L (WithTop Γ)}
    (h : IsImmediateExtension v w) : (valuationRing v).IsImmediate (valuationRing w) where
  comap_eq := ValuationSubring.ext _ _ fun x => by
    rw [ValuationSubring.mem_comap, mem_valuationRing, mem_valuationRing, h.map_algebraMap]
  exists_valuation_eq y := by
    obtain ⟨x, hx⟩ := h.exists_eq y
    exact ⟨x, (valuation_valuationRing_eq_iff w _ _).2 ((h.map_algebraMap x).trans hx)⟩
  exists_valuation_sub_lt_one y hy := by
    obtain ⟨x, hx⟩ := h.exists_sub_pos y hy
    exact ⟨x, (valuation_valuationRing_lt_one_iff w _).2 hx⟩

/-- A tame valued field in the sense of the statement file is tame in the sense of the library. -/
theorem IsTameValuedField.isTame {v : AddValuation K (WithTop Γ)} (hv : IsTameValuedField v) :
    (valuationRing v).IsTame where
  henselianLocalRing := hv.1
  isAlgebraicallyMaximal p hp hc L _ _ _ W hW := by
    obtain ⟨w, hw⟩ := exists_isImmediateExtension hW
    exact (hv.2 p hp hc).1 L w hw
  exists_pow_eq p hp hc γ := by
    obtain ⟨x, rfl⟩ := (valuationRing v).valuation_surjective γ
    obtain ⟨y, hy⟩ := (hv.2 p hp hc).2.1 x
    refine ⟨(valuationRing v).valuation y, ?_⟩
    rw [← map_pow, valuation_valuationRing_eq_iff, v.map_pow, hy]
  perfectField p hp hc := (hv.2 p hp hc).2.2

/-- A valuation ring whose value group is isomorphic to the ordered group `Γ` comes from a valuation
with the value group `Γ`. -/
theorem exists_valuationRing_eq {V : ValuationSubring K} (e : V.ValueGroup ≃*o Γᵐ⁰) :
    ∃ v : AddValuation K (WithTop Γ), (∀ γ : Γ, ∃ x : K, v x = γ) ∧ valuationRing v = V := by
  classical
  have he (x : K) (hx : x ≠ 0) : e (V.valuation x) ≠ 0 :=
    (map_ne_zero e).2 ((map_ne_zero _).2 hx)
  let f (x : K) : WithTop Γ := if x = 0 then ⊤ else ((-WithZero.log (e (V.valuation x)) : Γ) : _)
  have hf0 : f 0 = ⊤ := ite_eq_left rfl
  have hf (x : K) (hx : x ≠ 0) : f x = ((-WithZero.log (e (V.valuation x)) : Γ) : WithTop Γ) :=
    ite_eq_right hx
  have hf1 : f 1 = 0 := by
    rw [hf 1 one_ne_zero, map_one, map_one, WithZero.log_one, neg_zero, WithTop.coe_zero]
  have hfle (x y : K) : f x ≤ f y ↔ V.valuation y ≤ V.valuation x := by
    rcases eq_or_ne y 0 with rfl | hy
    · rw [hf0, map_zero]
      exact iff_of_true le_top zero_le
    rcases eq_or_ne x 0 with rfl | hx
    · rw [hf0, top_le_iff, map_zero, nonpos_iff_eq_zero, map_eq_zero, hf y hy]
      exact iff_of_false (WithTop.coe_ne_top) hy
    · rw [hf x hx, hf y hy, WithTop.coe_le_coe, neg_le_neg_iff,
        WithZero.log_le_log (he y hy) (he x hx), map_le_map_iff e]
  let v : AddValuation K (WithTop Γ) := AddValuation.of f hf0 hf1
    (fun x y => by
      rw [min_le_iff, hfle, hfle]
      exact le_max_iff.1 (V.valuation.map_add x y))
    (fun x y => by
      rcases eq_or_ne x 0 with rfl | hx
      · rw [zero_mul, hf0, top_add]
      rcases eq_or_ne y 0 with rfl | hy
      · rw [mul_zero, hf0, add_top]
      · rw [hf _ (mul_ne_zero hx hy), hf x hx, hf y hy, map_mul, map_mul,
          WithZero.log_mul (he x hx) (he y hy), neg_add, WithTop.coe_add])
  refine ⟨v, fun γ => ?_, ValuationSubring.ext _ _ fun x => ?_⟩
  · obtain ⟨x, hx⟩ := V.valuation_surjective (e.symm (WithZero.exp (-γ)))
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero, eq_comm, map_eq_zero] at hx
      exact WithZero.exp_ne_zero hx
    refine ⟨x, (hf x hx0).trans ?_⟩
    rw [hx, OrderMonoidIso.apply_symm_apply, WithZero.log_exp, neg_neg]
  · change 0 ≤ f x ↔ _
    rw [← hf1, hfle, map_one, V.valuation_le_one_iff]

end

/-! ### The theorems -/

theorem isNTP2_valuedField_iff_residueField {K : Type u} [Field K] {Γ : Type w} [AddCommGroup Γ]
    [LinearOrder Γ] [IsOrderedAddMonoid Γ] (v : AddValuation K (WithTop Γ))
    (hv : IsTameValuedField v) :
    (valuedFieldTheory v).IsNTP2 ↔ (fieldTheory (ResidueField v)).IsNTP2 := by
  let := Ring.compatibleRingOfRing (ResidueField v)
  exact (isNTP2_valuedFieldTheory_iff v).trans (isNTP2_iff_of_isTame hv.isTame)

theorem tfae_isNTP2_hahnSeries (Γ : Type w) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (F : Type u) [Field F] [Finite F] (p : ℕ) [CharP F p] :
    List.TFAE [
      (fieldTheory F⟦Γ⟧).IsNTP2,
      (valuedFieldTheory (HahnSeries.addVal Γ F)).IsNTP2,
      ∀ γ : Γ, ∃ δ : Γ, p • δ = γ] := by
  let := Ring.compatibleRingOfRing F⟦Γ⟧
  have h : valuationRing (HahnSeries.addVal Γ F) = hahnSeriesRing Γ F :=
    ValuationSubring.ext _ _ fun x => by
      rw [mem_valuationRing, mem_hahnSeriesRing_iff, HahnSeries.addVal_apply]
      exact HahnSeries.zero_le_orderTop_iff_support
  have h1 : (valuedFieldTheory (HahnSeries.addVal Γ F)).IsNTP2 ↔ (hahnSeriesTheory Γ F).IsNTP2 := by
    rw [isNTP2_valuedFieldTheory_iff, h]
    rfl
  rw [h1]
  exact tfae_isNTP2_hahnSeriesTheory Γ F p

theorem tfae_isNTP2_isBounded {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    [PerfectField K] {Γ : Type w} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    [Nontrivial Γ] [Archimedean Γ] (hΓ : ∀ n : ℕ, n ≠ 0 → ∀ γ : Γ, ∃ δ : Γ, n • δ = γ)
    (v : AddValuation K (WithTop Γ)) (hv : ∀ γ : Γ, ∃ x : K, v x = γ)
    [HenselianLocalRing (valuationRing v)] [Finite (ResidueField v)] :
    List.TFAE [
      (valuedFieldTheory v).IsNTP2,
      (fieldTheory K).IsNTP2,
      ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
        (artinSchreierExtensions L p).Finite,
      IsBounded K] := by
  let := Ring.compatibleRingOfRing K
  -- the value group is not zero, divisible and archimedean
  have hV : valuationRing v ≠ ⊤ := by
    intro htop
    obtain ⟨γ, hγ⟩ := exists_lt (0 : Γ)
    obtain ⟨x, hx⟩ := hv γ
    have h1 : x ∈ valuationRing v := htop ▸ ValuationSubring.mem_top x
    rw [mem_valuationRing, hx, ← WithTop.coe_zero, WithTop.coe_le_coe] at h1
    exact h1.not_gt hγ
  have hdiv (n : ℕ) (hn : n ≠ 0) (γ : (valuationRing v).ValueGroup) : ∃ δ, δ ^ n = γ := by
    obtain ⟨x, rfl⟩ := (valuationRing v).valuation_surjective γ
    have h1 : ∃ y : K, v (y ^ n) = v x := by
      rcases eq_or_ne x 0 with rfl | hx
      · exact ⟨0, by rw [zero_pow hn]⟩
      · obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.1 (v.ne_top_iff.2 hx)
        obtain ⟨δ, rfl⟩ := hΓ n hn γ
        obtain ⟨y, hy⟩ := hv δ
        exact ⟨y, by rw [v.map_pow, hy, ← hγ, WithTop.coe_nsmul]⟩
    obtain ⟨y, hy⟩ := h1
    exact ⟨(valuationRing v).valuation y, by rw [← map_pow, valuation_valuationRing_eq_iff, hy]⟩
  have : MulArchimedean (valuationRing v).ValueGroup := by
    refine Tame.mulArchimedean_valueGroup_iff.2 fun x y hy => ?_
    rw [← map_one (valuationRing v).valuation, ← not_le, valuation_valuationRing_le_iff, v.map_one,
      not_le] at hy
    have h1 : ∃ n : ℕ, v (y ^ n) ≤ v x := by
      rcases eq_or_ne x 0 with rfl | hx
      · exact ⟨0, by rw [v.map_zero]; exact le_top⟩
      · obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.1 (v.ne_top_iff.2 hx)
        obtain ⟨δ, hδ⟩ := WithTop.ne_top_iff_exists.1 (hy.trans_le le_top).ne
        rw [← hδ, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hy
        obtain ⟨n, hn⟩ := Archimedean.arch (-γ) (neg_pos.2 hy)
        refine ⟨n, ?_⟩
        rw [v.map_pow, ← hδ, ← hγ, ← WithTop.coe_nsmul, WithTop.coe_le_coe]
        rwa [neg_nsmul, neg_le_neg_iff] at hn
    obtain ⟨n, hn⟩ := h1
    exact ⟨n, by rw [← map_pow]; exact (valuation_valuationRing_le_iff v _ _).2 hn⟩
  have h := tfae_isNTP2_of_finite_residueField p (valuationRing v) hV hdiv
  rw [← isNTP2_valuedFieldTheory_iff] at h
  exact h

theorem exists_isNTP2_not_isTame (p : ℕ) [Fact p.Prime] :
    ∃ (K : Type) (_ : Field K) (v : AddValuation K (WithTop ℚ)), CharP K p ∧ PerfectField K ∧
      HenselianLocalRing (valuationRing v) ∧ Nonempty (ResidueField v ≃+* ZMod p) ∧
      (∀ γ : ℚ, ∃ x : K, v x = γ) ∧ (valuedFieldTheory v).IsNTP2 ∧
      {E ∈ artinSchreierExtensions K p |
        ∃ w : AddValuation E (WithTop ℚ), IsImmediateExtension v w}.ncard = p ∧
      ¬ IsTameValuedField v := by
  obtain ⟨K, _, V, h1, h2, h3, h4, ⟨e⟩, h5, h6, h7⟩ := exists_isNTP2_and_not_isTame p
  obtain ⟨v, hv, rfl⟩ := exists_valuationRing_eq e
  refine ⟨K, inferInstance, v, h1, h2, h3, h4, hv, (isNTP2_valuedFieldTheory_iff v).2 h5, ?_,
    fun h => h7 h.isTame⟩
  refine Eq.trans (congrArg Set.ncard ?_) h6
  ext E
  refine and_assoc.trans (and_congr_right fun _ => and_congr_right fun _ => ?_)
  exact ⟨fun ⟨_, hw⟩ => ⟨_, hw.isImmediate⟩, fun ⟨_, hW⟩ => exists_isImmediateExtension hW⟩

end P0086
