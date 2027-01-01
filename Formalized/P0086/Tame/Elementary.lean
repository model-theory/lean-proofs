module

public import Formalized.Common.GermValuation
public import Formalized.Common.UniformlyDefinableOver
public import Formalized.Common.ValuedFieldEmbedding
public import Formalized.P0086.Tame.Minima

/-!
# P0086: tameness is an elementary property

We show that tameness passes from a valued field `(K, V)` to every elementarily equivalent valued
field (`ValuationSubring.IsTame.of_elementarilyEquivalent`) and to the ultrapowers of `(K, V)`
(`ValuationSubring.IsTame.germ`). We use the characterization of tame fields by minimal values of
polynomials (`ValuationSubring.isTame_iff_hasMinima`).
-/

@[expose] public section

open Filter FirstOrder FirstOrder.Language IsLocalRing Polynomial TauCeti

universe u w

namespace ValuationSubring

/-- The residue characteristic is `p` if and only if the value of `p` is less than `1`. -/
theorem charP_residueField_iff {K : Type*} [Field K] {V : ValuationSubring K} {p : ℕ}
    (hp : p.Prime) : CharP (ResidueField V) p ↔ V.valuation (p : K) < 1 := by
  rw [CharP.charP_iff_prime_eq_zero hp, ← map_natCast (residue V), residue_eq_zero_iff]
  exact V.valuation_lt_one_iff (p : V)

/-- Divisibility of the value group and perfectness of the residue field in terms of elements. -/
theorem isPerfectDivisible_iff {K : Type*} [Field K] {V : ValuationSubring K} :
    V.IsPerfectDivisible ↔ ∀ p : ℕ, p.Prime → V.valuation (p : K) < 1 →
      (∀ x : K, ∃ y : K, V.valuation (y ^ p) = V.valuation x) ∧
        ∀ x ∈ V, ∃ y ∈ V, V.valuation (y ^ p - x) < 1 := by
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  rw [charP_residueField_iff hp]
  refine forall_congr' fun hchar => ?_
  have : Fact p.Prime := ⟨hp⟩
  have := (charP_residueField_iff hp).2 hchar
  have : ExpChar (ResidueField V) p := .prime hp
  refine and_congr ⟨fun h x => ?_, fun h γ => ?_⟩ ⟨fun h x hx => ?_, fun h => ?_⟩
  · obtain ⟨δ, hδ⟩ := h (V.valuation x)
    obtain ⟨y, rfl⟩ := V.valuation_surjective δ
    exact ⟨y, by rw [map_pow, hδ]⟩
  · obtain ⟨x, rfl⟩ := V.valuation_surjective γ
    obtain ⟨y, hy⟩ := h x
    exact ⟨V.valuation y, by rw [← map_pow, hy]⟩
  · obtain ⟨z, hz⟩ := surjective_frobenius (ResidueField V) p (residue V ⟨x, hx⟩)
    obtain ⟨y, rfl⟩ := residue_surjective z
    rw [frobenius_def, ← map_pow, residue_eq_residue_iff] at hz
    exact ⟨y, y.2, hz⟩
  · have : PerfectRing (ResidueField V) p := PerfectRing.ofSurjective _ p fun z => by
      obtain ⟨x, rfl⟩ := residue_surjective z
      obtain ⟨y, hy, hyx⟩ := h x x.2
      refine ⟨residue V ⟨y, hy⟩, ?_⟩
      rw [frobenius_def, ← map_pow, residue_eq_residue_iff]
      exact hyx
    exact PerfectRing.toPerfectField (ResidueField V) p

/-! ### Ultrapowers -/

section Germ

variable {K : Type*} [Field K] {V : ValuationSubring K} {ι : Type*} {D : Ultrafilter ι}

theorem HasMinima.germ (h : V.HasMinima) : (V.germ D).HasMinima := by
  intro f
  -- the polynomial `f` is the germ of a family of polynomials
  choose c hc using fun k => Quotient.exists_rep (f.coeff k)
  let F (i : ι) : K[X] := ∑ k ∈ Finset.range (f.natDegree + 1), monomial k (c k i)
  have hF (a : ι → K) : f.eval (a : (D : Filter ι).Germ K) =
      ((fun i => (F i).eval (a i) : ι → K) : (D : Filter ι).Germ K) := by
    have h1 (i : ι) : (F i).eval (a i) = ∑ k ∈ Finset.range (f.natDegree + 1), c k i * a i ^ k := by
      rw [eval_finsetSum]
      exact Finset.sum_congr rfl fun k _ => eval_monomial
    simp only [h1]
    rw [eval_eq_sum_range]
    have h2 (s : Finset ℕ) : ((fun i => ∑ k ∈ s, c k i * a i ^ k : ι → K) : (D : Filter ι).Germ K) =
        ∑ k ∈ s, ((c k : ι → K) : (D : Filter ι).Germ K) * (a : (D : Filter ι).Germ K) ^ k := by
      have h3 := map_sum (Germ.coeRingHom (D : Filter ι)) (fun k => (c k * a ^ k : ι → K)) s
      simp only [map_mul, map_pow] at h3
      have h4 : (fun i => ∑ k ∈ s, c k i * a i ^ k) = ∑ k ∈ s, c k * a ^ k := by
        funext i
        simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply]
      rw [h4]
      exact h3
    rw [h2]
    exact Finset.sum_congr rfl fun k _ => by rw [← hc k]; rfl
  choose a haV ha using fun i => h (F i)
  refine ⟨(a : (D : Filter ι).Germ K), Eventually.of_forall haV,
    fun b => b.inductionOn fun b hb => ?_⟩
  rw [hF, hF, valuation_germ_le_iff]
  filter_upwards [hb] with i hi using ha i (b i) hi

theorem IsPerfectDivisible.germ (h : V.IsPerfectDivisible) : (V.germ D).IsPerfectDivisible := by
  rw [isPerfectDivisible_iff] at h ⊢
  intro p hp hchar
  have h1 : V.valuation (p : K) < 1 := by
    have h2 : (V.germ D).valuation ((fun _ => (p : K) : ι → K) : (D : Filter ι).Germ K) <
        (V.germ D).valuation ((fun _ => (1 : K) : ι → K) : (D : Filter ι).Germ K) := by
      have h3 : (V.germ D).valuation ((1 : (D : Filter ι).Germ K)) = 1 := map_one _
      exact hchar.trans_eq h3.symm
    rw [valuation_germ_lt_iff] at h2
    obtain ⟨i, hi⟩ := h2.exists
    rwa [map_one] at hi
  obtain ⟨h2, h3⟩ := h p hp h1
  constructor
  · intro x
    induction x using Filter.Germ.inductionOn with | _ x => ?_
    choose y hy using fun i => h2 (x i)
    refine ⟨(y : (D : Filter ι).Germ K), le_antisymm ?_ ?_⟩
    · exact (valuation_germ_le_iff V).2 (Eventually.of_forall fun i => (hy i).le)
    · exact (valuation_germ_le_iff V).2 (Eventually.of_forall fun i => (hy i).ge)
  · intro x
    induction x using Filter.Germ.inductionOn with | _ x => ?_
    intro hx
    choose! y hyV hy using h3
    refine ⟨((fun i => y (x i) : ι → K) : (D : Filter ι).Germ K), ?_, ?_⟩
    · filter_upwards [hx] with i hi using hyV _ hi
    · have h4 : (V.germ D).valuation
          ((fun i => y (x i) ^ p - x i : ι → K) : (D : Filter ι).Germ K) <
          (V.germ D).valuation ((fun _ => (1 : K) : ι → K) : (D : Filter ι).Germ K) := by
        rw [valuation_germ_lt_iff]
        filter_upwards [hx] with i hi
        rw [map_one]
        exact hy _ hi
      exact h4.trans_eq (map_one (V.germ D).valuation)

/-- **Ultrapowers of tame fields are tame.** -/
theorem IsTame.germ {K : Type u} [Field K] {V : ValuationSubring K} (hV : V.IsTame) {ι : Type u}
    (D : Ultrafilter ι) : (V.germ D).IsTame := by
  rw [isTame_iff_hasMinima] at hV ⊢
  exact ⟨hV.1.germ, hV.2.germ⟩

end Germ

end ValuationSubring

/-! ### Uniformly definable properties of valued fields -/

namespace P0086.Tame

/-- The valued fields in a fixed universe. -/
structure ValuedFieldType where
  /-- The field. -/
  carrier : Type w
  /-- The operations of the field. -/
  [field : Field carrier]
  /-- The valuation ring. -/
  ring : ValuationSubring carrier

namespace ValuedFieldType

attribute [instance] field

instance (F : ValuedFieldType.{w}) : valLang.Structure F.carrier := F.ring.valStructure

/-- A property of tuples in valued fields is *definable* if one formula expresses it in all valued
fields. -/
def Definable {α : Type*} (P : ∀ F : ValuedFieldType.{w}, (α → F.carrier) → Prop) : Prop :=
  valLang.UniformlyDefinableOver (fun _ => (Empty.elim : Empty → _)) P

/-- The comparison of the values of two polynomials is definable. -/
theorem definable_valuation_le {α : Type*} (P Q : MvPolynomial α ℤ) :
    Definable.{w} fun F v => F.ring.valuation (MvPolynomial.aeval v P) ≤
      F.ring.valuation (MvPolynomial.aeval v Q) := by
  obtain ⟨θ, -, hθ⟩ := ValuationSubring.exists_isQF_realize_iff_valuation_le.{_, w} P Q
  exact (UniformlyDefinableOver.of_formula' θ).congr fun F v => hθ F.carrier F.ring v

/-- The strict comparison of the values of two polynomials is definable. -/
theorem definable_valuation_lt {α : Type*} (P Q : MvPolynomial α ℤ) :
    Definable.{w} fun F v => F.ring.valuation (MvPolynomial.aeval v P) <
      F.ring.valuation (MvPolynomial.aeval v Q) :=
  (definable_valuation_le Q P).not.congr fun _ _ => not_le

/-- A definable property without free variables passes to elementarily equivalent valued fields. -/
theorem Definable.iff_of_elementarilyEquivalent {P : ValuedFieldType.{w} → Prop}
    (h : Definable (α := Empty) fun F _ => P F) {F G : ValuedFieldType.{w}}
    (hFG : valLang.ElementarilyEquivalent F.carrier G.carrier) : P F ↔ P G := by
  obtain ⟨φ, hφ⟩ := h
  have key (F : ValuedFieldType.{w}) :
      F.carrier ⊨ (φ.relabel (Sum.elim id id : Empty ⊕ Empty → Empty) : valLang.Sentence) ↔
        P F := by
    refine Iff.trans ?_ (hφ F Empty.elim)
    rw [Sentence.Realize, Formula.realize_relabel]
    refine iff_of_eq (congrArg φ.Realize (funext ?_))
    rintro (x | x) <;> exact x.elim
  rw [← key F, ← key G]
  exact hFG.realize_sentence _

open MvPolynomial in
/-- It is a definable property that all polynomials of degree at most `n` take a minimal value on
the valuation ring. -/
theorem definable_exists_forall_eval_le (n : ℕ) : Definable.{w} (α := Empty) fun F _ =>
    ∀ c : Fin (n + 1) → F.carrier, ∃ a : Unit → F.carrier, F.ring.valuation (a ()) ≤ 1 ∧
      ∀ b : Unit → F.carrier, F.ring.valuation (b ()) ≤ 1 →
        F.ring.valuation (∑ i, c i * a () ^ (i : ℕ)) ≤
          F.ring.valuation (∑ i, c i * b () ^ (i : ℕ)) := by
  let P : MvPolynomial ((Fin (n + 1) ⊕ Unit) ⊕ Unit) ℤ :=
    ∑ i : Fin (n + 1), X (Sum.inl (Sum.inl i)) * X (Sum.inl (Sum.inr ())) ^ (i : ℕ)
  let Q : MvPolynomial ((Fin (n + 1) ⊕ Unit) ⊕ Unit) ℤ :=
    ∑ i : Fin (n + 1), X (Sum.inl (Sum.inl i)) * X (Sum.inr ()) ^ (i : ℕ)
  have h1 := ((definable_valuation_le.{w} (X (Sum.inr ())) 1).imp
    (definable_valuation_le.{w} P Q)).forall_tuple
  have h2 := ((definable_valuation_le.{w} (X (Sum.inr ()) : MvPolynomial (Fin (n + 1) ⊕ Unit) ℤ)
    1).and h1).exists_tuple
  refine (h2.relabel (Sum.inr : Fin (n + 1) → Empty ⊕ Fin (n + 1))).forall_tuple.congr
    fun F v => forall_congr' fun c => exists_congr fun a => ?_
  simp [P, Q]

open MvPolynomial in
/-- The conditions of `ValuationSubring.isPerfectDivisible_iff` are definable. -/
theorem definable_isPerfectDivisible (p : ℕ) : Definable.{w} (α := Empty) fun F _ =>
    F.ring.valuation (p : F.carrier) < 1 →
      (∀ x : Unit → F.carrier, ∃ y : Unit → F.carrier,
        F.ring.valuation (y () ^ p) = F.ring.valuation (x ())) ∧
      ∀ x : Unit → F.carrier, F.ring.valuation (x ()) ≤ 1 → ∃ y : Unit → F.carrier,
        F.ring.valuation (y ()) ≤ 1 ∧ F.ring.valuation (y () ^ p - x ()) < 1 := by
  let Y : MvPolynomial (Unit ⊕ Unit) ℤ := X (Sum.inr ())
  let Z : MvPolynomial (Unit ⊕ Unit) ℤ := X (Sum.inl ())
  have h1 := ((definable_valuation_le.{w} (Y ^ p) Z).and
    (definable_valuation_le.{w} Z (Y ^ p))).exists_tuple
  have h2 := (definable_valuation_le.{w} (X () : MvPolynomial Unit ℤ) 1).imp
    ((definable_valuation_le.{w} Y 1).and (definable_valuation_lt.{w} (Y ^ p - Z) 1)).exists_tuple
  refine ((definable_valuation_lt.{w} (p : MvPolynomial Empty ℤ) 1).imp
    ((h1.relabel (Sum.inr : Unit → Empty ⊕ Unit)).forall_tuple.and
      (h2.relabel (Sum.inr : Unit → Empty ⊕ Unit)).forall_tuple)).congr fun F v => ?_
  simp [Y, Z, le_antisymm_iff]

end ValuedFieldType

open ValuedFieldType

theorem hasMinima_iff {K : Type*} [Field K] {V : ValuationSubring K} : V.HasMinima ↔
    ∀ n : ℕ, ∀ c : Fin (n + 1) → K, ∃ a : Unit → K, V.valuation (a ()) ≤ 1 ∧
      ∀ b : Unit → K, V.valuation (b ()) ≤ 1 →
        V.valuation (∑ i, c i * a () ^ (i : ℕ)) ≤ V.valuation (∑ i, c i * b () ^ (i : ℕ)) := by
  constructor
  · intro h n c
    obtain ⟨a, haV, ha⟩ := h (∑ i : Fin (n + 1), monomial (i : ℕ) (c i))
    refine ⟨fun _ => a, (V.valuation_le_one_iff a).2 haV, fun b hb => ?_⟩
    have h1 := ha (b ()) ((V.valuation_le_one_iff _).1 hb)
    simpa only [eval_finsetSum, eval_monomial] using h1
  · intro h f
    obtain ⟨a, haV, ha⟩ := h f.natDegree fun i => f.coeff i
    refine ⟨a (), (V.valuation_le_one_iff _).1 haV, fun b hb => ?_⟩
    have h1 := ha (fun _ => b) ((V.valuation_le_one_iff b).2 hb)
    rwa [Fin.sum_univ_eq_sum_range (fun i => f.coeff i * a () ^ i),
      Fin.sum_univ_eq_sum_range (fun i => f.coeff i * b ^ i), ← eval_eq_sum_range,
      ← eval_eq_sum_range] at h1

end P0086.Tame

open P0086.Tame.ValuedFieldType in
/-- **Tameness is an elementary property.** -/
theorem ValuationSubring.IsTame.of_elementarilyEquivalent {K U : Type u} [Field K] [Field U]
    {V : ValuationSubring K} {W : ValuationSubring U} (hV : V.IsTame)
    (h : @ElementarilyEquivalent valLang K U V.valStructure W.valStructure) : W.IsTame := by
  rw [isTame_iff_hasMinima, P0086.Tame.hasMinima_iff, isPerfectDivisible_iff] at hV ⊢
  let F : P0086.Tame.ValuedFieldType := ⟨K, V⟩
  let G : P0086.Tame.ValuedFieldType := ⟨U, W⟩
  refine ⟨fun n => ?_, fun p hp hpW => ?_⟩
  · exact ((definable_exists_forall_eval_le n).iff_of_elementarilyEquivalent
      (F := F) (G := G) h).1 (hV.1 n)
  · have h0 := (definable_isPerfectDivisible p).iff_of_elementarilyEquivalent (F := F) (G := G) h
    have hK : V.valuation (p : K) < 1 →
        (∀ x : Unit → K, ∃ y : Unit → K, V.valuation (y () ^ p) = V.valuation (x ())) ∧
        ∀ x : Unit → K, V.valuation (x ()) ≤ 1 → ∃ y : Unit → K,
          V.valuation (y ()) ≤ 1 ∧ V.valuation (y () ^ p - x ()) < 1 := by
      refine fun hpV => ⟨fun x => ?_, fun x hx => ?_⟩
      · obtain ⟨y, hy⟩ := (hV.2 p hp hpV).1 (x ())
        exact ⟨fun _ => y, hy⟩
      · obtain ⟨y, hy, hyx⟩ := (hV.2 p hp hpV).2 (x ()) ((V.valuation_le_one_iff _).1 hx)
        exact ⟨fun _ => y, (V.valuation_le_one_iff y).2 hy, hyx⟩
    obtain ⟨h1, h2⟩ := h0.1 hK hpW
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy⟩ := h1 fun _ => x
      exact ⟨y (), hy⟩
    · obtain ⟨y, hy, hyx⟩ := h2 (fun _ => x) ((W.valuation_le_one_iff x).2 hx)
      exact ⟨y (), (W.valuation_le_one_iff _).1 hy, hyx⟩
