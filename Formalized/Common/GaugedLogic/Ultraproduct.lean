module

public import Formalized.Common.GaugedLogic.Embedding
public import Mathlib.Topology.Order.Lattice

/-!
# Unbounded continuous logic: bounded ultraproducts and Łoś's theorem

See `Formalized.Common.GaugedLogic.Basic` for the logic and for the source [BDHS].

Let `M i` be structures with the same gauge moduli, and let `D` be an ultrafilter on the set of the
indices `i`. The elements of the ultraproduct are represented by the sequences `a` with bounded
gauge; two sequences represent the same element if they agree on a set in `D`. The values of the
predicate symbols and of the gauge are limits along `D` [BDHS, Construction 11.9].

## Main definitions

* `GaugedLogic.BddSeq M D`: the sequences `a` such that the gauge of `a i` is bounded on a set in
  `D`, and `GaugedLogic.ultraproduct M D`: the ultraproduct, with the map
  `GaugedLogic.Ultraproduct.mk : BddSeq M D → ultraproduct M D`.
* `GaugedLogic.ultrapower M D` and the diagonal embedding `GaugedLogic.diag M D`.

## Main results

* `GaugedLogic.Ultraproduct.tendsto_value`: the theorem of Łoś [BDHS, Theorem 11.10].
* `GaugedLogic.models_ultraproduct`: an ultraproduct of models of a theory is a model.
* `GaugedLogic.isElementary_diag`: the diagonal embedding of a structure into an ultrapower is
  elementary.

## Difference from the source

In [BDHS] the gauge of the sequences is bounded for all indices, and not only on a set in `D`. If
the language has a constant symbol, then every sequence with the weaker property agrees on a set in
`D` with a sequence that has the stronger property (`GaugedLogic.BddSeq.exists_forall_le`), so that
the ultraproducts are the same. Without constant symbols, there may be no sequence with the stronger
property although the structures satisfy sentences that say that there are elements of small gauge.
-/

@[expose] public section

open FirstOrder Filter Topology
open scoped CompactlySupported

universe u v w w' w''

namespace GaugedLogic

theorem exists_tendsto_of_eventually_abs_le {I : Type*} {D : Ultrafilter I} {g : I → ℝ} {C : ℝ}
    (h : ∀ᶠ i in D, |g i| ≤ C) : ∃ a, Tendsto g D (𝓝 a) := by
  have h' : ((D.map g : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Set.Icc (-C) C) := by
    rw [le_principal_iff]
    exact h.mono fun i hi => abs_le.1 hi
  obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds _ h'
  exact ⟨a, ha⟩

variable {L : Language.{u, v}} {Δ : Moduli L} {I : Type w'}

/-- The sequences `(a i)` of elements of the structures `M i` such that the gauge of `a i` is
bounded on a set in the ultrafilter `D`. -/
def BddSeq (M : I → Str.{u, v, w} Δ) (D : Ultrafilter I) : Type (max w w') :=
  {a : ∀ i, M i // ∃ C : ℝ, ∀ᶠ i in D, gauge L (a i) ≤ C}

namespace BddSeq

variable {M : I → Str.{u, v, w} Δ} {D : Ultrafilter I}

/-- The entry of a sequence at an index. -/
def eval (a : BddSeq M D) (i : I) : M i := a.1 i

theorem eventually_le {ι : Type*} [Finite ι] (a : ι → BddSeq M D) :
    ∃ C : ℝ, ∀ᶠ i in D, ∀ j, gauge L ((a j).eval i) ≤ C := by
  cases nonempty_fintype ι
  choose C hC using fun j => (a j).2
  refine ⟨∑ j, |C j|, eventually_all.2 fun j => (hC j).mono fun i hi => hi.trans ?_⟩
  exact (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))

/-- The function symbols act on the sequences of bounded gauge. -/
def funMap {n : ℕ} (f : L.Functions n) (a : Fin n → BddSeq M D) : BddSeq M D :=
  ⟨fun i => Structure.funMap f fun j => (a j).eval i, by
    obtain ⟨C, hC⟩ := eventually_le a
    exact ⟨Δ.func f (|C| + 1), hC.mono fun i hi =>
      (M i).isGauged.gauge_funMap_le f _ (by positivity) _ fun j =>
        ((hi j).trans (le_abs_self C)).trans_lt (lt_add_one _)⟩⟩

@[simp]
theorem eval_funMap {n : ℕ} (f : L.Functions n) (a : Fin n → BddSeq M D) (i : I) :
    (funMap f a).eval i = Structure.funMap f fun j => (a j).eval i := rfl

theorem exists_tendsto_gauge (a : BddSeq M D) :
    ∃ r, Tendsto (fun i => gauge L (a.eval i)) D (𝓝 r) := by
  obtain ⟨C, hC⟩ := a.2
  refine exists_tendsto_of_eventually_abs_le (C := C) (hC.mono fun i hi => ?_)
  rwa [abs_of_nonneg ((M i).isGauged.gauge_nonneg _)]

theorem exists_tendsto_relMap {n : ℕ} (R : L.Relations n) (a : Fin n → BddSeq M D) :
    ∃ r, Tendsto (fun i => relMap R fun j => (a j).eval i) D (𝓝 r) := by
  obtain ⟨C, hC⟩ := eventually_le a
  exact exists_tendsto_of_eventually_abs_le (C := Δ.rel R (|C| + 1)) (hC.mono fun i hi =>
    (M i).isGauged.abs_relMap_le R _ (by positivity) _ fun j =>
      ((hi j).trans (le_abs_self C)).trans_lt (lt_add_one _))

/-- If the language has a constant symbol, then every sequence whose gauge is bounded on a set in
`D` agrees on a set in `D` with a sequence whose gauge is bounded. -/
theorem exists_forall_le [hc : Nonempty (L.Functions 0)] (a : BddSeq M D) :
    ∃ b : BddSeq M D, (∃ C : ℝ, ∀ i, gauge L (b.eval i) ≤ C) ∧ ∀ᶠ i in D, a.eval i = b.eval i := by
  classical
  obtain ⟨c⟩ := hc
  obtain ⟨C, hC⟩ := a.2
  have h (i : I) : gauge L (if gauge L (a.eval i) ≤ C then a.eval i else
      Structure.funMap c Fin.elim0 : M i) ≤ max C (Δ.func c 1) := by
    split_ifs with h
    · exact h.trans (le_max_left _ _)
    · exact ((M i).isGauged.gauge_funMap_le c 1 one_pos _ fun j => j.elim0).trans (le_max_right _ _)
  refine ⟨⟨fun i => if gauge L (a.eval i) ≤ C then a.eval i else Structure.funMap c Fin.elim0,
    _, .of_forall h⟩, ⟨_, h⟩, hC.mono fun i hi => ?_⟩
  exact (ite_eq_left (c := gauge L (a.eval i) ≤ C) hi).symm

/-- Two sequences are equivalent if they agree on a set in the ultrafilter. -/
instance setoid (M : I → Str.{u, v, w} Δ) (D : Ultrafilter I) : Setoid (BddSeq M D) where
  r a b := ∀ᶠ i in D, a.eval i = b.eval i
  iseqv := {
    refl _ := .of_forall fun _ => rfl
    symm h := h.mono fun _ => Eq.symm
    trans h h' := by filter_upwards [h, h'] with i using Eq.trans }

end BddSeq

/-- The set of the elements of the ultraproduct. -/
def Ultraproduct (M : I → Str.{u, v, w} Δ) (D : Ultrafilter I) : Type (max w w') :=
  Quotient (BddSeq.setoid M D)

namespace Ultraproduct

variable {M : I → Str.{u, v, w} Δ} {D : Ultrafilter I}

/-- The element of the ultraproduct that is represented by a sequence. -/
def mk (a : BddSeq M D) : Ultraproduct M D := Quotient.mk _ a

theorem mk_eq_mk {a b : BddSeq M D} : mk a = mk b ↔ ∀ᶠ i in D, a.eval i = b.eval i := Quotient.eq

theorem mk_surjective : Function.Surjective (mk : BddSeq M D → Ultraproduct M D) :=
  Quotient.mk_surjective

/-- A sequence that represents an element of the ultraproduct. -/
noncomputable def out (x : Ultraproduct M D) : BddSeq M D := Quotient.out x

@[simp]
theorem mk_out (x : Ultraproduct M D) : mk x.out = x := Quotient.out_eq x

noncomputable instance : Structure L (Ultraproduct M D) where
  funMap f x := mk (BddSeq.funMap f fun j => (x j).out)
  relMap R x := limUnder D fun i => relMap R fun j => (x j).out.eval i
  gauge x := limUnder D fun i => gauge L (x.out.eval i)

theorem funMap_mk {n : ℕ} (f : L.Functions n) (a : Fin n → BddSeq M D) :
    funMap f (fun j => mk (a j)) = mk (BddSeq.funMap f a) := by
  refine mk_eq_mk.2 ?_
  have h (j : Fin n) : ∀ᶠ i in D, (mk (a j)).out.eval i = (a j).eval i := mk_eq_mk.1 (mk_out _)
  filter_upwards [eventually_all.2 h] with i hi
  simp only [BddSeq.eval_funMap, hi]

theorem tendsto_relMap {n : ℕ} (R : L.Relations n) (a : Fin n → BddSeq M D) :
    Tendsto (fun i => relMap R fun j => (a j).eval i) D (𝓝 (relMap R fun j => mk (a j))) := by
  have h (j : Fin n) : ∀ᶠ i in D, (mk (a j)).out.eval i = (a j).eval i := mk_eq_mk.1 (mk_out _)
  refine (tendsto_nhds_limUnder (BddSeq.exists_tendsto_relMap R fun j => (mk (a j)).out)).congr' ?_
  filter_upwards [eventually_all.2 h] with i hi
  simp only [hi]

theorem tendsto_gauge (a : BddSeq M D) :
    Tendsto (fun i => gauge L (a.eval i)) D (𝓝 (gauge L (mk a))) := by
  refine (tendsto_nhds_limUnder (BddSeq.exists_tendsto_gauge (mk a).out)).congr' ?_
  filter_upwards [mk_eq_mk.1 (mk_out (mk a))] with i hi
  simp only [hi]

theorem isGauged : IsGauged Δ (Ultraproduct M D) where
  gauge_nonneg x := by
    obtain ⟨a, rfl⟩ := mk_surjective x
    exact ge_of_tendsto' (tendsto_gauge a) fun i => (M i).isGauged.gauge_nonneg _
  gauge_funMap_le {n} f r hr x hx := by
    choose a ha using fun j => mk_surjective (x j)
    obtain rfl : (fun j => mk (a j)) = x := funext ha
    rw [funMap_mk]
    refine le_of_tendsto (tendsto_gauge _) ?_
    filter_upwards [eventually_all.2 fun j => (tendsto_gauge (a j)).eventually_lt_const (hx j)]
      with i hi
    exact (M i).isGauged.gauge_funMap_le f r hr _ hi
  abs_relMap_le {n} R r hr x hx := by
    choose a ha using fun j => mk_surjective (x j)
    obtain rfl : (fun j => mk (a j)) = x := funext ha
    refine le_of_tendsto (tendsto_relMap R a).abs ?_
    filter_upwards [eventually_all.2 fun j => (tendsto_gauge (a j)).eventually_lt_const (hx j)]
      with i hi
    exact (M i).isGauged.abs_relMap_le R r hr _ hi

end Ultraproduct

/-- The ultraproduct of a family of structures with the same gauge moduli
[BDHS, Construction 11.9]. -/
noncomputable abbrev ultraproduct (M : I → Str.{u, v, w} Δ) (D : Ultrafilter I) :
    Str.{u, v, max w w'} Δ where
  carrier := Ultraproduct M D
  isGauged := Ultraproduct.isGauged

namespace Ultraproduct

variable {M : I → Str.{u, v, w} Δ} {D : Ultrafilter I} {α : Type w''}

theorem exists_mk_eq_termValue (a : α → BddSeq M D) (t : L.Term α) :
    ∃ b : BddSeq M D, mk b = termValue (fun z => mk (a z)) t ∧
      ∀ i, b.eval i = termValue (fun z => (a z).eval i) t := by
  induction t with
  | var z => exact ⟨a z, rfl, fun _ => rfl⟩
  | func f t ih =>
    choose b hb hb' using ih
    refine ⟨BddSeq.funMap f b, ?_, fun i => ?_⟩
    · simp only [termValue_func, ← hb, funMap_mk]
    · simp only [termValue_func, ← hb', BddSeq.eval_funMap]

theorem tendsto_eqValue (a b : BddSeq M D) :
    Tendsto (fun i => eqValue (a.eval i) (b.eval i)) D (𝓝 (eqValue (mk a) (mk b))) := by
  by_cases h : mk a = mk b
  · rw [h, eqValue_self]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mk_eq_mk.1 h] with i hi
    rw [hi, eqValue_self]
  · rw [eqValue_of_ne h]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ultrafilter.eventually_not.2 (mk_eq_mk.not.1 h)] with i hi
    rw [eqValue_of_ne hi]

theorem tendsto_tupleGauge {ι : Type*} [Finite ι] (a : ι → BddSeq M D) :
    Tendsto (fun i => tupleGauge L fun j => (a j).eval i) D
      (𝓝 (tupleGauge L fun j => mk (a j))) := by
  cases nonempty_fintype ι
  rcases isEmpty_or_nonempty ι with h | h
  · simp only [tupleGauge_of_isEmpty]
    exact tendsto_const_nhds
  · simp only [tupleGauge, ← Finset.sup'_univ_eq_ciSup]
    exact Tendsto.finset_sup'_nhds_apply _ fun j _ => tendsto_gauge (a j)

/-- The theorem of Łoś for formulas with bound variables. -/
theorem tendsto_boundedFormula_value [∀ i, Nonempty (M i)] {n : ℕ} [Finite α]
    (φ : BoundedFormula L α n) (a : α → BddSeq M D) (x : Fin n → BddSeq M D) :
    Tendsto (fun i => φ.value (fun z => (a z).eval i) fun j => (x j).eval i) D
      (𝓝 (φ.value (fun z => mk (a z)) fun j => mk (x j))) := by
  have elim {n : ℕ} (x : Fin n → BddSeq M D) : Sum.elim (fun z => mk (a z)) (fun j => mk (x j)) =
      fun z => mk (Sum.elim a x z) := by
    funext z
    rcases z with z | z <;> rfl
  have elim' {n : ℕ} (x : Fin n → BddSeq M D) (i : I) :
      Sum.elim (fun z => (a z).eval i) (fun j => (x j).eval i) =
        fun z => (Sum.elim a x z).eval i := by
    funext z
    rcases z with z | z <;> rfl
  have append {n m : ℕ} (x : Fin n → BddSeq M D) (y : Fin m → BddSeq M D) :
      Fin.append (fun j => mk (x j)) (fun j => mk (y j)) = fun j => mk (Fin.append x y j) := by
    funext j
    induction j using Fin.addCases <;> simp
  have append' {n m : ℕ} (x : Fin n → BddSeq M D) (y : Fin m → BddSeq M D) (i : I) :
      Fin.append (fun j => (x j).eval i) (fun j => (y j).eval i) =
        fun j => (Fin.append x y j).eval i := by
    funext j
    induction j using Fin.addCases <;> simp
  induction φ with
  | eq s t =>
    obtain ⟨b, hb, hb'⟩ := exists_mk_eq_termValue (Sum.elim a x) s
    obtain ⟨c, hc, hc'⟩ := exists_mk_eq_termValue (Sum.elim a x) t
    simp only [BoundedFormula.value, elim, elim', ← hb, ← hb', ← hc, ← hc']
    exact tendsto_eqValue b c
  | rel R t =>
    choose b hb hb' using fun k => exists_mk_eq_termValue (Sum.elim a x) (t k)
    simp only [BoundedFormula.value, elim, elim', ← hb, ← hb']
    exact tendsto_relMap R b
  | ht t =>
    obtain ⟨b, hb, hb'⟩ := exists_mk_eq_termValue (Sum.elim a x) t
    simp only [BoundedFormula.value, elim, elim', ← hb, ← hb']
    exact tendsto_gauge b
  | conn u φ ih =>
    simp only [BoundedFormula.value]
    exact (u.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun k => ih k x)
  | @sup n m f φ ih =>
    simp only [BoundedFormula.value]
    have lim (b : Fin m → BddSeq M D) : Tendsto (fun i => f (tupleGauge L fun j => (b j).eval i) *
        φ.value (fun z => (a z).eval i)
          (Fin.append (fun j => (x j).eval i) fun j => (b j).eval i)) D
        (𝓝 (f (tupleGauge L fun j => mk (b j)) *
          φ.value (fun z => mk (a z)) (Fin.append (fun j => mk (x j)) fun j => mk (b j)))) := by
      simp only [append, append']
      exact ((f.continuous.tendsto _).comp (tendsto_tupleGauge b)).mul (ih (Fin.append x b))
    refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · -- if `c` is less than the value in the ultraproduct, then lift an element that shows this
      rcases lt_or_ge c 0 with hc0 | hc0
      · exact .of_forall fun i => hc0.trans_le (le_max_left _ _)
      obtain ⟨y, hy⟩ : ∃ y : Fin m → Ultraproduct M D, c < f (tupleGauge L y) *
          φ.value (fun z => mk (a z)) (Fin.append (fun j => mk (x j)) y) := by
        by_contra! h
        exact hc.not_ge (max_le hc0 (Real.iSup_le h hc0))
      choose b hb using fun j => mk_surjective (y j)
      obtain rfl : (fun j => mk (b j)) = y := funext hb
      filter_upwards [(lim b).eventually_const_lt hy] with i hi
      exact hi.trans_le ((le_ciSup (BoundedFormula.bddAbove_range_mul_value (M i).isGauged f φ _ _)
        _).trans (le_max_right _ _))
    · -- otherwise there are elements in the factors whose class contradicts the inequality; the
      -- cut-off bounds their gauge
      by_contra hnot
      have h1 := Ultrafilter.eventually_not.2 hnot
      simp only [not_lt] at h1
      obtain ⟨c', hc1, hc2⟩ := exists_between hc
      have hc0 : 0 ≤ c' := (le_max_left _ _).trans hc1.le
      have h2 (i : I) : ∃ y : Fin m → M i, c ≤ max 0 (⨆ y : Fin m → M i, f (tupleGauge L y) *
          φ.value (fun z => (a z).eval i) (Fin.append (fun j => (x j).eval i) y)) →
          c' < f (tupleGauge L y) *
            φ.value (fun z => (a z).eval i) (Fin.append (fun j => (x j).eval i) y) := by
        by_contra! h
        have h' := (h fun _ => Classical.arbitrary _).1
        exact (hc2.trans_le h').not_ge (max_le hc0 (Real.iSup_le (fun y => (h y).2) hc0))
      choose y hy using h2
      obtain ⟨R, hR0, hR⟩ := exists_abs_le_of_ne_zero f
      let b : Fin m → BddSeq M D := fun j => ⟨fun i => y i j, R, h1.mono fun i hi =>
        (gauge_le_tupleGauge (y i) j).trans ((le_abs_self _).trans (hR _ fun h0 => by
          have := hy i hi
          rw [h0, zero_mul] at this
          exact this.not_ge hc0))⟩
      have h3 := ge_of_tendsto (lim b) (h1.mono fun i hi => (hy i hi).le)
      exact (h3.trans (le_ciSup (BoundedFormula.bddAbove_range_mul_value isGauged f φ _ _)
        fun j => mk (b j))).not_gt ((le_max_right _ _).trans_lt hc1)

/-- The theorem of Łoś [BDHS, Theorem 11.10]: the value of a formula in an ultraproduct is the limit
of the values of the formula in the factors. -/
theorem tendsto_value [∀ i, Nonempty (M i)] (φ : Formula L α) (a : α → BddSeq M D) :
    Tendsto (fun i => φ.value fun z => (a z).eval i) D (𝓝 (φ.value fun z => mk (a z))) := by
  obtain ⟨n, g, ψ, rfl⟩ := φ.exists_fin_relabel_eq
  simp only [Formula.value_relabel]
  have h := tendsto_boundedFormula_value ψ (fun j => a (g j)) Fin.elim0
  simp only [← Formula.value_def] at h
  exact h

/-! ### Maps between ultraproducts -/

section Map

variable {N : I → Str.{u, v, w''} Δ}

/-- Embeddings of the factors act on the sequences of bounded gauge. -/
def _root_.GaugedLogic.BddSeq.map (f : ∀ i, Emb L (M i) (N i)) (a : BddSeq M D) : BddSeq N D :=
  ⟨fun i => f i (a.eval i), a.2.imp fun _ hC => hC.mono fun i hi =>
    ((f i).gauge_apply (a.eval i)).trans_le hi⟩

@[simp]
theorem _root_.GaugedLogic.BddSeq.eval_map (f : ∀ i, Emb L (M i) (N i)) (a : BddSeq M D) (i : I) :
    (a.map f).eval i = f i (a.eval i) := rfl

/-- Embeddings of the factors induce an embedding of the ultraproducts. -/
noncomputable def map (D : Ultrafilter I) (f : ∀ i, Emb L (M i) (N i)) :
    Emb L (ultraproduct M D) (ultraproduct N D) where
  toFun := Quotient.map (BddSeq.map f) fun _ _ h =>
    Eventually.mono h fun i hi => congrArg (f i) hi
  injective' := by
    rintro ⟨a⟩ ⟨b⟩ h
    exact mk_eq_mk.2 ((mk_eq_mk.1 h).mono fun i hi => (f i).injective hi)
  map_funMap' {n} F x := by
    choose a ha using fun j => mk_surjective (x j)
    obtain rfl : (fun j => mk (a j)) = x := funext ha
    refine (congrArg (Quotient.map _ _) (funMap_mk F a)).trans (Eq.trans ?_ (funMap_mk F _).symm)
    exact mk_eq_mk.2 (.of_forall fun i => (f i).map_funMap F _)
  relMap_map' {n} R x := by
    choose a ha using fun j => mk_surjective (x j)
    obtain rfl : (fun j => mk (a j)) = x := funext ha
    refine tendsto_nhds_unique (tendsto_relMap R fun j => (a j).map f) ?_
    exact (tendsto_relMap R a).congr fun i => ((f i).relMap_comp R _).symm
  gauge_map' x := by
    obtain ⟨a, rfl⟩ := mk_surjective x
    refine tendsto_nhds_unique (tendsto_gauge (a.map f)) ?_
    exact (tendsto_gauge a).congr fun i => ((f i).gauge_apply _).symm

theorem map_mk (D : Ultrafilter I) (f : ∀ i, Emb L (M i) (N i)) (a : BddSeq M D) :
    map D f (mk a) = mk (a.map f) := rfl

end Map

end Ultraproduct

section Sentences

variable {M : I → Str.{u, v, w} Δ} {D : Ultrafilter I} [∀ i, Nonempty (M i)]

/-- The theorem of Łoś for sentences. -/
theorem tendsto_valueIn_ultraproduct (φ : Sentence L) :
    Tendsto (fun i => φ.valueIn (M i)) D (𝓝 (φ.valueIn (ultraproduct M D))) := by
  have h := Ultraproduct.tendsto_value (M := M) (D := D) φ Empty.elim
  simp only [← Sentence.valueIn_def] at h
  exact h

/-- An ultraproduct of models of a theory is a model of the theory. -/
theorem models_ultraproduct {T : Theory L} (h : ∀ i, Models (M i) T) :
    Models (ultraproduct M D) T := fun φ hφ =>
  tendsto_nhds_unique (tendsto_valueIn_ultraproduct φ)
    (tendsto_const_nhds.congr fun i => (h i φ hφ).symm)

end Sentences

/-! ### Ultrapowers -/

/-- The ultrapower of a structure. -/
noncomputable abbrev ultrapower (M : Str.{u, v, w} Δ) (D : Ultrafilter I) :
    Str.{u, v, max w w'} Δ :=
  ultraproduct (fun _ => M) D

/-- The constant sequences. -/
def BddSeq.const {M : Str.{u, v, w} Δ} (D : Ultrafilter I) (a : M) : BddSeq (fun _ => M) D :=
  ⟨fun _ => a, gauge L a, .of_forall fun _ => le_rfl⟩

/-- The diagonal embedding of a structure into an ultrapower. -/
noncomputable def diag (M : Str.{u, v, w} Δ) (D : Ultrafilter I) : Emb L M (ultrapower M D) where
  toFun a := Ultraproduct.mk (.const D a)
  injective' _ _ h := (Ultraproduct.mk_eq_mk.1 h).exists.choose_spec
  map_funMap' f x := (Ultraproduct.funMap_mk f fun j => .const D (x j)).symm
  relMap_map' R x :=
    tendsto_nhds_unique (Ultraproduct.tendsto_relMap R fun j => .const D (x j)) tendsto_const_nhds
  gauge_map' x := tendsto_nhds_unique (Ultraproduct.tendsto_gauge (.const D x)) tendsto_const_nhds

theorem diag_apply (M : Str.{u, v, w} Δ) (D : Ultrafilter I) (a : M) :
    diag M D a = Ultraproduct.mk (.const D a) := rfl

/-- The diagonal embedding of a structure into an ultrapower is elementary. -/
theorem isElementary_diag (M : Str.{u, v, w} Δ) [Nonempty M] (D : Ultrafilter I) :
    (diag M D).IsElementary := fun _ φ a =>
  tendsto_nhds_unique (Ultraproduct.tendsto_value φ fun j => .const D (a j)) tendsto_const_nhds

/-- The maps between ultrapowers that are induced by an embedding commute with the diagonal
embeddings. -/
theorem Ultraproduct.map_diag {M : Str.{u, v, w} Δ} {N : Str.{u, v, w''} Δ} (D : Ultrafilter I)
    (f : Emb L M N) (a : M) :
    Ultraproduct.map D (fun _ => f) (diag M D a) = diag N D (f a) := by
  rw [diag_apply, Ultraproduct.map_mk]
  rfl

end GaugedLogic
