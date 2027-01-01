module

public import Formalized.P0028.CoverPair
public import Formalized.P0028.Homogeneous
import TauCeti.ModelTheory.Basic

/-!
# P0028: the model with `ℵ₁` elements

This file proves Proposition 7.3 of the paper and the covering argument in the proof of Proposition
8.1, for arithmetic theories.

* `P0028.IsArithmetic.codes_of_endExtension`: an elementary end extension of a model with a
  nonstandard element codes only sets that this model codes.
* `P0028.IsArithmetic.exists_forall_term`: the covering argument in the proof of Proposition 8.1.
* `P0028.IsArithmetic.exists_model`: the main result of the file. Let `(A,B)` be the countable pair
  of Proposition 6.1. As a structure for the language with a predicate for `B` it has an elementary
  end extension `M` with `ℵ₁` elements. The predicate gives a cofinal elementary submodel `H` of
  `M`, and the pair `(M,H)` still has the covering property.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Cardinal

namespace P0028

namespace IsArithmetic

section

variable {L : Language.{0, 0}} [L.IsOrdered] {T : L.Theory} {app : L.Functions 2}

omit [L.IsOrdered] in
private theorem comp_pair {A B : Type} (f : A → B) (x y : A) : f ∘ ![x, y] = ![f x, f y] :=
  funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-! ### Codes in end extensions -/

section EndExtension

variable {M N : Type} [L.Structure M] [LinearOrder M] [L.OrderedStructure M] [L.Structure N]
  [LinearOrder N] [L.OrderedStructure N]

/-- In an end extension the elements below `f x` are the images of the elements below `x`. -/
theorem image_Iio (f : M ↪ₑ[L] N) (hf : ∀ (a : M) (b : N), b ≤ f a → b ∈ Set.range f) (x : M) :
    f '' Set.Iio x = Set.Iio (f x) := by
  have hfm : StrictMono f := HomClass.strictMono f
  ext y
  refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact hfm hy
  · obtain ⟨y, rfl⟩ := hf x y (le_of_lt hy)
    exact ⟨y, hfm.lt_iff_lt.1 hy, rfl⟩

/-- Let `M` be a model with a nonstandard element, and let `N` be an elementary end extension of
`M`. Every set of natural numbers that `N` codes is coded by `M`. -/
theorem codes_of_endExtension (hT : IsArithmetic T app) [M ⊨ T] [N ⊨ T] (f : M ↪ₑ[L] N)
    (hf : ∀ (a : M) (b : N), b ≤ f a → b ∈ Set.range f) {e : M} (he : ¬ IsStandard e) {S : Set ℕ}
    (hS : Codes L N S) : Codes L M S := by
  classical
  obtain ⟨D, hD, hDS⟩ := hS
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hD
  have hφD (x : N) : φ.Realize (Sum.elim (↑) fun _ => x) ↔ x ∈ D :=
    (Set.ext_iff.1 hφ fun _ => x).symm
  obtain ⟨c, hc⟩ := hT.exists_gt M e
  obtain ⟨b, hb⟩ := hT.exists_gt M c
  have hfm : StrictMono f := HomClass.strictMono f
  -- a code in `N` of the characteristic function of `D` on `[0,e)`, with the values `c` and `e`
  let ψ : L.Formula (((Set.univ : Set N) ⊕ Fin 2) ⊕ Fin 2) :=
    ((φ.relabel (Sum.elim (fun i => .inl (.inl i)) fun _ => .inr 0)).imp
      ((Term.var (.inr 1)).equal (.var (.inl (.inr 0))))) ⊓
    ((φ.relabel (Sum.elim (fun i => .inl (.inl i)) fun _ => .inr 0)).not.imp
      ((Term.var (.inr 1)).equal (.var (.inl (.inr 1)))))
  have hψ (i y : N) : ψ.Realize (Sum.elim (Sum.elim (↑) ![f c, f e]) ![i, y]) ↔
      (i ∈ D → y = f c) ∧ (i ∉ D → y = f e) := by
    simp only [ψ, Formula.realize_inf, Formula.realize_imp, Formula.realize_not,
      Formula.realize_relabel, Formula.realize_equal, Term.realize_var, ← hφD]
    have : (Sum.elim (Sum.elim (↑) ![f c, f e]) ![i, y] ∘
        Sum.elim (fun i => .inl (.inl i)) fun _ => .inr 0 : (Set.univ : Set N) ⊕ Fin 1 → N) =
        Sum.elim (↑) fun _ => i := by
      funext j
      rcases j with j | j <;> rfl
    rw [this]
    exact Iff.rfl
  obtain ⟨s, hs⟩ := hT.exists_code N ψ (Sum.elim (↑) ![f c, f e]) (f e) fun i _ =>
    ⟨if i ∈ D then f c else f e, (hψ _ _).2 ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩⟩
  simp only [hψ] at hs
  -- by the bound for the codes, a code of this function belongs to `M`
  obtain ⟨t, ht, hts⟩ := hT.exists_lt_bound (b := f b) (e := f e) (u := s) fun i hi => by
    by_cases h : i ∈ D
    · rw [(hs i hi).1 h]
      exact hfm hb
    · rw [(hs i hi).2 h]
      exact hfm (hc.trans hb)
  have hβ : hT.bound.realize ![f b, f e] = f (hT.bound.realize ![b, e]) := by
    rw [← HomClass.realize_term, comp_pair]
  obtain ⟨t, rfl⟩ := hf _ t (ht.trans_eq hβ).le
  have hap (x y : M) : f (ap app x y) = ap app (f x) (f y) := by
    rw [ap, ap, HomClass.map_fun, comp_pair]
  refine ⟨{x | ap app t x = c}, Set.definable_iff_exists_formula_sum.2
    ⟨(app.apply₂ (.var (.inl ⟨t, trivial⟩)) (.var (.inr 0))).equal (.var (.inl ⟨c, trivial⟩)),
      ?_⟩, fun x hx => ?_⟩
  · ext x
    simp [Term.realize_functions_apply₂]
  · have hxe : x < e := lt_of_not_ge fun h => he (hx.subset (Set.Iio_subset_Iio h))
    have hfx : IsStandard (f x) := by
      rw [IsStandard, ← image_Iio f hf]
      exact hx.image f
    rw [← Set.ncard_image_of_injective _ f.injective, image_Iio f hf, ← hDS _ hfx,
      Set.mem_ofPred_eq, ← f.injective.eq_iff, hap, hts _ (hfm hxe)]
    refine ⟨fun h => by_contra fun hx' => ?_, (hs _ (hfm hxe)).1⟩
    exact hc.ne (f.injective (((hs _ (hfm hxe)).2 hx').symm.trans h))

end EndExtension

/-! ### Definable elements -/

/-- For every term `t` in one variable there is a term `g` such that `g(c)` is the code of a
sequence whose entry at every place `x < c` is `t(x)`. -/
theorem exists_term_code (hT : IsArithmetic T app) (t : L.Term Unit) :
    ∃ g : L.Term Unit, ∀ (M : Type) [L.Structure M] [M ⊨ T] [LinearOrder M] [L.OrderedStructure M]
      (c x : M), x < c → ap app (g.realize fun _ => c) x = t.realize fun _ => x := by
  -- the formula `∀ x < c, app s x = t(x)` in the variables `c` and `s`
  let χ : L.Formula (Unit ⊕ Unit) := EndExtension.all <|
    (EndExtension.lt (.inr ()) (.inl (.inl ()))).imp <|
      (app.apply₂ (.var (.inl (.inr ()))) (.var (.inr ()))).equal (t.relabel fun _ => .inr ())
  have hχ {M : Type} [L.Structure M] [LinearOrder M] [L.OrderedStructure M] (c s : M) :
      χ.Realize (Sum.elim (fun _ => c) fun _ => s) ↔
        ∀ x < c, ap app s x = t.realize fun _ => x := by
    simp only [χ, EndExtension.realize_all, Formula.realize_imp, EndExtension.realize_lt,
      Formula.realize_equal, Term.realize_functions_apply₂, Term.realize_relabel, Term.realize_var]
    exact Iff.rfl
  obtain ⟨g, hg⟩ := hT.exists_least χ
  refine ⟨g, fun M _ _ _ _ c => ?_⟩
  obtain ⟨s, hs⟩ := hT.exists_code M (α := Empty)
    ((Term.var (.inr 1)).equal (t.relabel fun _ => .inr 0)) Empty.elim c fun i _ =>
      ⟨t.realize fun _ => i, by
        rw [Formula.realize_equal, Term.realize_relabel]
        rfl⟩
  refine (hχ _ _).1 (hg M (fun _ => c) s ((hχ _ _).2 fun x hx => ?_)).1
  have := hs x hx
  rw [Formula.realize_equal, Term.realize_relabel] at this
  exact this

variable {M : Type} [L.Structure M] [LinearOrder M] [L.OrderedStructure M] [M ⊨ T] [Uncountable M]

/-- Let `M` be an uncountable model in which there are only countably many elements below every
element. Let `H` be an unbounded subset of `M` that is closed under the terms in one variable, and
suppose that for every `b ∈ H` there is a set of the form `{app s i : i < e}` that contains all
elements of `H` below `b`. Then for every `a ∈ M` there is a set of this form that contains all
elements that are definable from `a`. -/
theorem exists_forall_term [Countable (Σ l, L.Functions l)] (hT : IsArithmetic T app)
    (hM : ∀ a : M, (Set.Iio a).Countable) {H : Set M} (hH : ∀ a, ∃ b ∈ H, a < b)
    (hHt : ∀ t : L.Term Unit, ∀ c ∈ H, (t.realize fun _ => c) ∈ H) {e : M}
    (he : ∀ b ∈ H, ∃ s : M, ∀ k ∈ H, k < b → ∃ i < e, ap app s i = k) (a : M) :
    ∃ s : M, ∀ t : L.Term Unit, ∃ i < e, ap app s i = t.realize fun _ => a := by
  obtain ⟨c, hc, hac⟩ := hH a
  choose g hg using hT.exists_term_code
  -- the countably many codes `g t (c)` are bounded
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : M, ∀ t, (g t).realize (fun _ => c) < b₀ := by
    by_contra! h
    refine not_countable (α := M) (Set.countable_univ_iff.1 ?_)
    refine (Set.countable_iUnion fun t => (hM ((g t).realize fun _ => c)).insert
      ((g t).realize fun _ => c)).mono fun x _ => ?_
    obtain ⟨t, ht⟩ := h x
    exact Set.mem_iUnion.2 ⟨t, ht.eq_or_lt⟩
  obtain ⟨b, hb, hb₀b⟩ := hH b₀
  obtain ⟨s, hs⟩ := he b hb
  -- evaluate the sequences `app s i` at the place `a`
  obtain ⟨s', hs'⟩ := hT.exists_code M (α := Fin 2)
    ((Term.var (.inr 1)).equal
      (app.apply₂ (app.apply₂ (.var (.inl 0)) (.var (.inr 0))) (.var (.inl 1)))) ![s, a] e
    fun i _ => ⟨ap app (ap app s i) a, by simp [Term.realize_functions_apply₂]⟩
  refine ⟨s', fun t => ?_⟩
  obtain ⟨i, hi, hit⟩ := hs _ (hHt (g t) c hc) ((hb₀ t).trans hb₀b)
  refine ⟨i, hi, ?_⟩
  have := hs' i hi
  simp only [Formula.realize_equal, Term.realize_functions_apply₂, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr] at this
  rw [← hg t M c a hac, ← hit]
  exact this

/-- Let `(A,B)` be a pair with the covering property. Let `f` be an elementary embedding of this
pair into a structure `M` for the language `P0028.pairLang` that is uncountable and has only
countably many elements below every element. If `e ∈ B` is nonstandard, then for every `a ∈ M` there
is a set of the form `{app s i : i < f e}` that contains all elements that are definable from `a`.
-/
theorem exists_forall_term_of_isCoverPair [Countable (Σ l, L.Functions l)]
    (hT : IsArithmetic T app) {A : Type} [L.Structure A] [LinearOrder A] [L.OrderedStructure A]
    [A ⊨ T] {B : L.Substructure A} (hAB : IsCoverPair app A B) [(pairLang L).Structure A]
    [(LHom.sumInl : L →ᴸ pairLang L).IsExpansionOn A] [(pairLang L).OrderedStructure A]
    (hB : ∀ x : A, Structure.RelMap (L := pairLang L) (Sum.inr PredicateRel.mem) ![x] ↔ x ∈ B)
    [(pairLang L).Structure M] [(LHom.sumInl : L →ᴸ pairLang L).IsExpansionOn M]
    [(pairLang L).OrderedStructure M] (f : A ↪ₑ[pairLang L] M)
    (hM : ∀ a : M, (Set.Iio a).Countable) {e : A} (he : e ∈ B) (he' : ¬ IsStandard e) (a : M) :
    ∃ s : M, ∀ t : L.Term Unit, ∃ i < f e, ap app s i = t.realize fun _ => a := by
  let R : (pairLang L).Relations 1 := Sum.inr .mem
  let g : (pairLang L).Functions 2 := Sum.inl app
  let U {α : Type} (t : (pairLang L).Term α) : (pairLang L).Formula α := R.formula₁ t
  have : Nonempty A := ⟨e⟩
  have htransfer {φ : (pairLang L).Formula Unit} (h : ∀ x : A, φ.Realize fun _ => x) (x : M) :
      φ.Realize fun _ => x :=
    EndExtension.forall_realize_of_elementarilyEquivalent f.elementarilyEquivalent
      (fun v => h (v ())) _
  -- the set `H` is given by the new predicate; it is unbounded
  refine hT.exists_forall_term hM (H := {x | Structure.RelMap R ![x]}) (fun x => ?_)
    (fun t c hc => ?_) (fun b hb => ?_) a
  · have := htransfer
      (φ := EndExtension.ex <| U (.var (.inr ())) ⊓ EndExtension.lt (.inl ()) (.inr ()))
      (fun x => by
        obtain ⟨y, hxy⟩ := hT.exists_gt A x
        obtain ⟨b, hb, hyb⟩ := hAB.exists_ge y
        exact EndExtension.realize_ex.2 ⟨b, Formula.realize_inf.2
          ⟨Formula.realize_rel₁.2 ((hB b).2 hb), EndExtension.realize_lt.2 (hxy.trans_le hyb)⟩⟩) x
    obtain ⟨b, hb⟩ := EndExtension.realize_ex.1 this
    obtain ⟨hb, hxb⟩ := Formula.realize_inf.1 hb
    exact ⟨b, Formula.realize_rel₁.1 hb, EndExtension.realize_lt.1 hxb⟩
  -- it is closed under all terms
  · have := htransfer (φ := (U (.var ())).imp (U ((LHom.sumInl : L →ᴸ pairLang L).onTerm t)))
      (fun x => Formula.realize_imp.2 fun h => Formula.realize_rel₁.2 <| (hB _).2 <| by
        rw [LHom.realize_onTerm]
        exact t.realize_mem _ fun _ => (hB _).1 (Formula.realize_rel₁.1 h)) c
    have := Formula.realize_rel₁.1 (Formula.realize_imp.1 this (Formula.realize_rel₁.2 hc))
    rwa [LHom.realize_onTerm] at this
  -- and it has the covering property for `f e`
  · let ψ : (pairLang L).Formula Unit := EndExtension.all <| (U (.var (.inr ()))).imp <|
      EndExtension.ex <| EndExtension.all <| (U (.var (.inr ()))).imp <|
        (EndExtension.lt (.inr ()) (.inl (.inl (.inr ())))).imp <| EndExtension.ex <|
          EndExtension.lt (.inr ()) (.inl (.inl (.inl (.inl ())))) ⊓
            (g.apply₂ (.var (.inl (.inl (.inr ())))) (.var (.inr ()))).equal (.var (.inl (.inr ())))
    have hψ {X : Type} [(pairLang L).Structure X] [LinearOrder X] [(pairLang L).OrderedStructure X]
        (e : X) : ψ.Realize (fun _ => e) ↔ ∀ b, Structure.RelMap R ![b] →
          ∃ s, ∀ k, Structure.RelMap R ![k] → k < b →
            ∃ i < e, Structure.funMap g ![s, i] = k := by
      simp only [ψ, U, EndExtension.realize_all, EndExtension.realize_ex, Formula.realize_imp,
        Formula.realize_inf, Formula.realize_rel₁, EndExtension.realize_lt, Formula.realize_equal,
        Term.realize_functions_apply₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
    have hg {X : Type} [L.Structure X] [(pairLang L).Structure X]
        [(LHom.sumInl : L →ᴸ pairLang L).IsExpansionOn X] (s i : X) :
        Structure.funMap g ![s, i] = ap app s i := LHom.funMap_sumInl
    obtain ⟨s, hs⟩ := (hψ (f e)).1 ((f.map_formula ψ fun _ => e).2 <| (hψ e).2 fun b hb => by
      obtain ⟨s, hs⟩ := hAB.exists_cover b ((hB b).1 hb) e he he'
      refine ⟨s, fun k hk hkb => ?_⟩
      simpa only [hg] using hs k ((hB k).1 hk) hkb) b hb
    refine ⟨s, fun k hk hkb => ?_⟩
    simpa only [hg] using hs k hk hkb

end

end IsArithmetic

/-! ### The model -/

variable {L : Language.{0, 0}} [L.IsOrdered] [Countable (Σ l, L.Functions l)]
  [Countable (Σ l, L.Relations l)] {T : L.Theory} {app : L.Functions 2}

/-- Let `T` be an arithmetic theory, and let `S` be a set of natural numbers that is not definable
without parameters. There is a model `M` of `T` with `ℵ₁` elements in which there are only countably
many elements below every element, such that the following holds. The model `M` does not code `S`.
For every `a ∈ M` and every nonstandard `e ∈ M` there is an element `s` such that the set
`{app s i : i < e}` contains all elements that are definable from `a`. -/
theorem IsArithmetic.exists_model (hT : IsArithmetic T app) {S : Set ℕ}
    (hS : ∀ (M : Type) [L.Structure M] [M ⊨ T] [LinearOrder M] [L.OrderedStructure M],
      ¬ DefinesTrace L M S) :
    ∃ (M : Type) (_ : L.Structure M) (_ : LinearOrder M) (_ : L.OrderedStructure M), M ⊨ T ∧
      #M = ℵ₁ ∧ (∀ a : M, (Set.Iio a).Countable) ∧ ¬ Codes L M S ∧
        ∀ a e : M, ¬ IsStandard e →
          ∃ s : M, ∀ f : L.Term Unit, ∃ i < e, ap app s i = f.realize fun _ => a := by
  obtain ⟨K, _, _, _, K₀, _, _, hK, hKS⟩ := hT.exists_isHomogeneousPair hS
  obtain ⟨A, _, _, _, B, _, _, hAB, hAS, hcoll⟩ := hT.exists_isCoverPair hK hKS
  -- the pair `(A,B)` has an elementary end extension with `ℵ₁` elements
  let _ := predicateStructure (B : Set A)
  let _ : (pairLang L).Structure A := pairStructure (B : Set A)
  have : (pairLang L).OrderedStructure A := orderedStructure_pairStructure _
  obtain ⟨e₀, he₀, he₀'⟩ := hAB.exists_nonstandard
  have : Nonempty A := ⟨e₀⟩
  have : NoMaxOrder A := ⟨hT.exists_gt A⟩
  have : Countable (Σ l, predicateLang.Functions l) := ⟨fun _ => 0, fun x => x.2.elim⟩
  have : Countable (Σ l, predicateLang.Relations l) := by
    refine ⟨fun _ => 0, ?_⟩
    rintro ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ -
    rfl
  obtain ⟨M, _, _, _, f, hM, hMc, hf⟩ := hcoll.exists_omegaOne_like
  -- its reduct to the language `L` is an elementary end extension of `A`
  let _ : L.Structure M := (LHom.sumInl : L →ᴸ pairLang L).reduct M
  have : L.OrderedStructure M := ⟨fun x => (OrderedStructure.relMap_leSymb (L := pairLang L) x)⟩
  let f₀ : A ↪ₑ[L] M := ⟨f, fun n φ x => by
    rw [← LHom.realize_onFormula (LHom.sumInl : L →ᴸ pairLang L) φ, f.map_formula,
      LHom.realize_onFormula]⟩
  have hMT : M ⊨ T := (f₀.theory_model_iff T).1 inferInstance
  have : Uncountable M := by
    rw [← aleph0_lt_mk_iff, hM]
    exact aleph0_lt_aleph_one
  refine ⟨M, inferInstance, inferInstance, inferInstance, hMT, hM, hMc,
    fun h => hAS (hT.codes_of_endExtension f₀ hf he₀' h), fun a e he => ?_⟩
  -- there is a nonstandard element of `B` below `e`
  obtain ⟨e₁, he₁, he₁', he₁e⟩ : ∃ e₁ ∈ B, ¬ IsStandard e₁ ∧ f e₁ ≤ e := by
    by_cases h : e ∈ Set.range f
    · obtain ⟨v, rfl⟩ := h
      obtain ⟨e₁, he₁, he₁', he₁v⟩ := hAB.exists_le v fun hv => he <| by
        rw [IsStandard, show Set.Iio (f v) = f '' Set.Iio v from (image_Iio f₀ hf v).symm]
        exact hv.image f
      exact ⟨e₁, he₁, he₁', (HomClass.strictMono f).monotone he₁v⟩
    · exact ⟨e₀, he₀, he₀', le_of_not_ge fun h' => h (hf _ _ h')⟩
  obtain ⟨s, hs⟩ := hT.exists_forall_term_of_isCoverPair hAB
    (fun x => relMap_mem_pairStructure (B : Set A) ![x]) f hMc he₁ he₁' a
  refine ⟨s, fun t => ?_⟩
  obtain ⟨i, hi, hit⟩ := hs t
  exact ⟨i, hi.trans_le he₁e, hit⟩

end P0028
