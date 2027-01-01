module

public import Formalized.Common.Hyperimaginary.Forking
public import Formalized.Common.Simple.TypeDefinable
import Formalized.Common.Hyperimaginary.TypeDefinable

/-!
# Hyperimaginaries in simple theories

Let `𝕄` be a monster model of the kind that is used in `Formalized.Common.Hyperimaginary`: it is
saturated and strongly homogeneous for the cardinal `κ = Cardinal.univ.{l, l + 1}`, so the small
sets are those that are in bijection with a type in `Type l`. This file connects the independence of
sets of hyperimaginaries with nonforking independence of sets of elements.

* `FirstOrder.Language.IsMonster.bigMonster`: `𝕄` is a monster model in the sense of
  `Formalized.Common.NSOP1.Basic`, if the language is small.
* `FirstOrder.Language.independent_ofSet_iff`: for sets of elements, the independence of
  `Formalized.Common.Hyperimaginary` is nonforking independence.
* `FirstOrder.Language.Independent.exists_rep`: let the theory of `𝕄` be simple. If a hyperimaginary
  `e` is independent from a set `D` of elements over a set `C` of elements, then `e` has a
  representative that is independent from `D` over `C`.
* `FirstOrder.Language.Independent.of_forall_fixesAll`,
  `FirstOrder.Language.Independent.mono_right`: independence depends only on the automorphisms that
  fix the sets, and it is monotone.
* `FirstOrder.Language.independent_of_forall_ofSet`: independence over a set `S` of hyperimaginaries
  can be tested over the sets of representatives of `S`.
-/

@[expose] public section

universe u v w l u₁ u₂

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type (l + 1)} [L.Structure 𝕄]

/-! ### Small sets -/

instance : RegularUncountable Cardinal.univ.{l, l + 1} :=
  ⟨IsInaccessible.univ.isRegular, aleph0_lt_univ⟩

theorem smallerThan_univ_iff {γ : Type u₁} :
    SmallerThan Cardinal.univ.{l, l + 1} γ ↔ Small.{l} γ := by
  refine ⟨fun h => ?_, fun h => ⟨lift_mk_lt_lift_univ γ⟩⟩
  have := SmallerThan.lift_mk_lt Cardinal.univ.{l, l + 1} γ
  rwa [lift_univ, ← small_iff_lift_mk_lt_univ] at this

theorem IsMonster.bigMonster (h : L.IsMonster Cardinal.univ.{l, l + 1} 𝕄) [Small.{l} L.Symbols] :
    BigMonster L Cardinal.univ.{l, l + 1} 𝕄 :=
  ⟨h, lift_mk_lt_lift_univ L.Symbols⟩

instance (ι : Type l) : SmallerThan Cardinal.univ.{l, l + 1} ι :=
  smallerThan_univ_iff.2 inferInstance

/-! ### Nonforking over sets of elements -/

variable (L) in
/-- The elements of the set `A`, regarded as hyperimaginaries. -/
abbrev Hyperimaginary.ofSet (A : Set 𝕄) : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄) :=
  Hyperimaginary.ofElem '' A

/-- The only representative of an element is the element itself. -/
theorem Hyperimaginary.rep_ofElem (x : 𝕄) (i) :
    (Hyperimaginary.ofElem.{u, v, l + 1, l} (L := L) x).rep i = x :=
  Hyperimaginary.ofElem_inj.1 (Hyperimaginary.of_rep (Hyperimaginary.ofElem x))

theorem fixesAll_ofSet_iff {σ : 𝕄 ≃[L] 𝕄} {A : Set 𝕄} :
    FixesAll σ (Hyperimaginary.ofSet L A) ↔ σ.Fixes A := by
  simp only [FixesAll, forall_mem_image, Hyperimaginary.map_ofElem, Hyperimaginary.ofElem_inj]
  exact Iff.rfl

/-- A set that is definable with parameters is given by a formula in finitely many variables with
finitely many parameters. -/
theorem _root_.Set.Definable.exists_fin {M : Type*} [L.Structure M] {A : Set M} {α : Type u₁}
    {D : Set (α → M)} (hD : A.Definable L D) :
    ∃ (n m : ℕ) (f : Fin n → α) (d : Fin m → M) (φ : L.Formula (Fin n ⊕ Fin m)),
      Function.Injective f ∧ (∀ i, d i ∈ A) ∧ D = {x | φ.Realize (Sum.elim (x ∘ f) d)} := by
  obtain ⟨φ, rfl⟩ := definable_iff_exists_formula_sum.1 hD
  obtain ⟨m, n, g, f, φ', -, hf, hφ⟩ := φ.exists_fin_sum
  refine ⟨n, m, f, fun i => g i, φ'.relabel Sum.swap, hf, fun i => (g i).2, ?_⟩
  ext x
  refine (hφ M _ _).trans (Iff.trans ?_ Formula.realize_relabel.symm)
  rw [Sum.elim_swap]
  rfl

variable [BigMonster L Cardinal.univ.{l, l + 1} 𝕄] {A B C D : Set 𝕄} {α : Type u₁}

/-- If a formula divides over the set `C` of elements, then the set that it defines divides over
`C`. -/
theorem Formula.Divides.dividesOver [SmallerThan Cardinal.univ.{l, l + 1} C] {n m : ℕ}
    {d : Fin m → 𝕄} {φ : L.Formula (Fin n ⊕ Fin m)} (h : φ.Divides d C) (f : Fin n → α) :
    DividesOver (Hyperimaginary.ofSet L C) {x : α → 𝕄 | φ.Realize (Sum.elim (x ∘ f) d)} := by
  obtain ⟨k, c, hc, hk⟩ := Formula.divides_iff_exists_conjOver.1 h
  choose σ hσ hσc using hc
  refine ⟨k, fun i => (σ i).symm, fun i => fixesAll_ofSet_iff.2 (hσ i).symm,
    fun s hs ⟨x, hx⟩ => hk s hs ⟨x ∘ f, fun i hi => ?_⟩⟩
  have := hx i hi
  rwa [mem_ofPred_eq, Function.comp_assoc, Equiv.realize_sumElim_symm, hσc] at this

/-- If the set that is defined by a formula divides over the set `C` of elements, then the formula
divides over `C`. -/
theorem DividesOver.divides [SmallerThan Cardinal.univ.{l, l + 1} C] {n m : ℕ} {f : Fin n → α}
    (hf : Function.Injective f) {d : Fin m → 𝕄} {φ : L.Formula (Fin n ⊕ Fin m)} (a : α → 𝕄)
    (h : DividesOver (Hyperimaginary.ofSet L C) {x : α → 𝕄 | φ.Realize (Sum.elim (x ∘ f) d)}) :
    φ.Divides d C := by
  obtain ⟨k, σ, hσ, hk⟩ := h
  refine Formula.divides_iff_exists_conjOver.2 ⟨k, fun i => (σ i).symm ∘ d,
    fun i => ⟨_, (fixesAll_ofSet_iff.1 (hσ i)).symm, rfl⟩,
    fun s hs ⟨x, hx⟩ => hk s hs ⟨Function.extend f x a, fun i hi => ?_⟩⟩
  rw [mem_ofPred_eq, Function.comp_assoc, Function.extend_comp hf, ← (σ i).symm_symm,
    Equiv.realize_sumElim_symm]
  exact hx i hi

/-- For sets of elements, independence of sets of hyperimaginaries is nonforking independence. -/
theorem independent_ofSet_iff [SmallerThan Cardinal.univ.{l, l + 1} A]
    [SmallerThan Cardinal.univ.{l, l + 1} B] [SmallerThan Cardinal.univ.{l, l + 1} C] :
    Independent (Hyperimaginary.ofSet L A) (Hyperimaginary.ofSet L C)
      (Hyperimaginary.ofSet L B) ↔ L.ForkIndep C A B := by
  obtain ⟨a, ha⟩ : ∃ a : A → 𝕄, range a = A := ⟨(↑), Subtype.range_coe⟩
  rw [← ha]
  have h𝕄 : L.IsMonster Cardinal.univ.{l, l + 1} 𝕄 := BigMonster.isMonster
  have hC : Small.{l} C := smallerThan_univ_iff.1 inferInstance
  have hB : Small.{l} B := smallerThan_univ_iff.1 inferInstance
  have hA : Small.{l} A := smallerThan_univ_iff.1 inferInstance
  have : Small.{l} (Hyperimaginary.ofSet L C) := small_image _ _
  have : Small.{l} (Hyperimaginary.ofSet L B) := small_image _ _
  rw [h𝕄.independent_iff_not_forksOver]
  constructor
  · intro h n m φ b c hb hc hφ hf
    choose f hf' using hb
    obtain rfl : a ∘ f = b := funext hf'
    obtain ⟨r, K, ψ, d, hd, hψ⟩ := forks_iff_exists_divides.1 hf
    refine h ⟨range fun l : Fin r => {x : A → 𝕄 | (ψ l).Realize (Sum.elim (x ∘ f) (d l))},
      finite_range _, forall_mem_range.2 fun l => ⟨?_, (hd l).dividesOver f⟩, fun σ hσ => ?_⟩
    · refine definable_iff_exists_formula_sum.2 ⟨(ψ l).relabel
        (Sum.elim (fun i => .inr (f i)) fun j => .inl ⟨d l j, trivial⟩), Set.ext fun x => ?_⟩
      refine Iff.trans ?_ Formula.realize_relabel.symm
      rw [Sum.comp_elim]
      rfl
    · -- the formula `φ` is true for all tuples with the same type
      obtain ⟨hσC, hσB⟩ := fixesAll_union.1 hσ
      obtain ⟨l, hl⟩ := hψ (σ ∘ a ∘ f) (by
        have hc' : σ ∘ c = c := ((fixesAll_ofSet_iff.1 hσC).union
          (fixesAll_ofSet_iff.1 hσB)).comp_eq hc
        rw [← hc', ← Sum.comp_elim, StrongHomClass.realize_formula]
        exact hφ)
      exact ⟨_, mem_range_self l, hl⟩
  · rintro h ⟨𝓓, h𝓓, hdiv, hcov⟩
    -- the parameters of the sets that divide
    choose n m f d φ hf hd hφ using fun D : 𝓓 => (hdiv D.1 D.2).1.exists_fin
    have := h𝓓.to_subtype
    obtain ⟨σ, hσ, hW⟩ := IndepOf.exists_fixes (forkSmall_isIdealAt C) h (⋃ D : 𝓓, range (d D))
    obtain ⟨D, hD, haD⟩ := hcov σ (fixesAll_union.2
      ⟨fixesAll_ofSet_iff.2 (hσ.mono subset_union_left),
        fixesAll_ofSet_iff.2 (hσ.mono subset_union_right)⟩)
    have hdivD := (hdiv D hD).2
    have hφD : D = {x | (φ ⟨D, hD⟩).Realize (Sum.elim (x ∘ f ⟨D, hD⟩) (d ⟨D, hD⟩))} := hφ ⟨D, hD⟩
    rw [hφD] at haD hdivD
    exact hW (φ ⟨D, hD⟩) (σ ∘ a ∘ f ⟨D, hD⟩) (d ⟨D, hD⟩)
      (fun i => mem_image_of_mem σ (mem_range_self _))
      (fun i => .inr (.inr (mem_iUnion.2 ⟨⟨D, hD⟩, mem_range_self i⟩))) haD
      (hdivD.divides (hf _) a).forks

/-! ### Independence of hyperimaginaries -/

omit [L.BigMonster Cardinal.univ.{l, l + 1} 𝕄] in
/-- If all automorphisms over `X` fix the set `Y`, then `Y` is independent from everything from
which `X` is independent. -/
theorem Independent.of_forall_fixesAll {X Y S B : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)}
    (h : Independent X S B) (hXY : ∀ σ : 𝕄 ≃[L] 𝕄, FixesAll σ X → FixesAll σ Y) :
    Independent Y S B := by
  intro B' hB' hBB'
  obtain ⟨σ, hσ, hdiv⟩ := h B' hB' hBB'
  refine ⟨σ, hσ, fun b hb hind => ?_⟩
  obtain ⟨τ, hτ⟩ := hdiv b hb hind
  refine ⟨τ, fun n => ⟨(hτ n).1, (hτ n).2.1, ?_⟩⟩
  -- `τ n` and `τ 0` agree on `σ(X)`, and so they agree on `σ(Y)`
  have hfix : FixesAll (((τ 0).comp σ).symm.comp ((τ n).comp σ)) X := fun e he => by
    rw [← Hyperimaginary.map_map, ← Hyperimaginary.map_map, Hyperimaginary.map_symm_eq_iff,
      (hτ n).2.2 _ (mem_image_of_mem _ he), Hyperimaginary.map_map]
  rintro _ ⟨e, he, rfl⟩
  have := hXY _ hfix e he
  rwa [← Hyperimaginary.map_map, ← Hyperimaginary.map_map, Hyperimaginary.map_symm_eq_iff,
    ← Hyperimaginary.map_map] at this

/-- **Representatives.** Let `C` and `D` be sets of elements. If the hyperimaginary `e` is
independent from `D` over `C`, then it has a representative that is independent from `D` over
`C`. -/
theorem Independent.exists_rep [IsSimpleIn L 𝕄] [SmallerThan Cardinal.univ.{l, l + 1} C]
    [SmallerThan Cardinal.univ.{l, l + 1} D] {e : Hyperimaginary.{u, v, l + 1, l} L 𝕄}
    (h : Independent {e} (Hyperimaginary.ofSet L C) (Hyperimaginary.ofSet L D)) :
    ∃ x : e.sort.Index → 𝕄, Hyperimaginary.of e.sort x = e ∧ L.ForkIndep C (range x) D := by
  have h𝕄 : L.IsMonster Cardinal.univ.{l, l + 1} 𝕄 := BigMonster.isMonster
  have hC : Small.{l} C := smallerThan_univ_iff.1 inferInstance
  have hD : Small.{l} D := smallerThan_univ_iff.1 inferInstance
  obtain ⟨σ, hσ, hdiv⟩ := h (Hyperimaginary.ofSet L D) (small_image _ _) Subset.rfl
  -- a Morley sequence over `C` that begins with an enumeration of `D`
  obtain ⟨c, hc, hc₀⟩ := exists_isMorleySequenceOver L C ((↑) : D → 𝕄)
  choose d hd hdx using fun x : Hyperimaginary.ofSet L D => x.2
  obtain ⟨τ, hτ⟩ := hdiv (fun n x => Hyperimaginary.ofElem (c n ⟨d x, hd x⟩))
    (fun x => by rw [hc₀]; exact hdx x) (fun n i j => by
      obtain ⟨ρ, hρ, hρc⟩ := (isMorleySequenceOver_iff.1 hc).1.exists_fixes (J := Fin n) (e := i)
        (e' := j) fun k k' => i.lt_iff_lt.trans j.lt_iff_lt.symm
      exact ⟨ρ, fixesAll_ofSet_iff.2 hρ, fun m x => by
        rw [Hyperimaginary.map_ofElem]
        exact congrArg _ (congr_fun (hρc m) _)⟩)
  have hτC (n : ℕ) : (τ n).Fixes C := fixesAll_ofSet_iff.1 (hτ n).1
  have hτD (n : ℕ) (x : D) : τ n x = c n x := by
    have hx : Hyperimaginary.ofElem (x : 𝕄) ∈ Hyperimaginary.ofSet L D := mem_image_of_mem _ x.2
    have := (hτ n).2.1 ⟨_, hx⟩
    rw [Hyperimaginary.map_ofElem, Hyperimaginary.ofElem_inj] at this
    rw [this]
    exact congrArg (c n) (Subtype.ext (Hyperimaginary.ofElem_inj.1 (hdx ⟨_, hx⟩)))
  -- the common image `f` of `e`, and a representative of `f`
  set f := (e.map σ).map (τ 0) with hf
  have hfτ (n : ℕ) : (e.map σ).map (τ n) = f := (hτ n).2.2 _ (mem_image_of_mem _ rfl)
  let W : Set 𝕄 := C ∪ range f.rep ∪ D
  have hW : Small.{l} W := smallerThan_univ_iff.1 inferInstance
  -- the automorphisms over `C` that fix `f` move `D` along the sequence; we make this sequence
  -- indiscernible over `C` and the representative of `f`
  let a (n : ℕ) (w : W) : 𝕄 := τ n ((τ 0).symm w)
  obtain ⟨a', ha'⟩ := exists_isExtraction L a W
  let X : Set (W → 𝕄) := {x | ∃ ρ : 𝕄 ≃[L] 𝕄,
    FixesAll ρ (Hyperimaginary.ofSet L C ∪ {f}) ∧ ∀ w : W, ρ w = x w}
  have hX : W.TypeDefinable L X := h𝕄.typeDefinable_setOf_conjugate (by
    rintro _ (⟨x, hx, rfl⟩ | rfl)
    · rintro _ ⟨i, rfl⟩
      rw [Hyperimaginary.rep_ofElem]
      exact .inl (.inl hx)
    · exact subset_union_right.trans subset_union_left)
  have hD₀ (x : D) : (τ 0).symm x = x := by
    have := hτD 0 x
    rw [hc₀] at this
    exact (τ 0).injective (((τ 0).apply_symm_apply _).trans this.symm)
  obtain ⟨ρ, hρ, hρa⟩ : a' 0 ∈ X := by
    refine ha'.mem_of_typeDefinable (hX.preimage_comp fun w => ((0 : ℕ), w)) fun g _ => ?_
    refine ⟨(τ (g 0)).comp (τ 0).symm, fixesAll_union.2 ⟨fixesAll_ofSet_iff.2
      ((hτC _).comp (hτC 0).symm), ?_⟩, fun w => rfl⟩
    rintro _ rfl
    rw [← Hyperimaginary.map_map, hf, Hyperimaginary.map_symm_map, hfτ]
  let ι : D → W := fun x => ⟨x, .inr x.2⟩
  have haι (n : ℕ) : a n ∘ ι = c n := funext fun x => by
    change τ n ((τ 0).symm x) = c n x
    rw [hD₀, hτD]
  -- the new sequence is a Morley sequence over `C`, so it is independent from this representative
  have hcι : L.IsExtraction W c fun n => a' n ∘ ι := by
    have := ha'.comp_right ι
    simpa only [haι] using this
  obtain ⟨θ, hθ, hθc⟩ := hcι.exists_fixes (isMorleySequenceOver_iff.1 hc).1
    (subset_union_left.trans subset_union_left)
  have hmor : L.IsMorleySequenceOver C fun n => a' n ∘ ι := by
    simpa only [hθc] using hc.image_of_fixes hθ
  have hind := (hmor.forkIndep_of_isIndiscernibleSeq (D := range f.rep)
    (hcι.isIndiscernibleSeq.mono subset_union_left)).mono_right
      (range_subset_entries (a := fun n => a' n ∘ ι) (mem_univ 0))
  -- we go back to `e` and `D`
  let κ : 𝕄 ≃[L] 𝕄 := ρ.comp ((τ 0).comp σ)
  have hκC : κ.Fixes C := (fixesAll_ofSet_iff.1 (fixesAll_union.1 hρ).1).comp
    ((hτC 0).comp (fixesAll_ofSet_iff.1 (fixesAll_union.1 hσ).1))
  have hκD : κ '' D = range (a' 0 ∘ ι) := by
    have hσD := (fixesAll_ofSet_iff.1 (fixesAll_union.1 hσ).2).image_eq
    have hτ₀ : (τ 0).Fixes D := fun x hx => by
      have := hτD 0 ⟨x, hx⟩
      rwa [hc₀] at this
    rw [Equiv.image_comp, Equiv.image_comp, hσD, hτ₀.image_eq]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, (hρa (ι ⟨x, hx⟩)).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.2, hρa (ι x)⟩
  refine ⟨κ.symm ∘ f.rep, ?_, ?_⟩
  · have hef : e.map κ = f := by
      rw [← Hyperimaginary.map_map, ← Hyperimaginary.map_map]
      exact (fixesAll_union.1 hρ).2 f rfl
    calc Hyperimaginary.of e.sort (κ.symm ∘ f.rep) = f.map κ.symm :=
          (Hyperimaginary.map_eq_of κ.symm f).symm
      _ = e := by rw [← hef, Hyperimaginary.map_symm_map]
  · have := hind.image_of_fixes forkSmall_isInvariant hκC.symm
    rwa [← hκD, Equiv.symm_image_image, ← range_comp] at this

/-! ### Changing the base -/

/-- Compactness for conjugates of sequences of hyperimaginaries: if all finite initial segments of
two sequences are conjugate over `S`, then the sequences are conjugate over `S`. -/
theorem exists_fixesAll_of_forall_lt {S : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)}
    [SmallerThan Cardinal.univ.{l, l + 1} S] {J : Type u₂} [SmallerThan Cardinal.univ.{l, l + 1} J]
    {h h' : ℕ → J → Hyperimaginary.{u, v, l + 1, l} L 𝕄}
    (H : ∀ m, ∃ ρ : 𝕄 ≃[L] 𝕄, FixesAll ρ S ∧ ∀ n < m, ∀ j, (h n j).map ρ = h' n j) :
    ∃ ρ : 𝕄 ≃[L] 𝕄, FixesAll ρ S ∧ ∀ n j, (h n j).map ρ = h' n j := by
  have h𝕄 : L.IsMonster Cardinal.univ.{l, l + 1} 𝕄 := BigMonster.isMonster
  choose ρ hρ hρh using H
  -- a limit of the automorphisms, on the set `W` of all members of the representatives
  let W : Set 𝕄 := (⋃ e : S, range e.1.rep) ∪ ⋃ p : ℕ × J, range (h p.1 p.2).rep
  let W' : Set 𝕄 := W ∪ ⋃ p : ℕ × J, range (ρ (p.1 + 1) ∘ (h p.1 p.2).rep)
  have hW : Small.{l} W := smallerThan_univ_iff.1 inferInstance
  let z (m : ℕ) (w : W) : 𝕄 := ρ m w
  obtain ⟨y, hy⟩ := exists_realizesLimit L (seqLimit z) W'
  obtain ⟨σ, hσ, hσy⟩ : y ∈ {x : W → 𝕄 | ∃ σ : 𝕄 ≃[L] 𝕄, FixesAll σ S ∧ ∀ w : W, σ w = x w} := by
    refine hy.mem_of_typeDefinable ((h𝕄.typeDefinable_setOf_conjugate fun e he => ?_).mono
      subset_union_left) (eventually_seqLimit 0 fun m _ => ⟨ρ m, hρ m, fun w => rfl⟩)
    exact (subset_iUnion (fun e : S => range e.1.rep) ⟨e, he⟩).trans subset_union_left
  refine ⟨σ, hσ, fun n j => ?_⟩
  have hw (i) : (h n j).rep i ∈ W := .inr (mem_iUnion.2 ⟨(n, j), i, rfl⟩)
  have hrel : y ∈ {x : W → 𝕄 |
      (h n j).sort.rel (ρ (n + 1) ∘ (h n j).rep) (x ∘ fun i => ⟨(h n j).rep i, hw i⟩)} := by
    refine hy.mem_of_typeDefinable ((((h n j).sort.typeDefinable_rel_left _).preimage_comp
      fun i => (⟨(h n j).rep i, hw i⟩ : W)).mono ?_) (eventually_seqLimit (n + 1) fun m hm => ?_)
    · exact (subset_iUnion (fun p : ℕ × J => range (ρ (p.1 + 1) ∘ (h p.1 p.2).rep))
        (n, j)).trans subset_union_right
    · refine Hyperimaginary.of_eq_of.1 ?_
      have h₁ := (Hyperimaginary.map_eq_of (ρ (n + 1)) (h n j)).symm.trans
        (hρh (n + 1) n n.lt_succ_self j)
      have h₂ := (Hyperimaginary.map_eq_of (ρ m) (h n j)).symm.trans (hρh m n hm j)
      exact h₁.trans h₂.symm
  have h₁ := (Hyperimaginary.map_eq_of (ρ (n + 1)) (h n j)).symm.trans
    (hρh (n + 1) n n.lt_succ_self j)
  have h₂ : σ ∘ (h n j).rep = y ∘ fun i => ⟨(h n j).rep i, hw i⟩ :=
    funext fun i => hσy ⟨_, hw i⟩
  rw [← h₁, Hyperimaginary.map_eq_of σ, Hyperimaginary.of_eq_of, h₂]
  exact (h n j).sort.rel.symm hrel

/-- **Indiscernible sequences over representatives.** Let `b` be a sequence of copies of the set
`B'` of hyperimaginaries that is indiscernible over `S`. Then there are a set `S'` of
representatives of the members of `S` and automorphisms `tₙ` over `S'` that map `B'` to the members
of the sequence, such that the images `tₙ(W)` of a given set `W` of elements form an indiscernible
sequence over `S'`. Here `W` has to be replaced by a copy `κ(W)` over `S ∪ B'`. -/
theorem IndiscernibleOver.exists_fixes {S B' : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)}
    [SmallerThan Cardinal.univ.{l, l + 1} S] [SmallerThan Cardinal.univ.{l, l + 1} B']
    {b : ℕ → B' → Hyperimaginary.{u, v, l + 1, l} L 𝕄} (hb : IndiscernibleOver S b)
    (hb₀ : ∀ e, b 0 e = e) (W₀ : Set 𝕄) [SmallerThan Cardinal.univ.{l, l + 1} W₀] :
    ∃ (S' : Set 𝕄) (κ : 𝕄 ≃[L] 𝕄) (t : ℕ → 𝕄 ≃[L] 𝕄), SmallerThan Cardinal.univ.{l, l + 1} S' ∧
      (∀ σ : 𝕄 ≃[L] 𝕄, σ.Fixes S' → FixesAll σ S) ∧ FixesAll κ (S ∪ B') ∧
      (∀ n, (t n).Fixes S') ∧ (∀ n (e : B'), e.1.map (t n) = b n e) ∧ t 0 = .refl L 𝕄 ∧
        L.IsIndiscernibleSeq S' fun n (w : W₀) => t n (κ w) := by
  have h𝕄 : L.IsMonster Cardinal.univ.{l, l + 1} 𝕄 := BigMonster.isMonster
  -- automorphisms over `S` that give the members of the sequence
  have hg (n : ℕ) : ∃ g : 𝕄 ≃[L] 𝕄, FixesAll g S ∧ ∀ e : B', e.1.map g = b n e := by
    obtain ⟨g, hg, hgb⟩ := hb 1
      (OrderEmbedding.ofStrictMono (fun _ => 0) (Subsingleton.strictMono _))
      (OrderEmbedding.ofStrictMono (fun _ => n) (Subsingleton.strictMono _))
    exact ⟨g, hg, fun e => by simpa [hb₀] using hgb 0 e⟩
  choose g hg hgb using hg
  -- infinite subsequences are conjugate to the sequence, too
  have hsub (f : ℕ → ℕ) (hf : StrictMono f) :
      ∃ ρ : 𝕄 ≃[L] 𝕄, FixesAll ρ S ∧ ∀ n e, (b n e).map ρ = b (f n) e := by
    refine exists_fixesAll_of_forall_lt fun m => ?_
    obtain ⟨ρ, hρ, hρb⟩ := hb m (Fin.valOrderEmb m)
      (OrderEmbedding.ofStrictMono (fun i => f i) (hf.comp Fin.val_strictMono))
    exact ⟨ρ, hρ, fun n hn e => hρb ⟨n, hn⟩ e⟩
  -- representatives of all members of `S`, of `B'` and of the sequence
  let R : Set 𝕄 := ⋃ e : S, range e.1.rep
  let W : Set 𝕄 := R ∪ (⋃ e : B', range e.1.rep) ∪ W₀
  let V : Set 𝕄 := R ∪ ⋃ p : ℕ × B', range (g p.1 ∘ p.2.1.rep)
  have hWs : Small.{l} W := smallerThan_univ_iff.1 inferInstance
  have hVs : Small.{l} V := smallerThan_univ_iff.1 inferInstance
  have hRW : R ⊆ W := subset_union_left.trans subset_union_left
  have hRV : R ⊆ V := subset_union_left
  have hSR (e) (he : e ∈ S) : range e.rep ⊆ R := subset_iUnion (fun e : S => range e.1.rep) ⟨e, he⟩
  have hwB (e : B') (i) : e.1.rep i ∈ W := .inl (.inr (mem_iUnion.2 ⟨e, i, rfl⟩))
  have hvB (n : ℕ) (e : B') (i) : g n (e.1.rep i) ∈ V := .inr (mem_iUnion.2 ⟨(n, e), i, rfl⟩)
  -- the condition that a sequence of copies of `W` gives a conjugate of the sequence `b`
  let X : Set (ℕ × W → 𝕄) := {x | ∃ ρ : 𝕄 ≃[L] 𝕄, FixesAll ρ S ∧ ∀ n (e : B'),
    (b n e).map ρ = Hyperimaginary.of e.1.sort fun i => x (n, ⟨e.1.rep i, hwB e i⟩)}
  have hX : (W ∪ V).TypeDefinable L X := by
    refine typeDefinable_of_forall_realizesLimit fun 𝒰 x h𝒰 hx => ?_
    have h (x : ℕ × W → 𝕄) : ∃ ρ : 𝕄 ≃[L] 𝕄, x ∈ X → FixesAll ρ S ∧ ∀ n (e : B'),
        (b n e).map ρ = Hyperimaginary.of e.1.sort fun i => x (n, ⟨e.1.rep i, hwB e i⟩) := by
      by_cases hx : x ∈ X
      · obtain ⟨ρ, hρ⟩ := hx
        exact ⟨ρ, fun _ => hρ⟩
      · exact ⟨.refl L 𝕄, fun h => absurd h hx⟩
    choose ρ hρ using h
    let F (x : ℕ × W → 𝕄) : (ℕ × W) ⊕ V → 𝕄 := Sum.elim x fun w => ρ x w
    obtain ⟨y, hy⟩ := exists_realizesLimit L (𝒰.map F) (W ∪ V)
    have h₁ : L.RealizesLimit 𝒰 (W ∪ V) (y ∘ Sum.inl) := by
      have := hy.comp Sum.inl
      rwa [Ultrafilter.map_map, show ((fun x : (ℕ × W) ⊕ V → 𝕄 => x ∘ Sum.inl) ∘ F) = id from rfl,
        Ultrafilter.map_id] at this
    obtain ⟨θ, hθ, hθy⟩ := h₁.conjOver hx
    replace hy := hy.image hθ
    have hmem {Y : Set ((ℕ × W) ⊕ V → 𝕄)} (hY : (W ∪ V).TypeDefinable L Y)
        (h : ∀ x ∈ X, F x ∈ Y) : θ ∘ y ∈ Y :=
      hy.mem_of_typeDefinable hY (h𝒰.mono h)
    obtain ⟨σ, hσ, hσy⟩ := hmem (((h𝕄.typeDefinable_setOf_conjugate (A := S) (W := V)
      fun e he => (hSR e he).trans hRV).preimage_comp Sum.inr).mono subset_union_right)
      fun x hx => ⟨ρ x, (hρ x hx).1, fun w => rfl⟩
    refine ⟨σ, hσ, fun n e => ?_⟩
    have hrel := hmem ((e.1.sort.typeDefinable.preimage_comp (Sum.elim
      (fun i => Sum.inr ⟨_, hvB n e i⟩) fun i => Sum.inl (n, ⟨_, hwB e i⟩))).mono (empty_subset _))
      fun x hx => by
        have := (hρ x hx).2 n e
        rw [← hgb, Hyperimaginary.map_map, Hyperimaginary.map_eq_of] at this
        exact Hyperimaginary.of_eq_of.1 this
    rw [← hgb, Hyperimaginary.map_map, Hyperimaginary.map_eq_of, Hyperimaginary.of_eq_of]
    have e₁ : (σ.comp (g n)) ∘ e.1.rep = (θ ∘ y) ∘ fun i => Sum.inr ⟨_, hvB n e i⟩ :=
      funext fun i => hσy ⟨_, hvB n e i⟩
    have e₂ : (fun i => x (n, ⟨_, hwB e i⟩)) = (θ ∘ y) ∘ fun i => Sum.inl (n, ⟨_, hwB e i⟩) :=
      funext fun i => (congr_fun hθy _).symm
    rw [e₁, e₂]
    exact hrel
  -- we make the copies of `W` indiscernible over the representatives
  obtain ⟨a', ha'⟩ := exists_isExtraction L (fun n (w : W) => g n w) (W ∪ V)
  obtain ⟨ρ, hρ, hρb⟩ : (fun p : ℕ × W => a' p.1 p.2) ∈ X := ha'.mem_of_typeDefinable hX
    fun f hf => by
      obtain ⟨ρ, hρ, hρb⟩ := hsub f hf
      refine ⟨ρ, hρ, fun n e => ?_⟩
      rw [hρb, ← hgb, Hyperimaginary.map_eq_of]
      rfl
  obtain ⟨h, hh, hha⟩ : a' 0 ∈ {x : W → 𝕄 | ∃ σ : 𝕄 ≃[L] 𝕄, FixesAll σ S ∧ ∀ w : W, σ w = x w} := by
    refine ha'.mem_of_typeDefinable (((h𝕄.typeDefinable_setOf_conjugate (A := S) (W := W)
      fun e he => (hSR e he).trans hRW).preimage_comp fun w => ((0 : ℕ), w)).mono
        subset_union_left) fun f _ => ⟨g (f 0), hg _, fun w => rfl⟩
  have ht (n : ℕ) : ∃ t : 𝕄 ≃[L] 𝕄, t.Fixes R ∧ t ∘ a' 0 = a' n ∧ (n = 0 → t = .refl L 𝕄) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨.refl L 𝕄, .refl R, rfl, fun _ => rfl⟩
    · obtain ⟨t, ht, hta⟩ := ha'.isIndiscernibleSeq.conjOver 0 n
      exact ⟨t, ht.mono (hRW.trans subset_union_left), hta, fun h => absurd h hn.ne'⟩
  choose t ht hta ht₀ using ht
  -- the image of a member of `B'` under `ρ`, and the images under `ρ` and `t n`
  have hρ₀ (e : B') : e.1.map ρ = Hyperimaginary.of e.1.sort fun i => a' 0 ⟨_, hwB e i⟩ := by
    have := hρb 0 e
    rwa [hb₀] at this
  have hρt (n : ℕ) (e : B') : (e.1.map ρ).map (t n) = (b n e).map ρ := by
    rw [hρ₀, hρb, Hyperimaginary.map_of]
    exact congrArg _ (funext fun i => congr_fun (hta n) _)
  refine ⟨ρ.symm '' R, ρ.symm.comp h, fun n => ρ.symm.comp ((t n).comp ρ), inferInstance,
    fun σ hσ e he => ?_, fixesAll_union.2 ⟨hρ.symm.comp hh, fun e he => ?_⟩, fun n => ?_,
    fun n e => ?_, ?_, ?_⟩
  · have he' : Hyperimaginary.of e.sort (ρ.symm ∘ e.rep) = e :=
      (Hyperimaginary.map_eq_of ρ.symm e).symm.trans (hρ.symm e he)
    have hfix : σ ∘ ρ.symm ∘ e.rep = ρ.symm ∘ e.rep :=
      hσ.comp_eq fun i => mem_image_of_mem _ (hSR e he ⟨i, rfl⟩)
    conv_lhs => rw [← he', Hyperimaginary.map_of, hfix, he']
  · rw [← Hyperimaginary.map_map, Hyperimaginary.map_symm_eq_iff, hρ₀ ⟨e, he⟩,
      Hyperimaginary.map_eq_of]
    exact congrArg _ (funext fun i => hha ⟨_, hwB ⟨e, he⟩ i⟩)
  · rintro _ ⟨w, hw, rfl⟩
    change ρ.symm (t n (ρ (ρ.symm w))) = ρ.symm w
    rw [ρ.apply_symm_apply, ht n w hw]
  · rw [← Hyperimaginary.map_map, ← Hyperimaginary.map_map, hρt, Hyperimaginary.map_symm_map]
  · change ρ.symm.comp ((t 0).comp ρ) = _
    rw [ht₀ 0 rfl]
    ext x
    exact ρ.symm_apply_apply x
  · have := ((ha'.isIndiscernibleSeq.mono (hRW.trans subset_union_left)).image ρ.symm).comp_right
      fun w : W₀ => (⟨w, .inr w.2⟩ : W)
    convert this using 1
    funext n w
    change ρ.symm (t n (ρ (ρ.symm (h w)))) = ρ.symm (a' n ⟨w, .inr w.2⟩)
    rw [ρ.apply_symm_apply, hha ⟨w, .inr w.2⟩]
    exact congrArg ρ.symm (congr_fun (hta n) _)

section

variable {E S B' B'' D₁ D₂ : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)}
  [SmallerThan Cardinal.univ.{l, l + 1} S] [SmallerThan Cardinal.univ.{l, l + 1} B']

/-- If the type of `E` over `S ∪ B''` does not divide over `S`, then neither does its restriction to
`S ∪ B'`, for `B' ⊆ B''`. -/
theorem NotDivides.mono_right [SmallerThan Cardinal.univ.{l, l + 1} B''] (h : NotDivides E S B'')
    (hB : B' ⊆ B'') : NotDivides E S B' := by
  intro b hb₀ hb
  obtain ⟨S', κ, t, _, hS', hκ, ht, htb, ht₀, hind⟩ := hb.exists_fixes hb₀
    (⋃ e : B'', range e.1.rep)
  obtain ⟨hκS, hκB⟩ := fixesAll_union.1 hκ
  obtain ⟨τ, hτ⟩ := h (fun n e => ((e.1.map κ).map (t n)).map κ.symm)
    (fun e => by rw [ht₀, Hyperimaginary.map_refl, Hyperimaginary.map_symm_map]) (fun n i j => by
      obtain ⟨σ, hσ, hσt⟩ := hind.exists_fixes (J := Fin n) (e := i) (e' := j)
        fun k k' => i.lt_iff_lt.trans j.lt_iff_lt.symm
      refine ⟨κ.symm.comp (σ.comp κ), hκS.symm.comp ((hS' σ hσ).comp hκS), fun m e => ?_⟩
      rw [← Hyperimaginary.map_map, ← Hyperimaginary.map_map, Hyperimaginary.map_map_symm]
      refine congrArg _ ?_
      rw [Hyperimaginary.map_map, Hyperimaginary.map_map, Hyperimaginary.map_map]
      exact Hyperimaginary.map_congr fun k => congr_fun (hσt m) ⟨_, mem_iUnion.2 ⟨e, k, rfl⟩⟩)
  refine ⟨fun n => κ.comp (τ n), fun n => ⟨hκS.comp (hτ n).1, fun e => ?_, fun e he => ?_⟩⟩
  · rw [← Hyperimaginary.map_map, (hτ n).2.1 ⟨e, hB e.2⟩, Hyperimaginary.map_map_symm,
      hκB e e.2, htb]
  · rw [← Hyperimaginary.map_map, ← Hyperimaginary.map_map, (hτ n).2.2 e he]

/-- If `E` is independent from `D₁` over `S`, then `E` is independent over `S` from everything that
is fixed by the automorphisms over `S ∪ D₁`. -/
theorem Independent.mono_right [SmallerThan Cardinal.univ.{l, l + 1} D₁] (h : Independent E S D₁)
    (hD : ∀ σ : 𝕄 ≃[L] 𝕄, FixesAll σ (S ∪ D₁) → FixesAll σ D₂) : Independent E S D₂ := by
  intro B' hB' hD₂
  have : SmallerThan Cardinal.univ.{l, l + 1} B' := smallerThan_univ_iff.2 hB'
  obtain ⟨σ, hσ, hdiv⟩ := h (B' ∪ D₁) (smallerThan_univ_iff.1 inferInstance) subset_union_right
  exact ⟨σ, fixesAll_union.2 ⟨(fixesAll_union.1 hσ).1, hD σ hσ⟩, hdiv.mono_right subset_union_left⟩

/-- If `E` is independent over `S` from all small sets of elements, then it is independent over `S`
from all small sets. -/
theorem independent_of_forall_right (hD : Small.{l} D₂) (h : ∀ W : Set 𝕄,
    SmallerThan Cardinal.univ.{l, l + 1} W → Independent E S (Hyperimaginary.ofSet L W)) :
    Independent E S D₂ := by
  -- the members of `D₂` have representatives in the set `W`
  have := smallerThan_univ_iff.2 hD
  let W : Set 𝕄 := ⋃ e : D₂, range e.1.rep
  refine (h W inferInstance).mono_right fun σ hσ e he => ?_
  exact (Hyperimaginary.map_congr (τ := .refl L 𝕄) fun i => fixesAll_ofSet_iff.1
    (fixesAll_union.1 hσ).2 _ (mem_iUnion.2 ⟨⟨e, he⟩, i, rfl⟩)).trans e.map_refl

/-- **Reduction to sets of elements.** If `E` is independent from every small set of elements over
every set of representatives of the members of `S`, then `E` is independent from every set over
`S`. -/
theorem independent_of_forall_ofSet
    (h : ∀ S' W : Set 𝕄, SmallerThan Cardinal.univ.{l, l + 1} S' →
      SmallerThan Cardinal.univ.{l, l + 1} W → (∀ σ : 𝕄 ≃[L] 𝕄, σ.Fixes S' → FixesAll σ S) →
        Independent E (Hyperimaginary.ofSet L S') (Hyperimaginary.ofSet L W)) :
    Independent E S B'' := by
  intro B' hB' _
  have : SmallerThan Cardinal.univ.{l, l + 1} B' := smallerThan_univ_iff.2 hB'
  refine ⟨.refl L 𝕄, fixesAll_refl _, ?_⟩
  rw [(image_congr fun e _ => Hyperimaginary.map_refl e).trans (image_id' E)]
  intro b hb₀ hb
  obtain ⟨S', κ, t, _, hS', hκ, ht, htb, ht₀, hind⟩ := hb.exists_fixes hb₀
    (⋃ e : B', range e.1.rep)
  obtain ⟨-, hκB⟩ := fixesAll_union.1 hκ
  set W : Set 𝕄 := κ '' ⋃ e : B', range e.1.rep with hW
  have hWs : Small.{l} W := smallerThan_univ_iff.1 inferInstance
  obtain ⟨σ, hσ, hdiv⟩ := h S' W ‹_› inferInstance hS' (Hyperimaginary.ofSet L W)
    (small_image _ _) Subset.rfl
  obtain ⟨τ, hτ⟩ := hdiv (fun n x => x.1.map (t n)) (fun x => by
    rw [ht₀, Hyperimaginary.map_refl]) (fun n i j => by
      obtain ⟨θ, hθ, hθt⟩ := hind.exists_fixes (J := Fin n) (e := i) (e' := j)
        fun k k' => i.lt_iff_lt.trans j.lt_iff_lt.symm
      refine ⟨θ, fixesAll_ofSet_iff.2 hθ, ?_⟩
      rintro m ⟨_, _, ⟨w, hw, rfl⟩, rfl⟩
      simp only [Hyperimaginary.map_ofElem]
      exact congrArg _ (congr_fun (hθt m) ⟨w, hw⟩))
  have hσW : σ.Fixes W := fixesAll_ofSet_iff.1 (fixesAll_union.1 hσ).2
  have hτW (n : ℕ) (w) (hw : w ∈ W) : τ n w = t n w := by
    have := (hτ n).2.1 ⟨_, mem_image_of_mem _ hw⟩
    rwa [Hyperimaginary.map_ofElem, Hyperimaginary.map_ofElem, Hyperimaginary.ofElem_inj] at this
  refine ⟨fun n => (τ n).comp σ, fun n => ⟨(hS' _ (fixesAll_ofSet_iff.1 (hτ n).1)).comp
    (hS' _ (fixesAll_ofSet_iff.1 (fixesAll_union.1 hσ).1)), fun e => ?_, fun e he => ?_⟩⟩
  · -- the members of `B'` have representatives in `W`
    have he : Hyperimaginary.of e.1.sort (κ ∘ e.1.rep) = e.1 :=
      (Hyperimaginary.map_eq_of κ e.1).symm.trans (hκB e.1 e.2)
    rw [← htb n e, ← he, Hyperimaginary.map_of, Hyperimaginary.map_of]
    refine congrArg _ (funext fun i => ?_)
    have hw : κ (e.1.rep i) ∈ W := mem_image_of_mem _ (mem_iUnion.2 ⟨e, i, rfl⟩)
    change τ n (σ (κ (e.1.rep i))) = t n (κ (e.1.rep i))
    rw [hσW _ hw, hτW n _ hw]
  · rw [← Hyperimaginary.map_map, ← Hyperimaginary.map_map]
    exact (hτ n).2.2 _ (mem_image_of_mem _ he)

end

end FirstOrder.Language
