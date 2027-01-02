module

public import Formalized.P0107.Basic
public import Formalized.Vendor.VaughtTransfer.ModelBorelSyntax

/-!
Borel reductions for the exceptional and principal pieces of the transfer.
Both arguments descend a measurable map along a Borel surjection. In particular
they require no choice of *measurable* witnesses for the transfer.
-/

@[expose] public section

set_option maxHeartbeats 2000000

open Transfer VaughtChallenge Transfer.ModelBorel FirstOrder Set MeasureTheory

namespace P0107

variable {L : Language.{0,0}} [hL : Countable L.Symbols] {T : L.Theory}
  {D : Set (NatModel T)}

private theorem std_equiv {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] (e : X ≃ᵐ Y) : StandardBorelSpace X := by
  let := upgradeStandardBorel Y
  let : TopologicalSpace X := TopologicalSpace.induced e inferInstance
  exact ⟨‹TopologicalSpace X›, e.measurableEmbedding.borelSpace ⟨rfl⟩,
    e.toEquiv.polishSpace_induced⟩

private theorem coords_countable {S : ℕ → Type} (hc : Countable (Σ n, S n)) :
    Countable (Coordinates S) := by
  let g : Coordinates S → Σ s : (Σ n, S n), Fin s.1 → ℕ :=
    fun ⟨n,f,a⟩ => ⟨⟨n,f⟩,a⟩
  have hi : Function.Injective g := by
    rintro ⟨n,f,a⟩ ⟨m,r,b⟩ h
    cases h
    rfl
  exact hi.countable

/-- Every Borel subspace of the coded model space is standard Borel. -/
theorem std_models (hD : MeasurableSet D) : StandardBorelSpace D := by
  have : Countable (Coordinates L.Functions) := coords_countable inferInstance
  have : Countable (Coordinates L.Relations) :=
    coords_countable (@Function.Injective.countable _ _ hL _ Sum.inr_injective)
  have : StandardBorelSpace (Tables L) := by unfold Tables; infer_instance
  have := (restrict_embedding hD).measurableSet_range.standardBorel
  exact std_equiv (restrict_embedding hD).equivRange

/-- The first projection covers the base, and the value at a point agrees
with the Borel value of any witness. This uses analytic separation via
`Measurable.measurable_comp_iff_of_surjective`. -/
private theorem by_witness {X Y Z : Type}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace Z] {s : Set (X × Y)} (hs : MeasurableSet s)
    (total : ∀ x, ∃ y, (x, y) ∈ s) {F : X → Z} {G : Y → Z} (hG : Measurable G)
    (value : ∀ x y, (x, y) ∈ s → F x = G y) : Measurable F := by
  have := hs.standardBorel
  have h₁ : Measurable (fun p : s => p.val.1) := measurable_fst.comp measurable_subtypeVal
  have surj : Function.Surjective (fun p : s => p.val.1) := by
    intro x
    obtain ⟨y, hy⟩ := total x
    exact ⟨⟨(x,y),hy⟩, rfl⟩
  apply (h₁.measurable_comp_iff_of_surjective surj).mp
  have e : (F ∘ fun p : s => p.val.1) = fun p : s => G p.val.2 :=
    funext fun p => value _ _ p.property
  rw [e]
  exact hG.comp (measurable_snd.comp measurable_subtypeVal)

/-- No measurable section is required. Any Borel map onto the
eventual-equality classes lets a real-valued complete invariant descend. -/
theorem descend_smooth (hD : MeasurableSet D) (g : D → Bits) (hg : Measurable g)
    (onto : ∀ y : Bits, ∃ x : D, Agree (g x) y)
    (f : D → ℝ) (hf : Measurable f)
    (hfg : ∀ x y, Agree (g x) (g y) ↔ f x = f y) :
    ∃ h : Bits → ℝ, Measurable h ∧ ∀ x y, Agree x y ↔ h x = h y := by
  have := std_models hD
  choose r hr using onto
  refine ⟨fun y => f (r y), ?_, ?_⟩
  · have hm : MeasurableSet {p : Bits × D | Agree (g p.2) p.1} :=
      ((hg.comp measurable_snd).prodMk measurable_fst) agree_measurable
    exact by_witness hm (fun y => ⟨r y,hr y⟩) hf fun y x h => (hfg _ _).mp
      (agree_equivalence.trans (hr y) (agree_equivalence.symm h))
  · intro x y
    rw [← hfg]
    exact ⟨fun h => agree_equivalence.trans (agree_equivalence.trans (hr x) h)
      (agree_equivalence.symm (hr y)), fun h => agree_equivalence.trans
        (agree_equivalence.symm (hr x)) (agree_equivalence.trans h (hr y))⟩

/-- The permutation is supplied as an ordinary point of Baire space.
The two model structures on the same carrier are made explicit. -/
private def Carries (M N : NatModel T) (u : ℕ → ℕ) : Prop :=
  Function.Bijective u ∧
  (∀ a : Coordinates L.Functions, u ((tables M).1 a) =
    (tables N).1 ⟨a.1, a.2.1, u ∘ a.2.2⟩) ∧
  (∀ a : Coordinates L.Relations, (tables M).2 a =
    (tables N).2 ⟨a.1, a.2.1, u ∘ a.2.2⟩)

omit hL in
private theorem iso_iff_carries (M N : NatModel T) :
    Isomorphic M N ↔ ∃ u, Carries M N u := by
  classical
  constructor
  · rintro ⟨e⟩
    let u := @Language.Equiv.toEquiv L ℕ ℕ M.val N.val e
    refine ⟨u, u.bijective, ?_, ?_⟩
    · rintro ⟨n,f,a⟩
      exact @Language.Equiv.map_fun' L ℕ ℕ M.val N.val e n f a
    · rintro ⟨n,r,a⟩
      apply Bool.eq_iff_iff.mpr
      simpa only [tables,decide_eq_true_eq] using!
        (@Language.Equiv.map_rel' L ℕ ℕ M.val N.val e n r a).symm
  · rintro ⟨u,hu,hf,hr⟩
    refine ⟨@Language.Equiv.mk L ℕ ℕ M.val N.val (Equiv.ofBijective u hu) ?_ ?_⟩
    · intro n f a
      exact hf ⟨n,f,a⟩
    · intro n r a
      have h := Bool.eq_iff_iff.mp (hr ⟨n,r,a⟩)
      simpa only [tables,decide_eq_true_eq] using! h.symm

private theorem measurable_bijective :
    Measurable (fun u : ℕ → ℕ => Function.Bijective u) := by
  apply Measurable.and
  · change Measurable (fun u : ℕ → ℕ => ∀ i j, u i = u j → i = j)
    exact Measurable.forall fun i => Measurable.forall fun j =>
      ((measurable_pi_apply i).eq (measurable_pi_apply j)).imp measurable_const
  · exact Measurable.forall fun j => Measurable.exists fun i =>
      (measurable_pi_apply i).eq measurable_const

private theorem at_argument {X I A : Type} [MeasurableSpace X] [MeasurableSpace A]
    [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    (f : X → I → A) (hf : ∀ i, Measurable (fun x => f x i))
    {a : X → I} (ha : Measurable a) : Measurable (fun x => f x (a x)) :=
  (measurable_from_prod_countable_left (f := fun p : X × I => f p.1 p.2) hf).comp
    (measurable_id.prodMk ha)

/-- All checks on a proposed isomorphism are Borel in both interpretations and
the proposed map, including nullary symbols. -/
private theorem measurable_carries {X : Type} [MeasurableSpace X]
    {M N : X → NatModel T} {u : X → ℕ → ℕ}
    (hm : Measurable M) (hn : Measurable N) (hu : Measurable u) :
    Measurable (fun x => Carries (M x) (N x) (u x)) := by
  have : Countable (Coordinates L.Functions) := coords_countable inferInstance
  have : Countable (Coordinates L.Relations) :=
    coords_countable (@Function.Injective.countable _ _ hL _ Sum.inr_injective)
  have h₁ := (tables_embedding T).measurable.comp hm
  have h₂ := (tables_embedding T).measurable.comp hn
  refine Measurable.and (measurable_bijective.comp hu)
    (Measurable.and (Measurable.forall ?_) (Measurable.forall ?_))
  · rintro ⟨n,f,a⟩
    have ha : Measurable (fun x => u x ∘ a) := Measurable.of_eval fun _ => hu.eval
    exact (at_argument u (fun _ => hu.eval) h₁.fst.eval).eq
      (at_argument (fun x b => (tables (N x)).1 ⟨n,f,b⟩) (fun _ => h₂.fst.eval) ha)
  · rintro ⟨n,r,a⟩
    have ha : Measurable (fun x => u x ∘ a) := Measurable.of_eval fun _ => hu.eval
    exact h₁.snd.eval.eq
      (at_argument (fun x b => (tables (N x)).2 ⟨n,r,b⟩) (fun _ => h₂.snd.eval) ha)

/-- On a Borel family with countably many isomorphism classes the class labels
can be made measurable. For each class choose any representative. The witnesses
are a class label and an isomorphism to its representative. -/
theorem small_reduction (hD : MeasurableSet D) (hc : (cls '' D).Countable) :
    ∃ f : D → ℕ, Measurable f ∧ ∀ x y : D, Isomorphic x.val y.val ↔ f x = f y := by
  let I := (cls '' D : Set (IsoClasses T))
  have : Countable I := hc.to_subtype
  let : MeasurableSpace I := ⊤
  have := std_models hD
  let label : D → I := fun x => ⟨cls x.val, mem_image_of_mem _ x.property⟩
  let rep : I → NatModel T := fun i => i.val.out
  have class_rep (i : I) : cls (rep i) = i.val := Quotient.out_eq _
  let s : Set (D × I × (ℕ → ℕ)) :=
    {p | Carries p.1.val (rep p.2.1) p.2.2}
  have hs : MeasurableSet s := by
    exact (measurable_carries (measurable_subtypeVal.comp measurable_fst)
      ((measurable_of_countable rep).comp measurable_snd.fst) measurable_snd.snd).setOf
  have total (x : D) : ∃ y, (x,y) ∈ s := by
    have hx : Isomorphic x.val (rep (label x)) := cls_eq.mp (class_rep (label x)).symm
    obtain ⟨u,hu⟩ := (iso_iff_carries _ _).mp hx
    exact ⟨(label x,u),hu⟩
  have hl : Measurable label := by
    refine by_witness hs total measurable_fst ?_
    rintro x ⟨i,u⟩ h
    have hx : Isomorphic x.val (rep i) := (iso_iff_carries _ _).mpr ⟨u,h⟩
    exact Subtype.ext ((cls_eq.mpr hx).trans (class_rep i))
  obtain ⟨e,he⟩ := Countable.exists_injective_nat I
  refine ⟨e ∘ label, (measurable_of_countable e).comp hl, fun x y => ?_⟩
  exact cls_eq.symm.trans ⟨fun h => congrArg e (Subtype.ext h),
    fun h => congrArg Subtype.val (he h)⟩

end P0107
