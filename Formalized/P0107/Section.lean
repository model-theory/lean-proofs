module

public import Formalized.P0107.Smooth

/-!
# Lifting on a residual set

For a continuous surjection from Baire space, look at the images of all
prefix cylinders. Replace such an image by the closed set of points at
which it is nonmeagre in every neighborhood. This operation preserves
countable unions up to a meagre error. On a single residual set, a branch
of these closed sets can therefore be chosen measurably, giving a lift.
-/

@[expose] public section

set_option maxHeartbeats 2000000
open Set Filter Topology TopologicalSpace MeasureTheory
open scoped Classical
namespace P0107
namespace Generic

/-- The points where every neighborhood meets the set nonmeagrely. -/
def support (s : Set Bits) : Set Bits :=
  {x | ∀ u : Set Bits, IsOpen u → x ∈ u → ∃ᶠ y in residual Bits, y ∈ u ∧ y ∈ s}

theorem closed_support (s : Set Bits) : IsClosed (support s) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  change ¬ (∀ u : Set Bits, IsOpen u → x ∈ u → ∃ᶠ y in residual Bits, y ∈ u ∧ y ∈ s) at hx
  push Not at hx
  obtain ⟨u,hu,hxu,h⟩ := hx
  refine ⟨u,fun z hz h' => ?_,hu,hxu⟩
  obtain ⟨y,⟨hy,hys⟩,hs⟩ := ((h' u hu hz).and_eventually h).exists
  exact hs hy hys

theorem almost_support (s : Set Bits) :
    ∀ᶠ x in residual Bits, x ∈ s → x ∈ support s := by
  obtain ⟨b,hb,_,basis⟩ := exists_countable_basis Bits
  have := hb.to_subtype
  have aux : ∀ᶠ x in residual Bits, ∀ u : b, x ∈ u.val → x ∈ s →
      ∃ᶠ y in residual Bits, y ∈ u.val ∧ y ∈ s := by
    refine eventually_countable_forall.mpr fun u => ?_
    by_cases h : ∃ᶠ y in residual Bits, y ∈ u.val ∧ y ∈ s
    · exact Eventually.of_forall fun _ _ _ => h
    · filter_upwards [not_frequently.mp h] with x hx hxu hxs
      exact (hx ⟨hxu,hxs⟩).elim
  filter_upwards [aux] with x hx hxs
  intro u hu hxu
  obtain ⟨v,hv,hxv,hvu⟩ := basis.exists_subset_of_mem_open hxu hu
  exact (hx ⟨v,hv⟩ hxv hxs).mono fun _ h => ⟨hvu h.1,h.2⟩

theorem supported_subset {s t : Set Bits} (h : ∀ᶠ x in residual Bits, x ∈ s → x ∈ t) :
    support s ⊆ closure t := by
  intro x hx
  rw [mem_closure_iff]
  intro u hu hxu
  obtain ⟨y,⟨hy,hs⟩,ht⟩ := ((hx u hu hxu).and_eventually h).exists
  exact ⟨y,hy,ht hs⟩

theorem support_union (s : ℕ → Set Bits) :
    ∀ᶠ x in residual Bits, x ∈ support (⋃ i, s i) → ∃ i, x ∈ support (s i) := by
  let t := ⋃ i, support (s i)
  have ht : MeasurableSet t :=
    MeasurableSet.iUnion fun i => (closed_support _).measurableSet
  obtain ⟨u,hu,he⟩ := ht.residualEq_isOpen
  have eq := eventuallyEqSet_iff.mp he
  have hs : ∀ᶠ x in residual Bits, x ∈ ⋃ i, s i → x ∈ u := by
    have aux : ∀ᶠ x in residual Bits, ∀ i, x ∈ s i → x ∈ support (s i) :=
      eventually_countable_forall.mpr fun i => almost_support (s i)
    filter_upwards [aux,eq] with x hx hx' h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact hx'.mp (Set.mem_iUnion.mpr ⟨i,hx i hi⟩)
  filter_upwards [eq,eventuallyEqSet_iff.mp (closure_residualEq hu.isLocallyClosed)]
    with x hx hc h
  exact Set.mem_iUnion.mp (hx.mpr (hc.mp (supported_subset hs h)))

/-- A prefix of length `n` in Baire space. -/
abbrev Word (n : ℕ) := Fin n → ℕ

/-- Baire space, used to parametrize a nonempty analytic set. -/
abbrev Source := ℕ → ℕ

variable {n : ℕ}

/-- Extend a prefix by a final digit. -/
def append (a : Word n) (k : ℕ) : Word (n+1) := Fin.snoc a k

/-- The cylinder of all infinite extensions of a prefix. -/
def cone (a : Word n) : Set Source := {z | ∀ i : Fin n, z i = a i}

theorem cone_union (a : Word n) : (⋃ k, cone (append a k)) = cone a := by
  ext z
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨k,h⟩ i
    simpa [append] using h i.castSucc
  · intro h
    refine ⟨z n, ?_⟩
    intro i
    cases i using Fin.lastCases with
    | last => simp [append]
    | cast i => simpa [append] using h i

variable (p : Source → Bits)

/-- Points admitting an active empty prefix and a successor for every active prefix. -/
def domain : Set Bits :=
  {x | x ∈ support (p '' cone (n := 0) Fin.elim0) ∧
    ∀ n (a : Word n), x ∈ support (p '' cone a) →
      ∃ k, x ∈ support (p '' cone (append a k))}

theorem domain_residual (h : Function.Surjective p) : domain p ∈ residual Bits := by
  have hzero : p '' cone (n := 0) Fin.elim0 = Set.univ := by
    have he : cone (n := 0) Fin.elim0 = univ := by ext z; simp [cone]
    rw [he,image_univ,h.range_eq]
  have hh : ∀ᶠ x in residual Bits, ∀ n (a : Word n), x ∈ support (p '' cone a) →
      ∃ k, x ∈ support (p '' cone (append a k)) := by
    refine eventually_countable_forall.mpr fun n => eventually_countable_forall.mpr fun a => ?_
    simpa only [← Set.image_iUnion, cone_union] using
      support_union (fun k => p '' cone (append a k))
  exact (hh.and (almost_support (p '' cone (n := 0) Fin.elim0))).mono
    fun x hx => ⟨hx.2 (by rw [hzero]; exact mem_univ _),hx.1⟩

/-- A measurable assignment of a supported prefix to each point of the domain. -/
structure Stage (n : ℕ) where
  w : domain p → Word n
  measurable : Measurable w
  active : ∀ y : domain p, y.val ∈ support (p '' cone (w y))

variable {p}

theorem extend (s : Stage p n) :
    ∃ t : Stage p (n+1), ∀ y i, t.w y i.castSucc = s.w y i := by
  let P (y : domain p) (k : ℕ) := y.val ∈ support (p '' cone (append (s.w y) k))
  have h (y : domain p) : ∃ k, P y k := y.property.2 _ _ (s.active y)
  let next (y : domain p) := Nat.find (h y)
  have hm : Measurable next := by
    refine measurable_find h fun k => ?_
    let Q (z : Word n × Bits) := z.2 ∈ support (p '' cone (append z.1 k))
    have mq : Measurable Q :=
      measurable_from_prod_countable_right fun a =>
        measurableSet_setOfPred.mp (closed_support (p '' cone (append a k))).measurableSet
    exact (mq.comp (s.measurable.prodMk measurable_subtypeVal)).setOf
  let f : Word n × ℕ → Word (n+1) := fun z => append z.1 z.2
  refine ⟨⟨fun y => append (s.w y) (next y),
    (measurable_of_countable f).comp (s.measurable.prodMk hm),
    fun y => Nat.find_spec (h y)⟩,?_⟩
  intro y i
  simp [append]

/-- Lift points of the domain measurably along a continuous map. -/
theorem section_of_continuous (hp : Continuous p) :
    ∃ f : domain p → Source, Measurable f ∧ ∀ y, p (f y) = y.val := by
  let start : Stage p 0 := ⟨fun _ => Fin.elim0,measurable_const,fun y => y.property.1⟩
  let seq : ∀ n, Stage p n := Nat.rec start fun _ s => (extend s).choose
  have inc (n) (y) (i : Fin n) : (seq (n+1)).w y i.castSucc = (seq n).w y i :=
    (extend (seq n)).choose_spec y i
  let f (y : domain p) (n : ℕ) := (seq (n+1)).w y (Fin.last n)
  have agree (y) : ∀ n (i : Fin n), f y i.val = (seq n).w y i := by
    intro n
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ n ih =>
      intro i
      cases i using Fin.lastCases with
      | last => rfl
      | cast i => rw [inc]; exact ih i
  refine ⟨f,Measurable.of_eval fun n => (seq (n+1)).measurable.eval,fun y => ?_⟩
  funext i
  let u : Set Bits := {v | v i = p (f y) i}
  have hu : IsClopen u := (isClopen_discrete ({p (f y) i} : Set Bool)).preimage
    (continuous_apply i)
  obtain ⟨v,⟨z,n,rfl⟩,hf,hv⟩ :=
    (PiNat.isTopologicalBasis_cylinders fun _ => ℕ).exists_subset_of_mem_open
      (show f y ∈ p ⁻¹' u from rfl) (hu.isOpen.preimage hp)
  have incl : p '' cone ((seq n).w y) ⊆ u := by
    rintro _ ⟨a,ha,rfl⟩
    apply hv
    intro j hj
    exact (ha ⟨j,hj⟩).trans (((agree y n ⟨j,hj⟩).symm).trans (hf j hj))
  have mem := supported_subset (Eventually.of_forall fun _ h => h)
    ((seq n).active y)
  exact (show y.val ∈ u from (closure_minimal incl hu.isClosed) mem).symm

end Generic

/-- If the image of a Borel map meets every E₀ class, we can measurably lift each input
in a residual subset of Cantor space up to E₀. -/
theorem generic_lift {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {g : X → Bits} (hg : Measurable g) (onto : ∀ y, ∃ x, Agree (g x) y) :
    ∃ R : Set Bits, R ∈ residual Bits ∧ ∃ f : R → X, Measurable f ∧
      ∀ y, Agree (g (f y)) y.val := by
  let _ := upgradeStandardBorel X
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable Bits
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable X
  let s : Set (Bits × X) := {z | Agree (g z.2) z.1}
  have hs : MeasurableSet s :=
    ((hg.comp measurable_snd).prodMk measurable_fst) agree_measurable
  have ne : s.Nonempty := by
    obtain ⟨x,hx⟩ := onto (fun _ => false)
    exact ⟨(_,x),hx⟩
  obtain ⟨Y, tY, hY, a, ha, ra⟩ :=
    analyticSet_iff_exists_polishSpace_range.mp hs.analyticSet
  have : Nonempty Y := by
    obtain ⟨z,hz⟩ := (show (range a).Nonempty by rw [ra]; exact ne)
    obtain ⟨y,_⟩ := hz
    exact ⟨y⟩
  obtain ⟨b,hb,sb⟩ := PolishSpace.exists_nat_nat_continuous_surjective Y
  let q := a ∘ b
  have hq : Continuous q := ha.comp hb
  have hqs : range q = s := (sb.range_comp a).trans ra
  let p : Generic.Source → Bits := fun z => (q z).1
  have surj : Function.Surjective p := by
    intro y
    obtain ⟨x,hx⟩ := onto y
    obtain ⟨z,hz⟩ := (show (y,x) ∈ range q by rw [hqs]; exact hx)
    exact ⟨z,congrArg Prod.fst hz⟩
  obtain ⟨f,hf,he⟩ := Generic.section_of_continuous (p := p) hq.fst
  refine ⟨_, Generic.domain_residual p surj,fun y => (q (f y)).2,hq.snd.measurable.comp hf,?_⟩
  intro y
  have mem : (q (f y)) ∈ s := by rw [← hqs]; exact Set.mem_range_self _
  exact (he y) ▸ (show Agree (g (q (f y)).2) (p (f y)) from mem)

end P0107
