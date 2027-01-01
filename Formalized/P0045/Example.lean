module

public import Formalized.Common.Forking
public import Formalized.P0045.Theory

/-!
# P0045: removing a point, and descending sequences of heights

Two steps in the construction of the counterexample.

* `P0045.exists_elementarySubstructure_ne`: if a point `z` is removed from a generic coloured
  ultrametric space `N`, then the rest is an elementary substructure of `N`. This follows from the
  Tarski–Vaught test, because every formula that `z` satisfies is also satisfied by a twin of `z`
  over the parameters. For later use, `N` is an elementary substructure of a structure `U`.
* `P0045.IsDescending.sameTypeOver`: let `a₀ > a₁ > …` be heights above all heights of a set `M`
  such that no ball of height `aᵢ` around a point of `M` is red. If `M` contains the separating
  height of any two of its points, then the type of this sequence over `M` is determined. The Morley
  sequences of the two types in the counterexample are of this form.
-/

@[expose] public section

namespace P0045

open FirstOrder Language Structure Space

/-- **Removing a point.** Let `N` be an elementary substructure of `U` that is a generic coloured
ultrametric space, and let `z` be a point of `N`. Then the elements of `N` that are different from
`z` form an elementary substructure of `U`. -/
theorem exists_elementarySubstructure_ne {U : Type*} [lang.Structure U]
    (N : lang.ElementarySubstructure U) (hN : (ofStructure N).IsSpace)
    (hN' : (ofStructure N).IsGeneric) {z : N} (hz : ¬ (ofStructure N).le z z) :
    ∃ M : lang.ElementarySubstructure U, (M : Set U) = {x | x ∈ N ∧ x ≠ z} := by
  classical
  refine ⟨Substructure.toElementarySubstructure ⟨{x | x ∈ N ∧ x ≠ z}, fun f => nomatch f⟩ ?_, rfl⟩
  intro n φ x a ha
  -- the tuple `x`, considered in `N`
  let x' : Fin n → N := fun i => ⟨x i, (x i).2.1⟩
  have hsnoc : ∀ b : N, (Fin.snoc ((↑) ∘ x) (b : U) : Fin (n + 1) → U) =
      N.subtype ∘ (Fin.snoc x' b : Fin (n + 1) → N) := fun b => by
    rw [Fin.comp_snoc]
    rfl
  have key : ∀ b : N, φ.Realize default (Fin.snoc ((↑) ∘ x) (b : U) : Fin (n + 1) → U) ↔
      φ.Realize default (Fin.snoc x' b : Fin (n + 1) → N) := fun b => by
    rw [hsnoc, ← N.subtype.map_boundedFormula φ default, Unique.eq_default (N.subtype ∘ default)]
  -- some element `b` of `N` satisfies the formula
  obtain ⟨b, hb⟩ : ∃ b : N, φ.Realize default (Fin.snoc x' b : Fin (n + 1) → N) := by
    rw [← BoundedFormula.realize_ex, ← N.subtype.map_boundedFormula φ.ex default,
      Unique.eq_default (N.subtype ∘ default), BoundedFormula.realize_ex]
    exact ⟨a, ha⟩
  by_cases hbz : b = z
  · -- a twin of `z` satisfies it, too
    obtain ⟨t₀, ht₀, -⟩ := hN'.exists_height_above ∅
    obtain ⟨v, hvz, -, -, G, hG, hc, hzv, hx⟩ := hN.exists_twin hN' hz (Finset.univ.image x')
      (by
        intro h
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
        exact (x i).2.2 (congrArg Subtype.val hi)) ht₀
    refine ⟨⟨v, v.2, fun h => hvz (Subtype.ext h)⟩, (key v).2 ?_⟩
    refine (hG.realize_boundedFormula_iff hN hN' hN hN' φ hc default default _ _
      (fun i => i.elim) (Fin.lastCases ?_ fun i => ?_)).1 (hbz ▸ hb)
    · simpa using hzv
    · simpa using hx (x' i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · exact ⟨⟨b, b.2, fun h => hbz (Subtype.ext h)⟩, (key b).2 hb⟩

/-- The order of the heights in a substructure is the restriction of the order. -/
theorem le_coe_iff {U : Type*} [lang.Structure U] (M : lang.ElementarySubstructure U) (s t : M) :
    (ofStructure M).le s t ↔ (ofStructure U).le s t :=
  relMap_le (X := U) (Subtype.val ∘ ![s, t])

/-- Let `M` be an elementary substructure of `U` that is a coloured ultrametric space. Every finite
subset of `M` is contained in a finite subset of `M` that is closed in `U`. -/
theorem exists_closed_subset {U : Type} [lang.Structure U] [Nonempty U]
    (M : lang.ElementarySubstructure U) (hM : (ofStructure M).IsSpace) (F : Finset U)
    (hF : (F : Set U) ⊆ M) :
    ∃ V : Finset U, F ⊆ V ∧ (V : Set U) ⊆ M ∧ (ofStructure U).Closed V := by
  classical
  obtain ⟨V, hFV, hV, -, -⟩ :=
    hM.exists_closed (Finset.univ.image fun x : F => (⟨x, hF x.2⟩ : M))
  refine ⟨V.image fun x : M => (x : U), fun x hx => ?_, fun x hx => ?_, fun u hu v hv => ?_⟩
  · exact Finset.mem_image.2 ⟨⟨x, hF hx⟩, hFV (Finset.mem_image.2 ⟨⟨x, hx⟩, by simp, rfl⟩), rfl⟩
  · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact y.2
  · obtain ⟨u, hu₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
    obtain ⟨v, hv₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    intro hu' hv' huv
    obtain ⟨d, hd, hs⟩ := hV u hu₁ v hv₁ (fun h => hu' ((le_coe_iff M u u).1 h))
      (fun h => hv' ((le_coe_iff M v v).1 h)) fun h => huv (congrArg _ h)
    exact ⟨d, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hd), (isSep_coe_iff M d u v).2 hs⟩

/-- The sequence `a₀ > a₁ > …` is a descending sequence of heights above all heights of `M`, and no
ball of height `aᵢ` around a point of `M` is red. The sequence is written as a sequence of tuples of
length one, because it will be a Morley sequence of a type in one variable. -/
structure IsDescending {U : Type*} (A : Space U) (M : Set U) (a : ℕ → Fin 1 → U) : Prop where
  height : ∀ i, A.le (a i 0) (a i 0)
  above : ∀ i, ∀ x ∈ M, A.le x x → ¬ A.le (a i 0) x
  desc : ∀ i, ∀ j < i, ¬ A.le (a j 0) (a i 0)
  not_R : ∀ i, ∀ x ∈ M, ¬ A.R x (a i 0)

/-- Any two sequences as in `P0045.IsDescending` have the same type over `M`, if every finite subset
of `M` is contained in a finite closed subset of `M`. -/
theorem IsDescending.sameTypeOver {U : Type*} [lang.Structure U] (hU : (ofStructure U).IsSpace)
    (hU' : (ofStructure U).IsGeneric) {M : Set U}
    (hM : ∀ F : Finset U, (F : Set U) ⊆ M →
      ∃ V : Finset U, F ⊆ V ∧ (V : Set U) ⊆ M ∧ (ofStructure U).Closed V)
    {a b : ℕ → Fin 1 → U} (ha : IsDescending (ofStructure U) M a)
    (hb : IsDescending (ofStructure U) M b) :
    lang.SameTypeOver M (Function.uncurry a) (Function.uncurry b) := by
  classical
  set A := ofStructure U with hA
  -- a partial isomorphism that is the identity on `V` and maps `a i` to `b i` for `i < n`
  have key : ∀ V : Finset U, (V : Set U) ⊆ M → A.Closed V → ∀ n : ℕ, ∃ G, PIso A A G ∧
      Coloured A A G ∧ (∀ v ∈ V, (v, v) ∈ G) ∧ (∀ i < n, (a i 0, b i 0) ∈ G) ∧
      ∀ p ∈ G, (p.1 ∈ V ∧ p.1 = p.2) ∨ ∃ i < n, p = (a i 0, b i 0) := by
    intro V hVM hV n
    induction n with
    | zero =>
      refine ⟨diag (V : Set U), PIso.diag V.finite_toSet hV, Coloured.diag _,
        fun v hv => mem_diag hv, by simp, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      exact .inl ⟨hv, rfl⟩
    | succ n ih =>
      obtain ⟨G, hG, hc, hGV, hGa, hGm⟩ := ih
      refine ⟨insert (a n 0, b n 0) G,
        hG.insert_height hU hU (ha.height n) (hb.height n) fun p hp hp' => ?_,
        hc.insert hU hU (fun q hq => ?_) fun q hq => ?_,
        fun v hv => Set.mem_insert_of_mem _ (hGV v hv), fun i hi => ?_, ?_⟩
      · rcases hGm p hp with ⟨hpV, hpp⟩ | ⟨i, hi, rfl⟩
        · rw [← hpp]
          have h₁ := ha.above n _ (hVM hpV) hp'
          have h₂ := hb.above n _ (hVM hpV) hp'
          exact ⟨iff_of_true ((hU.total (ha.height n) hp').resolve_left h₁)
            ((hU.total (hb.height n) hp').resolve_left h₂), iff_of_false h₁ h₂⟩
        · have h₁ := ha.desc n i hi
          have h₂ := hb.desc n i hi
          exact ⟨iff_of_false h₁ h₂,
            iff_of_true ((hU.total (ha.height n) (ha.height i)).resolve_right h₁)
              ((hU.total (hb.height n) (hb.height i)).resolve_right h₂)⟩
      · exact iff_of_false (fun h => hU.R_point h (ha.height n)) fun h =>
          hU.R_point h (hb.height n)
      · rcases hGm q hq with ⟨hqV, hqq⟩ | ⟨i, hi, rfl⟩
        · rw [← hqq]
          exact iff_of_false (ha.not_R n _ (hVM hqV)) (hb.not_R n _ (hVM hqV))
        · exact iff_of_false (fun h => hU.R_point h (ha.height i)) fun h =>
            hU.R_point h (hb.height i)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact Set.mem_insert_of_mem _ (hGa i hi)
        · exact Set.mem_insert _ _
      · rintro p (rfl | hp)
        · exact .inr ⟨n, n.lt_succ_self, rfl⟩
        · exact (hGm p hp).imp_right fun ⟨i, hi, h⟩ => ⟨i, hi.trans n.lt_succ_self, h⟩
  refine sameType_of_pIso hU hU' hU hU' fun s => ?_
  -- the elements of `M` and the numbers that occur in the finite set `s` of indices
  obtain ⟨V, hFV, hVM, hV⟩ := hM (s.toRight.image fun x : M => (x : U)) (by
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact y.2)
  obtain ⟨G, hG, hc, hGV, hGa, -⟩ := key V hVM hV ((s.toLeft.image Prod.fst).sup id + 1)
  refine ⟨G, hG, hc, ?_⟩
  rintro (⟨i, k⟩ | x) hs
  · rw [Subsingleton.elim k 0]
    refine hGa i (Nat.lt_succ_iff.2 (Finset.le_sup (f := id) ?_))
    exact Finset.mem_image.2 ⟨(i, k), Finset.mem_toLeft.2 hs, rfl⟩
  · exact hGV _ (hFV (Finset.mem_image_of_mem _ (Finset.mem_toRight.2 hs)))

end P0045
