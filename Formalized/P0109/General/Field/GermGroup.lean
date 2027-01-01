module

public import Formalized.P0109.General.Field.Boxes
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Formalized.P0109.General.Field.ImplicitFunction
import Formalized.Vendor.TauCeti.ModelTheory.OMinimal.Monotonicity
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.Order.Filter.Germ.Basic

/-!
# The group of germs of increasing functions at a point

Let `M` be an o-minimal structure and `j` a point of `M`. Consider the definable functions `φ` with
`φ t → j` and `j < φ t` for `t → j`, `j < t` (`IsIncGerm`). Such a function is strictly increasing
near `j` (`IsIncGerm.exists_strictMonoOn`), and it has an inverse near `j`
(`IsIncGerm.exists_inverse`). If we identify functions that agree for `t` close to `j`, then we get
a group with respect to the composition. The order `φ t ≤ ψ t` for `t` close to `j` is total, and it
is invariant under all translations (`exists_germGroup`).

In the file `OfNiceFamily` we apply this to the lines of a nice family: if `f` and `f'` are two
lines through the point `(i, j)`, then the germ of `f' ∘ f⁻¹` at `j` belongs to this group.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [Nonempty M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]
  [TopologicalSpace M] [OrderTopology M]

variable (L) in
/-- A definable function that maps points to the right of `j` and close to `j` to such points. -/
structure IsIncGerm (j : M) (φ : M → M) : Prop where
  definable : L.DefinableOver (univ : Set M) φ
  tendsto : Tendsto φ (𝓝[>] j) (𝓝[>] j)

namespace IsIncGerm

variable {j : M} {φ ψ ψ' : M → M}

omit [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M] [L.IsOrdered]
  [L.OrderedStructure M] [L.IsOMinimal M] [OrderTopology M] in
protected theorem id : IsIncGerm L j id := ⟨.id, tendsto_id⟩

omit [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M] [L.IsOrdered]
  [L.OrderedStructure M] [L.IsOMinimal M] [OrderTopology M] in
protected theorem comp (hφ : IsIncGerm L j φ) (hψ : IsIncGerm L j ψ) : IsIncGerm L j (φ ∘ ψ) :=
  ⟨hφ.definable.comp hψ.definable, hφ.tendsto.comp hψ.tendsto⟩

omit [NoMinOrder M] [Nonempty M] in
/-- The functions are strictly increasing on an interval to the right of `j`. -/
theorem exists_strictMonoOn (hφ : IsIncGerm L j φ) : ∃ e, j < e ∧ StrictMonoOn φ (Ioo j e) := by
  obtain ⟨F, hF⟩ := (DefinableOver.definable_oMinimalStructure (L := L)
    (P := fun x : Fin 2 → M => φ (x 0) < φ (x 1)) (.lt (hφ.definable.comp (.apply 0))
      (hφ.definable.comp (.apply 1)))).exists_finset_strictMonoOn_or_strictAntiOn_or_forall_eq
  -- an interval without exceptional points
  have h₁ : ((F : Set M) \ {j})ᶜ ∈ 𝓝 j :=
    ((F.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl
  obtain ⟨e, he, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (mem_nhdsWithin_of_mem_nhds h₁)
  -- the values tend to `j`, so the function cannot be decreasing or constant
  obtain ⟨t, htj, ht⟩ := ((hφ.tendsto.eventually self_mem_nhdsWithin).and
    (Ioo_mem_nhdsGT he)).exists
  obtain ⟨s, hst, hs⟩ := ((hφ.tendsto.eventually (Ioo_mem_nhdsGT htj)).and
    (Ioo_mem_nhdsGT ht.1)).exists
  have hs' : s ∈ Ioo j e := ⟨hs.1, hs.2.trans ht.2⟩
  refine ⟨e, he, (hF (Ioo j e) ordConnected_Ioo (disjoint_left.2 fun x hx hxF =>
    hsub hx ⟨hxF, hx.1.ne'⟩)).resolve_right ?_⟩
  rintro (h | ⟨c, h⟩)
  · exact (h hs' ht hs.2).not_gt hst.2
  · exact hst.2.ne ((h s hs').trans (h t ht).symm)

omit [NoMinOrder M] in
/-- The functions have an inverse near `j`. -/
theorem exists_inverse (hφ : IsIncGerm L j φ) :
    ∃ ψ, IsIncGerm L j ψ ∧ (∀ᶠ t in 𝓝[>] j, φ (ψ t) = t) ∧ ∀ᶠ t in 𝓝[>] j, ψ (φ t) = t := by
  obtain ⟨e, he, hmono⟩ := hφ.exists_strictMonoOn
  have hdef : L.DefinableOver (univ : Set M) fun z : M × M => z.2 ∈ Ioo j e ∧ φ z.2 = z.1 :=
    .and (.and (.lt (.const_sort j) .snd) (.lt .snd (.const_sort e)))
      (.eq (hφ.definable.comp .snd) .fst)
  obtain ⟨ψ, hψ, hψu⟩ := exists_definableOver_of_unique (P := fun y x => x ∈ Ioo j e ∧ φ x = y) hdef
  have hψφ : ∀ x ∈ Ioo j e, ψ (φ x) = x := fun x hx =>
    hψu _ x ⟨hx, rfl⟩ fun x' hx' => hmono.injOn hx'.1 hx hx'.2
  -- the values of the function contain all points close to `j`
  have hex : ∀ᶠ y in 𝓝[>] j, ∃ x, x ∈ Ioo j e ∧ φ x = y := by
    refine (eventually_nhdsGT_or (DefinableOver.exists_elem
      (P := fun y x => x ∈ Ioo j e ∧ φ x = y) hdef) j).resolve_right fun h => ?_
    obtain ⟨t, ht, ht'⟩ := ((hφ.tendsto.eventually h).and (Ioo_mem_nhdsGT he)).exists
    exact ht ⟨t, ht', rfl⟩
  refine ⟨ψ, ⟨hψ, ?_⟩, ?_, mem_of_superset (Ioo_mem_nhdsGT he) hψφ⟩
  · refine (nhdsGT_basis j).tendsto_right_iff.2 fun e' he' => ?_
    obtain ⟨c, hc, hc'⟩ := exists_between (lt_min he he')
    have hc₁ : c ∈ Ioo j e := ⟨hc, hc'.trans_le (min_le_left _ _)⟩
    obtain ⟨t, htj, ht⟩ := ((hφ.tendsto.eventually self_mem_nhdsWithin).and
      (Ioo_mem_nhdsGT hc)).exists
    have hjc : j < φ c := lt_trans htj (hmono ⟨ht.1, ht.2.trans hc₁.2⟩ hc₁ ht.2)
    filter_upwards [hex, Ioo_mem_nhdsGT hjc] with y hy hyc
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hψφ x hx]
    exact ⟨hx.1, ((hmono.lt_iff_lt hx hc₁).1 hyc.2).trans (hc'.trans_le (min_le_right _ _))⟩
  · filter_upwards [hex] with y hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hψφ x hx]

omit [NoMinOrder M] [Nonempty M] in
/-- The composition with a fixed function on the left respects the order of the germs. -/
theorem eventually_comp_le (hφ : IsIncGerm L j φ) (hψ : IsIncGerm L j ψ) (hψ' : IsIncGerm L j ψ')
    (h : ∀ᶠ t in 𝓝[>] j, ψ t ≤ ψ' t) : ∀ᶠ t in 𝓝[>] j, φ (ψ t) ≤ φ (ψ' t) := by
  obtain ⟨e, he, hmono⟩ := hφ.exists_strictMonoOn
  filter_upwards [h, hψ.tendsto.eventually (Ioo_mem_nhdsGT he),
    hψ'.tendsto.eventually (Ioo_mem_nhdsGT he)] with t h₁ h₂ h₃
  exact (hmono.le_iff_le h₂ h₃).2 h₁

end IsIncGerm

variable (L) in
omit [NoMinOrder M] in
/-- **The group of germs of increasing functions.** Here `g φ` is the germ of `φ`. -/
theorem exists_germGroup (j : M) :
    ∃ (Γ : Type w) (_ : Group Γ) (_ : LinearOrder Γ) (_ : MulLeftStrictMono Γ)
      (_ : MulRightStrictMono Γ) (g : (M → M) → Γ),
      (∀ φ ψ, IsIncGerm L j φ → IsIncGerm L j ψ →
        g (φ ∘ ψ) = g φ * g ψ ∧ (g φ ≤ g ψ ↔ ∀ᶠ t in 𝓝[>] j, φ t ≤ ψ t)) ∧
      ∀ γ, ∃ φ, IsIncGerm L j φ ∧ g φ = γ := by
  classical
  -- the monoid of the functions and the congruence relation "equal near `j`"
  let S : Submonoid (Function.End M) :=
    { carrier := {φ | IsIncGerm L j φ}
      one_mem' := .id
      mul_mem' := fun h h' => h.comp h' }
  let c : Con S :=
    { r := fun φ ψ => ∀ᶠ t in 𝓝[>] j, φ.1 t = ψ.1 t
      iseqv := ⟨fun _ => .of_forall fun _ => rfl, fun h => h.mono fun _ h => h.symm,
        fun h h' => by filter_upwards [h, h'] with t h₁ h₂ using h₁.trans h₂⟩
      mul' := fun {φ φ' ψ ψ'} h h' => by
        filter_upwards [h', ψ.2.tendsto.eventually h] with t h₁ h₂
        exact h₂.trans (congrArg φ'.1 h₁) }
  let group : Group c.Quotient := groupOfIsUnit fun γ => by
    induction γ using Con.induction_on with
    | H φ =>
      obtain ⟨ψ, hψ, h₁, h₂⟩ := φ.2.exists_inverse
      exact ⟨⟨(φ : c.Quotient), ((⟨ψ, hψ⟩ : S) : c.Quotient), (Con.eq c).2 h₁,
        (Con.eq c).2 h₂⟩, rfl⟩
  -- the order
  let f : c.Quotient → Germ (𝓝[>] j) M := fun γ =>
    Con.liftOn γ (fun φ => Germ.ofFun φ.1) fun φ ψ h => Germ.coe_eq.2 h
  have hf : Function.Injective f := fun γ δ => by
    induction γ, δ using Con.induction_on₂ with
    | H φ ψ => exact fun h => (Con.eq c).2 (Germ.coe_eq.1 h)
  let order : LinearOrder c.Quotient :=
    { PartialOrder.lift f hf with
      le_total := fun γ δ => by
        induction γ, δ using Con.induction_on₂ with
        | H φ ψ =>
          exact (eventually_le_or_lt φ.2.definable ψ.2.definable j).imp (fun h => Germ.coe_le.2 h)
            fun h => Germ.coe_le.2 (h.mono fun t ht => ht.le)
      toDecidableLE := Classical.decRel _ }
  have hle : ∀ φ ψ : S, (φ : c.Quotient) ≤ ψ ↔ ∀ᶠ t in 𝓝[>] j, φ.1 t ≤ ψ.1 t := fun φ ψ =>
    Germ.coe_le (f := φ.1) (g := ψ.1)
  have : MulLeftMono c.Quotient := ⟨fun γ δ δ' h => by
    induction γ using Con.induction_on with
    | H φ =>
      induction δ, δ' using Con.induction_on₂ with
      | H ψ ψ' => exact (hle (φ * ψ) (φ * ψ')).2 (φ.2.eventually_comp_le ψ.2 ψ'.2 ((hle _ _).1 h))⟩
  have : MulRightMono c.Quotient := ⟨fun γ δ δ' h => by
    induction γ using Con.induction_on with
    | H φ =>
      induction δ, δ' using Con.induction_on₂ with
      | H ψ ψ' => exact (hle (ψ * φ) (ψ' * φ)).2 (φ.2.tendsto.eventually ((hle _ _).1 h))⟩
  -- the germ of a function
  let g : (M → M) → c.Quotient := fun φ => if h : IsIncGerm L j φ then ((⟨φ, h⟩ : S) : c.Quotient)
    else 1
  have hg : ∀ φ (h : IsIncGerm L j φ), g φ = ((⟨φ, h⟩ : S) : c.Quotient) := fun φ h =>
    dite_eq_left h
  refine ⟨c.Quotient, group, order, inferInstance, inferInstance, g, fun φ ψ hφ hψ => ⟨?_, ?_⟩,
    fun γ => ?_⟩
  · rw [hg _ (hφ.comp hψ), hg φ hφ, hg ψ hψ]
    rfl
  · rw [hg φ hφ, hg ψ hψ, hle]
  · induction γ using Con.induction_on with
    | H φ => exact ⟨φ.1, φ.2, hg φ.1 φ.2⟩

end P0109.General
