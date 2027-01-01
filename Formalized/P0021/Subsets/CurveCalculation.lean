module

public import Formalized.P0021.Subsets.Configurations
import Formalized.Common.Trichotomy.ExcellentRelations

/-!
# Calculations with curves are algebraic in the strongly minimal structure

Let `(p, q)` be a generic point, and let `(t₂, t₂')` and `(t₄, t₄')` be parameters of curves that
contain `(p, q)`. Let `J` be a relation between `x`, `y`, `m` that is definable in `M` over a finite
set `A` and such that each of `y` and `m` is algebraic over the other one, `x` and `A`. Suppose that
infinitely near to `(p, q)` there are points `(x, y)` and `(x, m)` on curves through `(p, q)` with
parameters infinitely near to `(t₂, t₂')` and `(t₄, t₄')`, such that `x`, `y` and `m` satisfy the
relation `J`. If this situation is given by incidences of generic points and curves, then `t₄` is
algebraic in `M` over `A` and `t₂` (`P0021.BigPair.mem_acl_of_calculation`).

For the proof the situation is moved near `p`, `q`, `t₂`, `t₄` over all small fields
(`P0021.BigPair.exists_configuration`), so that the counting lemma can be applied to the set of all
triples of an element `x` and the first entries of two parameters
(`Trichotomy.ExcellentFamily.calculation`).
-/

@[expose] public section

open Set Cardinal FirstOrder FirstOrder.Language FieldClosure TauCeti Trichotomy
open ClosureOperator (mem_closure_trans)

universe u u' v' w'

namespace P0021

namespace BigPair

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K] {κ : Cardinal.{u}}
  {L' : Language.{u', v'}} {M : Type u} [L'.Structure M] {n : ℕ} {BP : BigPair K κ L' M n}
  {F : ExcellentFamily L' M}

/-- **Calculations with curves.** The elements `x`, `y`, `m`, the parameters `(s₂, s₂')` and
`(s₄, s₄')` and the auxiliary elements `g i` are infinitely near to `p`, `q`, `q`, `(t₂, t₂')`,
`(t₄, t₄')` and `ρ i`. Both parameters belong to curves that contain `(p, q)`, the point `(x, y)`
lies on the first curve, and `(x, m)` on the second one. Suppose that `(x', y', m')` belongs to the
relation `J` whenever `x'`, `y'`, `m'` have together with certain other elements the same generic
incidences and at least the same ranks. If `t₂` is not algebraic over `A` and `(x, s₂)` has rank two
over the coordinates of the elements of `A`, then `t₄` is algebraic over `A` and `t₂`. -/
theorem mem_acl_of_calculation {A : Set M} (hA : A.Finite) {p q : M} (hp : p ∈ A) (hq : q ∈ A)
    {J : Set (M × (M × M))} (hJ : L'.IsDefinableSetOver A J)
    (hJ' : ∀ x y m, (x, (y, m)) ∈ J →
      m ∈ L'.acl M (A ∪ {x, y}) ∧ y ∈ L'.acl M (A ∪ {x, m})) {t₂ t₂' t₄ t₄' : M}
    (h₂ : BP.Gen F ![p, q, t₂, t₂']) (h₄ : BP.Gen F ![p, q, t₄, t₄']) {E' : Subfield K}
    (hE : fclSubfield K (BP.E ∪ BP.crds A) ≤ E') (ht₂ : t₂ ∈ BP.pts E') (ht₂' : t₂' ∈ BP.pts E')
    (ht₄ : t₄ ∈ BP.pts E') (ht₄' : t₄' ∈ BP.pts E') {β : Type} [Finite β] {ρ g : β → M}
    (hρ : ∀ i, ρ i ∈ A ∪ {t₂, t₂', t₄, t₄'}) (hρ₁ : ∀ i, 1 ≤ (fcl K).rk BP.E (BP.crds {ρ i}))
    (hg : ∀ i, BP.NearM E' (g i) (ρ i)) {x y m s₂ s₂' s₄ s₄' : M} (hx : BP.NearM E' x p)
    (hy : BP.NearM E' y q) (hm : BP.NearM E' m q) (hs₂ : BP.NearM E' s₂ t₂)
    (hs₂' : BP.NearM E' s₂' t₂') (hs₄ : BP.NearM E' s₄ t₄) (hs₄' : BP.NearM E' s₄' t₄')
    (h₁ : ((x, y), (s₂, s₂')) ∈ F.I) (h₁' : ((p, q), (s₂, s₂')) ∈ F.I)
    (h₃ : ((x, m), (s₄, s₄')) ∈ F.I) (h₃' : ((p, q), (s₄, s₄')) ∈ F.I)
    (hrk : 2 ≤ (fcl K).rk (fclSubfield K (BP.E ∪ BP.crds A)) (BP.crds {x, s₂}))
    (htA : t₂ ∉ L'.acl M A)
    (hJg : ∀ (E'' : Subfield K) (τ : Fin 9 → M) (g' : β → M), IsAlgClosed E'' → BP.E ≤ E'' →
      A ⊆ BP.pts E'' → (∀ i, g i ∈ BP.pts (fclSubfield K (BP.E ∪ BP.crds A)) → g' i = g i) →
      τ 7 = p → τ 8 = q →
      (∀ i₁ i₂ i₃ i₄ : Fin 9 ⊕ β,
        BP.Gen F ![Sum.elim ![p, q, q, t₂, t₂', t₄, t₄', p, q] ρ i₁,
          Sum.elim ![p, q, q, t₂, t₂', t₄, t₄', p, q] ρ i₂,
          Sum.elim ![p, q, q, t₂, t₂', t₄, t₄', p, q] ρ i₃,
          Sum.elim ![p, q, q, t₂, t₂', t₄, t₄', p, q] ρ i₄] →
        ((Sum.elim ![x, y, m, s₂, s₂', s₄, s₄', p, q] g i₁,
          Sum.elim ![x, y, m, s₂, s₂', s₄, s₄', p, q] g i₂),
          (Sum.elim ![x, y, m, s₂, s₂', s₄, s₄', p, q] g i₃,
            Sum.elim ![x, y, m, s₂, s₂', s₄, s₄', p, q] g i₄)) ∈ F.I →
        ((Sum.elim τ g' i₁, Sum.elim τ g' i₂), (Sum.elim τ g' i₃, Sum.elim τ g' i₄)) ∈ F.I) →
      (∀ i₁ i₂ : Fin 9 ⊕ β, (fcl K).rk (fclSubfield K (BP.E ∪ BP.crds A))
          (BP.crds {Sum.elim ![x, y, m, s₂, s₂', s₄, s₄', p, q] g i₁,
            Sum.elim ![x, y, m, s₂, s₂', s₄, s₄', p, q] g i₂}) ≤
        (fcl K).rk E'' (BP.crds {Sum.elim τ g' i₁, Sum.elim τ g' i₂})) →
      (τ 0, (τ 1, τ 2)) ∈ J) :
    t₄ ∈ L'.acl M (insert t₂ A) := by
  have hM := BP.sm
  have hK := isPregeometry_fcl K
  have hκ := BP.aleph0_lt
  set E₀ : Subfield K := fclSubfield K (BP.E ∪ BP.crds A) with hE₀def
  have h₀ : BP.E ≤ E₀ := subset_union_left.trans ((fcl K).le_closure _)
  have hAE₀ : A ⊆ BP.pts E₀ :=
    crds_subset_iff.1 (Subset.trans subset_union_right ((fcl K).le_closure (BP.E ∪ BP.crds A)))
  set ρ₁ : Fin 9 ⊕ β → M := Sum.elim ![p, q, q, t₂, t₂', t₄, t₄', p, q] ρ with hρ₁def
  set g₁ : Fin 9 ⊕ β → M := Sum.elim ![x, y, m, s₂, s₂', s₄, s₄', p, q] g with hg₁def
  have hpE' : p ∈ BP.pts E' := fun l => hE (hAE₀ hp l)
  have hqE' : q ∈ BP.pts E' := fun l => hE (hAE₀ hq l)
  -- all members of the family `ρ₁` belong to every field that contains `A`, `t₂` and `t₄`
  have hρE {D : Subfield K} (hAD : A ⊆ BP.pts D) (h : t₂ ∈ BP.pts D) (h' : t₂' ∈ BP.pts D)
      (h'' : t₄ ∈ BP.pts D) (h''' : t₄' ∈ BP.pts D) (i) : ρ₁ i ∈ BP.pts D := by
    rcases i with i | i
    · fin_cases i
      exacts [hAD hp, hAD hq, hAD hq, h, h', h'', h''', hAD hp, hAD hq]
    · rcases hρ i with h₅ | h₅ | h₅ | h₅ | h₅
      · exact hAD h₅
      all_goals
        change ρ i ∈ _
        rwa [h₅]
  have hrkp := h₂.one_le_rk 0
  have hrkq := h₂.one_le_rk 1
  have hrk₁ (i) : 1 ≤ (fcl K).rk BP.E (BP.crds {ρ₁ i}) := by
    rcases i with i | i
    · fin_cases i
      exacts [hrkp, hrkq, hrkq, h₂.one_le_rk 2, h₂.one_le_rk 3, h₄.one_le_rk 2, h₄.one_le_rk 3,
        hrkp, hrkq]
    · exact hρ₁ i
  have hg₁ (i) : BP.NearM E' (g₁ i) (ρ₁ i) := by
    rcases i with i | i
    · fin_cases i
      exacts [hx, hy, hm, hs₂, hs₂', hs₄, hs₄', NearM.refl _, NearM.refl _]
    · exact hg i
  -- the elements `t₂` and `t₄` are independent of `p`
  have hpt {t t' : M} (h : BP.Gen F ![p, q, t, t']) :
      BP.dim * 2 ≤ (fcl K).rk BP.E (BP.crds {p, t}) := by
    have h₅ := h.rk_ne 3
    have h₆ : (range fun j : {j : Fin 4 // j ≠ 3} => (![p, q, t, t'] : Fin 4 → M) j) ⊆
        {p, t} ∪ {q} := by
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      fin_cases j
      exacts [by simp, by simp, by simp, absurd rfl hj]
    have h₇ := h₅.trans (hK.rk_mono (T := BP.crds ({p, t} ∪ {q})) (finite_crds (toFinite _))
      ((crds_mono h₆).trans (subset_union_right.trans ((fcl K).le_closure _))))
    rw [crds_union, hK.rk_union (finite_crds (toFinite _)) (finite_crds (toFinite _))] at h₇
    have h₈ : (fcl K).rk (BP.E ∪ BP.crds {p, t}) (BP.crds {q}) ≤ 1 := by
      refine (hK.rk_anti (finite_crds (toFinite _)) (subset_union_left.trans
        ((fcl K).le_closure _))).trans ((rk_crds_le_ncard le_rfl (toFinite _)).trans ?_)
      rw [dim_eq_one, ncard_singleton]
    rw [dim_eq_one]
    omega
  have hAκ : #A < κ := hA.mk_lt_aleph0.trans hκ
  refine mem_acl_of_count F hAκ hp (X := F.calculation (p, q) J)
    (ExcellentFamily.isDefinableSetOver_calculation hM hp hq hJ)
    (fun y₀ y₁ y₂ => ExcellentFamily.mem_acl_of_mem_calculation hp hq hJ') ?_ (hpt h₂) (hpt h₄) htA
  intro E'' hE'' hE''κ hac hA'' ht₂E ht₄E
  have hE₁ : E₀ ≤ E'' := by
    change fcl K (BP.E ∪ BP.crds A) ⊆ E''
    rw [← fcl_eq_self E'']
    exact (fcl K).monotone (union_subset hE'' (crds_subset_iff.2 hA''))
  have hsnd {t t' : M} (h : ((p, q), (t, t')) ∈ F.I) (ht : t ∈ BP.pts E'') : t' ∈ BP.pts E'' := by
    refine mem_pts_of_mem_acl hE'' (A := {p, q, t}) ?_ (F.snd_mem_acl h)
    rintro z (rfl | rfl | rfl)
    exacts [hA'' hp, hA'' hq, ht]
  obtain ⟨g', hg', hc, hinc, hr⟩ := exists_configuration (F := F) (ρ := ρ₁) (g := g₁) h₀ hE hE₁
    hE''κ (hρE (fun a ha l => hE (hAE₀ ha l)) ht₂ ht₂' ht₄ ht₄')
    (hρE hA'' ht₂E (hsnd h₂.1 ht₂E) ht₄E (hsnd h₄.1 ht₄E)) hrk₁ hg₁
  have hT (i₁ i₂ i₃ i₄ : Fin 9 ⊕ β) (h : BP.Gen F ![ρ₁ i₁, ρ₁ i₂, ρ₁ i₃, ρ₁ i₄])
      (h' : ((g₁ i₁, g₁ i₂), (g₁ i₃, g₁ i₄)) ∈ F.I) :
      ((g' i₁, g' i₂), (g' i₃, g' i₄)) ∈ F.I := by
    refine hinc ![i₁, i₂, i₃, i₄] ?_ h'
    have h₅ : ρ₁ ∘ ![i₁, i₂, i₃, i₄] = ![ρ₁ i₁, ρ₁ i₂, ρ₁ i₃, ρ₁ i₄] := by
      funext j
      fin_cases j <;> rfl
    rwa [h₅]
  have hp' : g' (.inl 7) = p := hc (.inl 7) (hAE₀ hp)
  have hq' : g' (.inl 8) = q := hc (.inl 8) (hAE₀ hq)
  have hg'' : Sum.elim (g' ∘ .inl) (g' ∘ .inr) = g' := Sum.elim_comp_inl_inr g'
  have hrk' : 2 ≤ (fcl K).rk E'' (BP.crds {g' (.inl 0), g' (.inl 3)}) :=
    hrk.trans (hr (.inl 0) (.inl 3))
  -- only finitely many curves contain `(p, q)` and a point with the first coordinate `g' (inl 0)`
  have hfin (y') : {r | ((p, q), r) ∈ F.I ∧ ((g' (.inl 0), y'), r) ∈ F.I}.Finite := by
    by_contra hinf
    have h₅ := F.subset_acl_of_infinite hM hinf
    have h₆ : g' (.inl 0) ∈ BP.pts E'' := by
      refine mem_pts_of_mem_acl hE'' (A := {p, q}) ?_ (h₅ (.inl rfl))
      rintro z (rfl | rfl)
      exacts [hA'' hp, hA'' hq]
    have h₇ : (fcl K).rk E'' (BP.crds {g' (.inl 0), g' (.inl 3)}) ≤ 1 := by
      refine (hK.rk_mono (T := BP.crds {g' (.inl 3)}) (finite_crds (toFinite _)) ?_).trans
        ((rk_crds_le_ncard hE'' (toFinite _)).trans ?_)
      · rw [crds_insert, ← crds_singleton]
        refine union_subset (Subset.trans (crds_subset_iff.2 (singleton_subset_iff.2 h₆))
          (subset_union_left.trans ((fcl K).le_closure _)))
          (subset_union_right.trans ((fcl K).le_closure _))
      · rw [dim_eq_one, ncard_singleton]
    omega
  have hI₁ := hT (.inl 7) (.inl 8) (.inl 3) (.inl 4) h₂ h₁'
  have hI₂ := hT (.inl 7) (.inl 8) (.inl 5) (.inl 6) h₄ h₃'
  rw [hp', hq'] at hI₁ hI₂
  refine ⟨g' (.inl 0), g' (.inl 3), g' (.inl 5), ⟨g' (.inl 4), g' (.inl 6), g' (.inl 1),
    g' (.inl 2), hI₁, hI₂, hT (.inl 0) (.inl 1) (.inl 3) (.inl 4) h₂ h₁,
    hT (.inl 0) (.inl 2) (.inl 5) (.inl 6) h₄ h₃, ?_, hfin _, hfin _⟩, hg' (.inl 0),
    hg' (.inl 3), hg' (.inl 5), ?_⟩
  · refine hJg E'' (g' ∘ .inl) (g' ∘ .inr) hac hE'' hA'' (fun i => hc (.inr i)) hp' hq' ?_ ?_
    · rw [hg'']
      exact hT
    · rw [hg'']
      exact hr
  · rw [dim_eq_one, one_mul]
    exact hrk'

end BigPair

end P0021
