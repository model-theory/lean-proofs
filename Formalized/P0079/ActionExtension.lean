module

public import Formalized.P0079.Action
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# P0079: every space embeds into a space that satisfies the schemes (D) and (O)

Let `F` be a vector space over the field with two elements with an alternating form, which may be
degenerate, and an action of a group `G` by isometries. The main result
`FormAction.exists_extension` embeds `F` into an infinite nondegenerate space that satisfies the
schemes (D) and (O) of `Formalized.P0079.Action`. The extension is written down in one step, without
chains of extensions.

* `FormAction.hyp`: the hyperbolic extension `V × V*` of a space `V`, where `V*` is the full dual
  space. It satisfies the scheme (D), whatever the space `V` is (`FormAction.schemeD_hyp`).
* `FormAction.directSum`: the orthogonal direct sum of a family of spaces. It satisfies (D) if all
  the summands do (`FormAction.schemeD_directSum`). It satisfies (O) if every pattern that is
  realized somewhere is realized in infinitely many summands (`FormAction.schemeO_directSum`),
  because a finite set of vectors meets only finitely many summands. So the direct sum of the
  hyperbolic extensions of countably many copies of a realization of each realizable pattern
  satisfies (D) and (O).
* The extension of `F` is the orthogonal sum (`FormAction.prod`) of the hyperbolic extension of `F`
  and of this space.

Two properties of this extension are used in the proof that the theory with the axioms (D) and (O)
is not supersimple if `G` has the group of integers as a quotient: the space `V` is a direct summand
of the extension as a module over the group algebra, and every automorphism of `F` extends to an
embedding of the extension into itself.
-/

@[expose] public noncomputable section

open MonoidAlgebra Module

namespace P0079

namespace FormAction

variable {G : Type} [Group G]

private theorem eq_one_of_ne_zero {c : k} (hc : c ≠ 0) : c = 1 := by
  revert c
  decide

/-! ### The hyperbolic extension -/

section Hyperbolic

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- The hyperbolic extension `V × V*` of a space `V`, where `V*` is the full dual space of `V`. Its
form is `B (v, f) (v', f') = B v v' + f' v + f v'`, and the group acts by
`g (v, f) = (g v, f ∘ g⁻¹)`. -/
def hyp (F : FormAction G V) : FormAction G (V × Dual k V) where
  B := LinearMap.mk₂ k (fun x y => F.B x.1 y.1 + y.2 x.1 + x.2 y.1)
    (fun x x' y => by simp; abel) (fun c x y => by simp [mul_add])
    (fun x y y' => by simp; abel) (fun c x y => by simp [mul_add])
  ρ := F.ρ.prod F.ρ.dual
  alt x := by simp [F.alt, CharTwo.add_self_eq_zero]
  isometry g x y := by
    simp [F.isometry, Representation.prod, Representation.dual_apply, Module.Dual.transpose_apply]

/-- The form of the hyperbolic extension. -/
theorem hyp_B (F : FormAction G V) (x y : V × Dual k V) :
    F.hyp.B x y = F.B x.1 y.1 + y.2 x.1 + x.2 y.1 := rfl

/-- The action of the group on the hyperbolic extension. -/
theorem hyp_ρ (F : FormAction G V) (g : G) (x : V × Dual k V) :
    F.hyp.ρ g x = (F.ρ g x.1, x.2 ∘ₗ F.ρ g⁻¹) := rfl

/-- A space is embedded into its hyperbolic extension by `v ↦ (v, 0)`. -/
theorem isEmbedding_hyp (F : FormAction G V) :
    IsEmbedding F F.hyp (LinearMap.inl k V (Dual k V)) where
  injective := LinearMap.inl_injective
  map_form v w := by simp [hyp_B]
  map_ρ g v := by simp [hyp_ρ]

/-- An automorphism `α` of a space extends to the hyperbolic extension. -/
theorem isEmbedding_hyp_map (F : FormAction G V) (α : V ≃ₗ[k] V)
    (hα : ∀ v w, F.B (α v) (α w) = F.B v w) (hρ : ∀ g v, α (F.ρ g v) = F.ρ g (α v)) :
    IsEmbedding F.hyp F.hyp ((α.prodCongr α.symm.dualMap : _ ≃ₗ[k] _) : _ →ₗ[k] _) where
  injective := (α.prodCongr α.symm.dualMap).injective
  map_form x y := by simp [hyp_B, hα]
  map_ρ g x := by
    refine Prod.ext (hρ g x.1) (LinearMap.ext fun v => ?_)
    have h : α.symm (F.ρ g⁻¹ v) = F.ρ g⁻¹ (α.symm v) := by
      rw [LinearEquiv.symm_apply_eq, hρ, LinearEquiv.apply_symm_apply]
    exact (congrArg x.2 h).symm

private theorem hyp_op_fst (F : FormAction G V) (p : k[G]) (x : V × Dual k V) :
    (F.hyp.op p x).1 = F.op p x.1 :=
  map_op_of_comm (F := F.hyp) (H := F) (g := LinearMap.fst k V (Dual k V)) (fun _ _ => rfl) p x

/-- The operators of the hyperbolic extension: on the dual space the operator of `p` is the
transpose of the operator of `bar p`. -/
private theorem hyp_op (F : FormAction G V) (p : k[G]) (x : V × Dual k V) :
    F.hyp.op p x = (F.op p x.1, x.2 ∘ₗ F.op (bar p)) := by
  refine Prod.ext (F.hyp_op_fst p x) (LinearMap.ext fun w => ?_)
  have h : F.hyp.op (bar p) (w, 0) = (F.op (bar p) w, 0) :=
    (F.isEmbedding_hyp.apply_op (bar p) w).symm
  have h' := F.hyp.B_op_left p x (w, 0)
  rw [h, hyp_B, hyp_B, hyp_op_fst, B_op_left] at h'
  simpa using h'

private theorem hyp_form (F : FormAction G V) {κ : Type} [Fintype κ] (ℓ : κ → k[G])
    (x : κ → V × Dual k V) :
    F.hyp.form ℓ x = (F.form ℓ fun j => (x j).1, ∑ j, (x j).2 ∘ₗ F.op (bar (ℓ j))) := by
  simp only [form, hyp_op]
  exact Prod.ext Prod.fst_sum Prod.snd_sum

/-- The linear map from `V ^ κ` to `V ^ ι` with the matrix `A` over the group algebra. -/
private def mat (F : FormAction G V) {ι κ : Type} [Fintype κ] (A : ι → κ → k[G]) :
    (κ → V) →ₗ[k] (ι → V) :=
  LinearMap.pi fun i => ∑ j, F.op (A i j) ∘ₗ LinearMap.proj j

private theorem mat_apply (F : FormAction G V) {ι κ : Type} [Fintype κ] (A : ι → κ → k[G])
    (x : κ → V) (i : ι) : F.mat A x i = F.form (A i) x := by
  simp [mat, form]

private theorem mat_single (F : FormAction G V) {ι κ : Type} [Fintype κ] [DecidableEq κ]
    (A : ι → κ → k[G]) (j : κ) (v : V) : F.mat A (Pi.single j v) = fun i => F.op (A i j) v := by
  ext i
  rw [mat_apply, form, Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (by simp),
    Pi.single_eq_same]

private theorem sum_dual_single {ι : Type} [Fintype ι] [DecidableEq ι] (h : Dual k (ι → V))
    (x : ι → V) : ∑ i, h (Pi.single i (x i)) = h x := by
  rw [← map_sum, Finset.univ_sum_single]

/-- The hyperbolic extension satisfies the scheme (D), for every space `F`. -/
theorem schemeD_hyp (F : FormAction G V) : F.hyp.SchemeD := by
  classical
  intro ι κ _ _ A a
  by_cases h₁ : (fun i => (a i).1) ∈ LinearMap.range (F.mat A)
  · -- The system for the first components is solved by `x₁`. The second components of `a` define a
    -- functional `φ` on `V ^ ι`.
    obtain ⟨x₁, hx₁⟩ := h₁
    replace hx₁ i : F.form (A i) x₁ = (a i).1 := by rw [← mat_apply, hx₁]
    let φ : Dual k (ι → V) := ∑ i, (a i).2 ∘ₗ LinearMap.proj i
    have hφ (z : ι → V) : φ z = ∑ i, (a i).2 (z i) := by simp [φ]
    by_cases h₂ : φ ∈ LinearMap.range (F.mat fun j i => bar (A i j)).dualMap
    · -- If `φ` factors through the adjoint matrix, then the system has a solution.
      obtain ⟨ψ, hψ⟩ := h₂
      refine .inl ⟨fun j => (x₁ j, ψ ∘ₗ LinearMap.single k (fun _ => V) j), fun i => ?_⟩
      rw [hyp_form]
      refine Prod.ext (hx₁ i) (LinearMap.ext fun v => ?_)
      have h : φ (Pi.single i v) = (a i).2 v := by
        rw [hφ, Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (by simp), Pi.single_eq_same]
      rw [← h, ← hψ, LinearMap.dualMap_apply, mat_single, ← sum_dual_single ψ]
      simp
    · -- Otherwise `φ` does not vanish on the kernel of the adjoint matrix.
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator] at h₂
      push Not at h₂
      obtain ⟨z, hz, hz'⟩ := h₂
      replace hz j : F.form (fun i => bar (A i j)) z = 0 := by
        rw [← mat_apply F fun j i => bar (A i j), LinearMap.mem_ker.mp hz, Pi.zero_apply]
      refine .inr ⟨fun i => (z i, 0), fun j => ?_, ?_⟩
      · rw [hyp_form]
        simp [hz]
      · have h : ∑ i, F.B (a i).1 (z i) = 0 := by simp [← hx₁, sum_B_form, hz]
        simp only [hyp_B, LinearMap.zero_apply, add_zero, Finset.sum_add_distrib, h, zero_add]
        rw [← hφ, eq_one_of_ne_zero hz']
  · -- The system for the first components has no solution: a functional `h` on `V ^ ι` that
    -- separates them from the image of the matrix refutes the system.
    obtain ⟨h, hh, hA⟩ := Submodule.exists_le_ker_of_notMem h₁
    refine .inr ⟨fun i => (0, h ∘ₗ LinearMap.single k (fun _ => V) i), fun j => ?_, ?_⟩
    · rw [hyp_form]
      refine Prod.ext (by simp [form]) (LinearMap.ext fun v => ?_)
      have h' := LinearMap.mem_ker.mp (hA ⟨Pi.single j v, rfl⟩)
      rw [mat_single, ← sum_dual_single h] at h'
      simpa using h'
    · simp only [hyp_B, map_zero, zero_add, add_zero]
      rw [← eq_one_of_ne_zero hh, ← sum_dual_single h]
      simp

end Hyperbolic

/-! ### The orthogonal sum of two spaces -/

section Prod

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The orthogonal sum of two spaces. -/
def prod (F : FormAction G V) (H : FormAction G W) : FormAction G (V × W) where
  B := LinearMap.mk₂ k (fun x y => F.B x.1 y.1 + H.B x.2 y.2)
    (fun x x' y => by simp; abel) (fun c x y => by simp [mul_add])
    (fun x y y' => by simp; abel) (fun c x y => by simp [mul_add])
  ρ := F.ρ.prod H.ρ
  alt x := by simp [F.alt, H.alt]
  isometry g x y := by simp [F.isometry, H.isometry, Representation.prod]

variable (F : FormAction G V) (H : FormAction G W)

theorem prod_B (x y : V × W) : (F.prod H).B x y = F.B x.1 y.1 + H.B x.2 y.2 := rfl

/-- The first summand is embedded into the orthogonal sum. -/
theorem isEmbedding_inl : IsEmbedding F (F.prod H) (LinearMap.inl k V W) where
  injective := LinearMap.inl_injective
  map_form v w := by simp [prod_B]
  map_ρ g v := Prod.ext rfl (map_zero (H.ρ g)).symm

/-- The second summand is embedded into the orthogonal sum. -/
theorem isEmbedding_inr : IsEmbedding H (F.prod H) (LinearMap.inr k V W) where
  injective := LinearMap.inr_injective
  map_form v w := by simp [prod_B]
  map_ρ g v := Prod.ext (map_zero (F.ρ g)).symm rfl

variable {F H}

/-- An embedding of the first summand into itself extends to the orthogonal sum by the identity on
the second summand. -/
theorem IsEmbedding.prodMap_id {f : V →ₗ[k] V} (hf : IsEmbedding F F f) :
    IsEmbedding (F.prod H) (F.prod H) (f.prodMap LinearMap.id) where
  injective := Function.Injective.prodMap hf.injective Function.injective_id
  map_form x y := by simp [prod_B, hf.map_form]
  map_ρ g x := Prod.ext (hf.map_ρ g x.1) rfl

private theorem prod_form {κ : Type} [Fintype κ] (ℓ : κ → k[G]) (x : κ → V × W) :
    (F.prod H).form ℓ x = (F.form ℓ fun j => (x j).1, H.form ℓ fun j => (x j).2) :=
  Prod.ext
    (map_form_of_comm (F := F.prod H) (H := F) (g := LinearMap.fst k V W) (fun _ _ => rfl) ℓ x)
    (map_form_of_comm (F := F.prod H) (H := H) (g := LinearMap.snd k V W) (fun _ _ => rfl) ℓ x)

/-- The scheme (D) passes to orthogonal sums of two spaces. -/
theorem SchemeD.prod (hF : F.SchemeD) (hH : H.SchemeD) : (F.prod H).SchemeD := by
  intro ι κ _ _ A a
  obtain ⟨x, hx⟩ | ⟨z, hz, hz'⟩ := hF ι κ A fun i => (a i).1
  · obtain ⟨y, hy⟩ | ⟨z, hz, hz'⟩ := hH ι κ A fun i => (a i).2
    · exact .inl ⟨fun j => (x j, y j), fun i => by rw [prod_form, hx, hy]⟩
    · refine .inr ⟨fun i => (0, z i), fun j => ?_, by simpa [prod_B] using hz'⟩
      rw [prod_form, hz]
      exact Prod.ext (F.form_zero _) rfl
  · refine .inr ⟨fun i => (z i, 0), fun j => ?_, by simpa [prod_B] using hz'⟩
    rw [prod_form, hz]
    exact Prod.ext rfl (H.form_zero _)

/-- The scheme (O) passes from the second summand to the orthogonal sum. -/
theorem SchemeO.prod (hH : H.SchemeO) : (F.prod H).SchemeO := by
  intro κ _ π hπ C hC
  obtain ⟨u, hu, huC⟩ := hH κ π hπ (Prod.snd '' C) (hC.image _)
  exact ⟨fun j => (0, u j), (isEmbedding_inr F H).satisfies_iff.2 hu, fun c hc j => by
    simpa [prod_B] using huC c.2 ⟨c, hc, rfl⟩ j⟩

end Prod

/-! ### Orthogonal direct sums -/

section DirectSum

variable {J : Type*} {E : J → Type*} [∀ j, AddCommGroup (E j)] [∀ j, Module k (E j)]

open Classical in
private theorem lsum_B_apply (F : ∀ j, FormAction G (E j)) (x y : Π₀ j, E j) :
    DFinsupp.lsum ℕ (fun j => LinearMap.lcomp k k (DFinsupp.lapply j) ∘ₗ (F j).B) x y =
      ∑ j ∈ x.support, (F j).B (x j) (y j) := by
  rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum, LinearMap.sum_apply]
  rfl

open Classical in
/-- The orthogonal direct sum of a family of spaces: its form is `B x y = ∑ j, B (x j) (y j)`, and
the group acts on each component. -/
def directSum (F : ∀ j, FormAction G (E j)) : FormAction G (Π₀ j, E j) where
  B := DFinsupp.lsum ℕ fun j => LinearMap.lcomp k k (DFinsupp.lapply j) ∘ₗ (F j).B
  ρ :=
    { toFun := fun g => DFinsupp.mapRange.linearMap fun j => (F j).ρ g
      map_one' := by
        ext x j
        simp
      map_mul' := fun g h => by
        ext x j
        simp }
  alt x := by simp only [lsum_B_apply, (F _).alt, Finset.sum_const_zero]
  isometry g x y := by
    change DFinsupp.lsum ℕ (fun j => LinearMap.lcomp k k (DFinsupp.lapply j) ∘ₗ (F j).B)
      (DFinsupp.mapRange.linearMap (fun j => (F j).ρ g) x)
      (DFinsupp.mapRange.linearMap (fun j => (F j).ρ g) y) = _
    rw [lsum_B_apply, lsum_B_apply]
    refine Finset.sum_congr ?_ fun j _ => (F j).isometry g _ _
    ext j
    have h : Function.Injective ((F j).ρ g) :=
      Function.LeftInverse.injective ((F j).ρ.inv_self_apply g)
    simp [map_eq_zero_iff _ h]

open Classical in
/-- The form of the direct sum. -/
theorem directSum_B (F : ∀ j, FormAction G (E j)) (x y : Π₀ j, E j) :
    (directSum F).B x y = ∑ j ∈ x.support, (F j).B (x j) (y j) :=
  lsum_B_apply F x y

open Classical in
private theorem directSum_B_single (F : ∀ j, FormAction G (E j)) (j : J) (v : E j)
    (y : Π₀ j, E j) : (directSum F).B (DFinsupp.single j v) y = (F j).B v (y j) := by
  simp [directSum]

open Classical in
/-- Every summand is embedded into the direct sum. -/
theorem isEmbedding_directSum (F : ∀ j, FormAction G (E j)) (j : J) :
    IsEmbedding (F j) (directSum F) (DFinsupp.lsingle j) where
  injective := DFinsupp.single_injective
  map_form v w := by simp [directSum_B_single]
  map_ρ g v := (DFinsupp.mapRange_single (hf := fun j => map_zero ((F j).ρ g))).symm

private theorem directSum_form_apply (F : ∀ j, FormAction G (E j)) {κ : Type} [Fintype κ]
    (ℓ : κ → k[G]) (x : κ → Π₀ j, E j) (j : J) :
    (directSum F).form ℓ x j = (F j).form ℓ fun i => x i j :=
  map_form_of_comm (F := directSum F) (H := F j) (g := DFinsupp.lapply j) (fun _ _ => rfl) ℓ x

/-- The scheme (D) passes to direct sums. -/
theorem schemeD_directSum {F : ∀ j, FormAction G (E j)} (h : ∀ j, (F j).SchemeD) :
    (directSum F).SchemeD := by
  classical
  intro ι κ _ _ A a
  by_cases H : ∀ j, ∃ x : κ → E j, ∀ i, (F j).form (A i) x = a i j
  · -- Solve the system in each component, by `0` outside of the support of the right hand sides.
    left
    choose x hx using H
    refine ⟨fun l => DFinsupp.mk (Finset.univ.biUnion fun i => (a i).support) fun j => x j l,
      fun i => DFinsupp.ext fun j => ?_⟩
    rw [directSum_form_apply]
    by_cases hj : j ∈ Finset.univ.biUnion fun i => (a i).support
    · simp only [DFinsupp.mk_of_mem hj, hx]
    · have h₀ : a i j = 0 := by
        by_contra h₀
        exact hj (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, DFinsupp.mem_support_iff.mpr h₀⟩)
      simp only [DFinsupp.mk_of_notMem hj, h₀, form, map_zero, Finset.sum_const_zero]
  · -- A vector that refutes the system in one component refutes it in the direct sum.
    right
    push Not at H
    obtain ⟨j, hj⟩ := H
    obtain ⟨x, hx⟩ | ⟨z, hz, hz'⟩ := h j ι κ A fun i => a i j
    · obtain ⟨i, hi⟩ := hj x
      exact absurd (hx i) hi
    · refine ⟨fun i => DFinsupp.lsingle (R := k) j (z i), fun l => ?_, ?_⟩
      · rw [← (isEmbedding_directSum F j).apply_form, hz, map_zero]
      · simp only [DFinsupp.lsingle_apply, B_comm _ (a _), directSum_B_single, B_comm _ (z _), hz']

/-- A direct sum satisfies the scheme (O) if every pattern that is realized somewhere is realized in
infinitely many summands. -/
theorem schemeO_directSum {F : ∀ j, FormAction G (E j)}
    (h : ∀ (n : ℕ) (π : Pattern G (Fin n)), π.Realizable →
      {j | ∃ u, (F j).Satisfies π u}.Infinite) : (directSum F).SchemeO := by
  classical
  intro κ _ π hπ C hC
  let e := Fintype.equivFin κ
  have hπ' : (π.map e).Realizable := by
    obtain ⟨E₀, _, _, H, u, hu⟩ := hπ
    refine ⟨E₀, _, _, H, u ∘ e.symm, Pattern.satisfies_map_iff.mpr ?_⟩
    simpa [Function.comp_assoc] using hu
  -- Choose a summand that realizes the pattern and is orthogonal to `C`.
  obtain ⟨j, ⟨u, hu⟩, hj⟩ := (h _ _ hπ').exists_notMem_finite
    (hC.biUnion fun c _ => c.support.finite_toSet)
  refine ⟨fun i => DFinsupp.lsingle (R := k) j (u (e i)),
    (isEmbedding_directSum F j).satisfies_iff.2 (Pattern.satisfies_map_iff.mp hu),
    fun c hc i => ?_⟩
  have hcj : c j = 0 := by
    by_contra h₀
    exact hj (Set.mem_biUnion hc (DFinsupp.mem_support_iff.mpr h₀))
  exact (directSum_B_single F j _ c).trans (by rw [hcj, map_zero])

end DirectSum

/-! ### The extension theorem -/

section Extension

/-- A space that satisfies the scheme (D) is nondegenerate: the system without unknowns whose only
equation is `0 = v` has no solution if `v ≠ 0`. -/
theorem SchemeD.nondegenerate {V : Type*} [AddCommGroup V] [Module k V] {F : FormAction G V}
    (h : F.SchemeD) : F.Nondegenerate := by
  intro v hv
  obtain ⟨x, hx⟩ | ⟨z, -, hz⟩ := h Unit Empty (fun _ => Empty.elim) fun _ => v
  · exact absurd (by simpa [form] using (hx ()).symm) hv
  · exact ⟨z (), by simpa using hz⟩

open Classical in
/-- For every finite set `I` the pattern `B (x i) (y s) = 1` for `i ∈ s`, `B (x i) (y s) = 0` for
`i ∉ s`, with unknowns `x i` for `i : I` and `y s` for `s : Set I`. -/
def shattering (G : Type) [Group G] (I : Type) [Finite I] : Pattern G (I ⊕ Set I) where
  eqs := ∅
  vals := Set.range fun p : I × Set I =>
    (Pi.single (Sum.inl p.1) 1, Pi.single (Sum.inr p.2) 1, if p.1 ∈ p.2 then 1 else 0)
  eqs_finite := Set.finite_empty
  vals_finite := Set.finite_range _

theorem satisfies_shattering_iff {V : Type*} [AddCommGroup V] [Module k V] {F : FormAction G V}
    {I : Type} [Fintype I] [Fintype (Set I)] {u : I ⊕ Set I → V} :
    F.Satisfies (shattering G I) u ↔ ∀ i s, F.B (u (Sum.inl i)) (u (Sum.inr s)) = 1 ↔ i ∈ s := by
  classical
  have h : ∀ (c : k) (p : Prop) [Decidable p], (c = if p then 1 else 0) ↔ (c = 1 ↔ p) := by
    intro c p _
    by_cases hp : p <;> simp only [hp, ite_true, ite_false, iff_true, iff_false]
    revert c
    decide
  simp only [Satisfies, shattering, Set.mem_empty_iff_false, false_implies, implies_true, true_and,
    Set.forall_mem_range, Prod.forall, form_single, h]

/-- The pattern `shattering` is realized in the hyperbolic extension of the space `I → k` with the
zero form and the trivial action. -/
theorem realizable_shattering (I : Type) [Fintype I] [Fintype (Set I)] :
    (shattering G I).Realizable := by
  classical
  let F : FormAction G (I → k) := ⟨0, Representation.trivial k G _, fun _ => rfl, fun _ _ _ => rfl⟩
  refine ⟨_, _, _, F.hyp, Sum.elim (fun i => (Pi.single i 1, 0))
    (fun s => (0, ∑ i, if i ∈ s then LinearMap.proj i else 0)), satisfies_shattering_iff.2 ?_⟩
  intro i s
  have h : (∑ j, if j ∈ s then LinearMap.proj j else 0 : Dual k (I → k)) (Pi.single i 1) =
      if i ∈ s then 1 else 0 := by
    rw [LinearMap.sum_apply, Finset.sum_eq_single i]
    · split_ifs <;> simp
    · intro j _ hj
      split_ifs <;> simp [hj]
    · simp
  simp only [Sum.elim_inl, Sum.elim_inr, hyp_B, map_zero, zero_add, add_zero, h]
  simp

/-- A space that satisfies the scheme (O) is infinite: two vectors with `B v w = 1` cannot be
orthogonal to the whole space. -/
theorem SchemeO.infinite {V : Type*} [AddCommGroup V] [Module k V] {F : FormAction G V}
    (h : F.SchemeO) : Infinite V := by
  classical
  by_contra hV
  rw [not_infinite_iff_finite] at hV
  obtain ⟨u, hu, hC⟩ := h _ _ (realizable_shattering Unit) Set.univ Set.finite_univ
  have h₁ := (satisfies_shattering_iff.1 hu () Set.univ).2 trivial
  rw [hC _ trivial] at h₁
  exact zero_ne_one h₁

/-- A space with an alternating form and an action, bundled with its set of vectors. -/
private structure Space (G : Type) [Group G] where
  /-- The vectors. -/
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]
  /-- The form and the action. -/
  formAction : FormAction G carrier

attribute [local instance] Space.addCommGroup Space.module

/-- There is a space that satisfies the schemes (D) and (O): the direct sum of the hyperbolic
extensions of countably many copies of a realization of each realizable pattern. -/
theorem exists_schemes (G : Type) [Group G] :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module k W) (H : FormAction G W),
      H.SchemeD ∧ H.SchemeO := by
  have key (π : Σ n, {π : Pattern G (Fin n) // π.Realizable}) :
      ∃ (S : Space G) (u : Fin π.1 → S.carrier), S.formAction.Satisfies π.2.1 u := by
    obtain ⟨n, π, E, _, _, H, u, hu⟩ := π
    exact ⟨⟨E, H⟩, u, hu⟩
  choose S u hu using key
  refine ⟨_, _, _, directSum fun j : (Σ n, {π : Pattern G (Fin n) // π.Realizable}) × ℕ =>
    (S j.1).formAction.hyp, schemeD_directSum fun j => schemeD_hyp _,
    schemeO_directSum fun n π hπ => ?_⟩
  refine (Set.infinite_range_of_injective (f := fun i : ℕ => (⟨n, π, hπ⟩, i)) ?_).mono ?_
  · intro i i' h
    simpa using h
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, (isEmbedding_hyp _).satisfies_iff.2 (hu ⟨n, π, hπ⟩)⟩

/-- Every space with an alternating form, which may be degenerate, and an action of `G` by
isometries is embedded into an infinite nondegenerate space that satisfies the schemes (D) and (O).
Moreover there is a linear retraction of the extension onto the given space that commutes with the
action, and every automorphism of the given space extends to an embedding of the extension into
itself. -/
theorem exists_extension {V : Type} [AddCommGroup V] [Module k V] (F : FormAction G V) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module k W) (H : FormAction G W) (f : V →ₗ[k] W),
      IsEmbedding F H f ∧ H.Nondegenerate ∧ Infinite W ∧ H.SchemeD ∧ H.SchemeO ∧
      (∃ r : W →ₗ[k] V, (∀ g w, r (H.ρ g w) = F.ρ g (r w)) ∧ ∀ v, r (f v) = v) ∧
      ∀ α : V ≃ₗ[k] V, (∀ v w, F.B (α v) (α w) = F.B v w) → (∀ g v, α (F.ρ g v) = F.ρ g (α v)) →
        ∃ β : W →ₗ[k] W, IsEmbedding H H β ∧ ∀ v, β (f v) = f (α v) := by
  obtain ⟨U, _, _, K, hD, hO⟩ := exists_schemes G
  have hD' : (F.hyp.prod K).SchemeD := F.schemeD_hyp.prod hD
  have hO' : (F.hyp.prod K).SchemeO := hO.prod
  refine ⟨(V × Dual k V) × U, _, _, F.hyp.prod K, LinearMap.inl k _ _ ∘ₗ LinearMap.inl k _ _,
    (isEmbedding_inl _ _).comp F.isEmbedding_hyp, hD'.nondegenerate, hO'.infinite, hD', hO',
    ⟨LinearMap.fst k _ _ ∘ₗ LinearMap.fst k _ _, fun _ _ => rfl, fun _ => rfl⟩, fun α hα hρ => ?_⟩
  exact ⟨_, (F.isEmbedding_hyp_map α hα hρ).prodMap_id, fun v => by simp⟩

end Extension

end FormAction

end P0079
