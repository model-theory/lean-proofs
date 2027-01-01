module

public import Formalized.P0109.General.Criterion.Components
public import Formalized.P0109.General.Question
import Formalized.Common.OMinimalChoice
import Mathlib.Algebra.Group.Shrink
import Mathlib.Logic.Small.Basic
import Mathlib.Order.Interval.Set.Infinite

/-!
# Extensions by finite groups that need not be central

Let `G` be a definable group in an o-minimal structure, and let `π : E → G` be a homomorphism from
an abstract group onto `G` with a finite kernel. We show that, up to isomorphism, `E` and `π` are
definable (`exists_definable_of_finite_ker`). Here we assume that all tame groups are `Nice`; this
is proved in the file `Answer`. The kernel need not be central or commutative.

* `exists_interpGroup_of_finite_kernel`: `E` is an interpretable group such that `π` is definable.
  For the proof let `C` be the centralizer of the kernel in `E`. It has finite index, so its image
  `H` in `G` is a subgroup of finite index, and such a subgroup is definable. The homomorphism from
  `C` to `H` has a central kernel. So `C` is an interpretable group, because `H` is `Nice`. The
  conjugation by an element of `E` is definable on `C`, because the definable structure on `C` is
  unique (`definableOver_eq_conj`). It remains to use that `E` is a union of finitely many cosets of
  `C` (`exists_interpGroup_of_finiteIndex`).
* `hasDefinableModel_of_interpGroup`: an interpretable group `E` with a definable homomorphism with
  a finite kernel onto a definable group `G` is isomorphic to a definable group. An o-minimal
  structure has definable choice from finite sets, so there is a definable map `s : G → E` with
  `π (s g) = g`. An element of `E` is given by its image in `G` and an element of the kernel.
-/

@[expose] public section

-- All statements are about o-minimal expansions of dense linear orders without endpoints.
set_option linter.unusedSectionVars false

open FirstOrder FirstOrder.Language Set

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]
  {Q : Type w} [Group Q] {D : L.InterpGroup M Q}

/-- **Extensions by finite groups are interpretable.** Suppose that all tame groups are `Nice`. Let
`Q` be a tame group, and let `1 → Γ → E → Q → 1` be an extension of abstract groups with a finite
group `Γ`. Then `E` is an interpretable group such that the map `E → Q` is definable. The group `Γ`
need not be commutative, and it need not lie in the centre of `E`. -/
theorem exists_interpGroup_of_finite_kernel [Nonempty M]
    (hN : ∀ (Q : Type w) [Group Q] (D : L.InterpGroup M Q), IsTame D → Nice D) (hD : IsTame D)
    {Γ E : Type w} [Group Γ] [Finite Γ] [Group E] (S : GroupExtension Γ E Q) :
    ∃ DE : L.InterpGroup M E, IsDefinableHom DE D S.rightHom := by
  -- The centralizer `C` of `Γ` has finite index, and so has its image `H` in `Q`.
  let C : Subgroup E := S.conjAct.ker
  let H : Subgroup Q := C.map S.rightHom
  have hHfin : H.FiniteIndex := Subgroup.FiniteIndex.map_of_surjective _ S.rightHom_surjective
  have hH : D.IsDefinable (H : Set Q) := (hN Q D hD).finiteIndexDefinable Q D (MonoidHom.id Q)
    Function.surjective_id isDefinableHom_id (Finite.of_injective (fun _ => ()) fun x y _ =>
      Subtype.ext (x.2.trans y.2.symm)) H hHfin
  have hDH : IsTame (D.subgroup H hH) := hD.subgroup hH
  -- `C` is a central extension of `H`.
  let q : C →* H := S.rightHom.subgroupMap C
  have hker (z : q.ker) (c : C) : (c : C) * z = z * c := by
    obtain ⟨γ, hγ⟩ : ((z : C) : E) ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom]
      exact congrArg Subtype.val z.2
    refine Subtype.ext ?_
    have h₁ : S.conjAct (c : E) γ = γ := by rw [show S.conjAct (c : E) = 1 from c.2]; rfl
    have h₂ := S.inl_conjAct_comm (e := (c : E)) (n := γ)
    rw [h₁, eq_mul_inv_iff_mul_eq, hγ] at h₂
    exact h₂.symm
  let : CommGroup q.ker :=
    { (inferInstance : Group q.ker) with mul_comm := fun x y => Subtype.ext (hker y x) }
  have : Finite q.ker := by
    have := (S.range_inl_eq_ker_rightHom ▸ Set.finite_range S.inl :
      (S.rightHom.ker : Set E).Finite).to_subtype
    exact Finite.of_injective (β := (S.rightHom.ker : Set E))
      (fun z => ⟨((z : C) : E), congrArg Subtype.val z.2⟩) fun x y h =>
        Subtype.ext (Subtype.ext (congrArg (fun z : (S.rightHom.ker : Set E) => (z : E)) h))
  let T : GroupExtension q.ker C H :=
    { inl := q.ker.subtype
      rightHom := q
      inl_injective := Subtype.val_injective
      range_inl_eq_ker_rightHom := q.ker.range_subtype
      rightHom_surjective := S.rightHom.subgroupMap_surjective C }
  have hT : T.inl.range ≤ Subgroup.center C := by
    rintro _ ⟨z, rfl⟩
    exact Subgroup.mem_center_iff.2 fun c => hker z c
  -- So the group `A` of all elements of `C` is interpretable, and its map to `H` is definable.
  have htop : (D.subgroup H hH).IsDefinable ((⊤ : Subgroup H) : Set H) := isDefinable_univ
  have hnice : Nice ((D.subgroup H hH).subgroup ⊤ htop) := hN _ _ (hDH.subgroup htop)
  obtain ⟨DA, hDA⟩ := exists_interpGroup_comap hT hnice
  let ι : (⊤ : Subgroup H).comap T.rightHom →* C := Subgroup.subtype _
  have hι : Function.Surjective ι := fun c => ⟨⟨c, Subgroup.mem_top _⟩, rfl⟩
  have hrange : (C.subtype.comp ι).range = C := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 hι, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
  have hπ : IsDefinableHom DA D (S.rightHom.comp (C.subtype.comp ι)) :=
    hDA.comp (isDefinableHom_subtype hH)
  refine exists_interpGroup_of_finiteIndex (DA := DA) (α := C.subtype.comp ι)
    (by rw [hrange]; infer_instance) (by rw [hrange]; infer_instance) (fun e => ?_) hπ
  -- The conjugation by `e` is definable on `C`, because the definable structure is unique.
  let β : (⊤ : Subgroup H).comap T.rightHom →* C :=
    (MulAut.conjNormal e : MulAut C).toMonoidHom.comp ι
  have hβ (b) : (β b : E) = e * ι b * e⁻¹ := MulAut.conjNormal_apply e (ι b)
  have hβker : (T.rightHom.comp β).ker = (T.rightHom.comp ι).ker := by
    ext b
    have h₁ : S.rightHom (β b) = 1 ↔ S.rightHom (ι b) = 1 := by
      rw [hβ, map_mul, map_mul, map_inv, mul_inv_eq_one, mul_eq_left]
    exact ⟨fun h => Subtype.ext (h₁.1 (congrArg Subtype.val h)),
      fun h => Subtype.ext (h₁.2 (congrArg Subtype.val h))⟩
  have hβD : IsDefinableHom DA (D.subgroup H hH) (T.rightHom.comp β) := by
    let := plots D
    have := isSort_plots D
    have := definableMul_plots D
    let := plots DA
    let := plots (D.subgroup H hH)
    have := isSort_plots (D.subgroup H hH)
    refine isDefinableHom_iff_plots.2 (.of_graph_sort ?_)
    have h₁ : L.DefinableOver (univ : Set M) fun p : (⊤ : Subgroup H).comap T.rightHom × H =>
        S.rightHom e * S.rightHom (ι p.1) * (S.rightHom e)⁻¹ = p.2 :=
      .eq_sort (.mul_group (.mul_group (.const_sort _) ((isDefinableHom_iff_plots.1 hπ).comp .fst))
        (.const_sort _)) ((definableOver_val hH).comp .snd)
    refine (congrArg _ (funext fun p => propext ?_)).mp h₁
    rw [← map_inv, ← map_mul, ← map_mul, ← hβ]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have h₁ := definableOver_eq_conj hT (α := ι) (β := β) hDA hβD (finite_ker_comap_subtype T ⊤)
    (hβker ▸ finite_ker_comap_subtype T ⊤) 1 hnice.finiteIndexDefinable fun x =>
      ⟨fun _ => ⟨?_, ?_⟩, fun _ => Subgroup.mem_top x⟩
  · refine (congrArg _ (funext fun p => propext ?_)).mp h₁
    rw [one_mul, inv_one, mul_one, Subtype.ext_iff, hβ]
    rfl
  · obtain ⟨c, hc⟩ := T.rightHom_surjective x
    obtain ⟨a, rfl⟩ := hι c
    exact ⟨a, hc⟩
  · obtain ⟨c, hc⟩ := T.rightHom_surjective x
    obtain ⟨a, ha⟩ := hι ((MulAut.conjNormal e : MulAut C).symm c)
    refine ⟨a, ?_⟩
    rw [one_mul, inv_one, mul_one, ← hc]
    exact congrArg T.rightHom ((congrArg _ ha).trans (MulEquiv.apply_symm_apply _ c))

/-- **From interpretable groups to definable groups.** Let `G` be a definable group, and let
`1 → Γ → E → G → 1` be an extension by a finite group. If `E` is an interpretable group such that
the map `E → G` is definable, then the extension is equivalent to a definable extension. -/
theorem hasDefinableModel_of_interpGroup [Nonempty M] {n : ℕ} {G : Set (Fin n → M)} [Group G]
    {hG : (univ : Set M).Definable L G}
    {hmul : (univ : Set M).Definable L {p : (Fin n ⊕ Fin n) ⊕ Fin n → M |
      ∃ x y : G, p = Sum.elim (Sum.elim x y) (x * y : G)}}
    {Γ E : Type w} [Group Γ] [Finite Γ] [Group E] {S : GroupExtension Γ E G}
    {DE : L.InterpGroup M E} (h : IsDefinableHom DE (ofDefinable hG hmul) S.rightHom) :
    HasDefinableModel L univ S (fun g : G => (g : Fin n → M)) := by
  have : Infinite M := NoMaxOrder.infinite
  let := plots (ofDefinable hG hmul)
  have := isSort_plots (ofDefinable hG hmul)
  let := plots DE
  have := isSort_plots DE
  have := definableMul_plots DE
  have hπ : L.DefinableOver (univ : Set M) S.rightHom := isDefinableHom_iff_plots.1 h
  -- The tuple of an element of `G` is a definable function.
  have hval : L.DefinableOver (univ : Set M) fun g : G => (g : Fin n → M) := by
    refine .of_graph_sort (DefinableOver.comp (g := fun p : G × (Fin n → M) => (p.2, p.1))
      ((definableOver_proj_iff (D := ofDefinable hG hmul)
        (P := fun x (g : G) => (g : Fin n → M) = x)).2 ?_) (by fun_prop))
    refine (congrArg _ (funext fun p => propext (and_congr_right fun hp => ?_))).mp
      (.and ((definableOver_iff_definable.2 hG).comp .snd) (.eq_sort .snd .fst) :
        L.DefinableOver (univ : Set M) fun p : (Fin n → M) × (Fin n → M) => p.2 ∈ G ∧ p.2 = p.1)
    exact iff_of_eq (congrArg (· = p.1) (coe_toGroup (G := G) hp).symm)
  -- Every element of `E` is a product of an element of `Γ` and a value of a definable section `s`.
  obtain ⟨s, hs, hs', -⟩ := DefinableOver.exists_choice_of_finite (L := L) (M := M) (X := G)
    (Y := E) (E := fun q => {e | S.rightHom e = q})
    (.ofPred (.eq_sort (hπ.comp .snd) .fst)) (finite_fibre S) S.rightHom_surjective
  have hs' (g : G) : S.rightHom (s g) = g := hs' g
  choose k hk using fun e : E => exists_eq_inl_mul S (hs' (S.rightHom e)).symm
  let := PlotSpace.discrete L M Γ
  have hkD : L.DefinableOver (univ : Set M) k := by
    refine DefinableOver.discrete_iff.2 fun γ => (congrArg _ (funext fun e => propext ?_)).mp
      (.eq_sort .id (.mul_group (.const_sort (S.inl γ)) (hs.comp hπ)) :
        L.DefinableOver (univ : Set M) fun e : E => e = S.inl γ * s (S.rightHom e))
    nth_rw 1 [hk e]
    rw [mul_left_inj, S.inl_injective.eq_iff]
  -- The coordinates of an element of `E` are a label and the coordinates of its image.
  let t : Γ ↪ M := (Finite.equivFin Γ).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding M))
  let c (e : E) : Fin (n + 1) → M := Matrix.vecCons (t (k e)) (S.rightHom e : Fin n → M)
  have hc : L.DefinableOver (univ : Set M) c :=
    .vecCons ((DefinableOver.discrete_map t).comp hkD) (hval.comp hπ)
  refine ⟨n + 1, c, fun e f hef => ?_, ?_, ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := Matrix.vecCons_inj.1 hef
    rw [hk e, hk f, t.injective h₁, Subtype.ext h₂]
  · exact definableOver_iff_definable.1 (.exists_sort (.eq_sort (hc.comp .snd) .fst))
  · exact definableOver_iff_definable.1 (.exists_sort (.exists_sort (.eq_sort (.comp .fst .fst)
      (.sumElim (.sumElim (hc.comp (.comp .snd .fst)) (hc.comp .snd))
        (hc.comp (.mul_group (.comp .snd .fst) .snd))))))
  · exact definableOver_iff_definable.1 (.exists_sort (.eq_sort .fst
      (.sumElim (hc.comp .snd) (hval.comp (hπ.comp .snd)))))

omit [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered]
  [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M] in
/-- A group with a homomorphism with a finite kernel to a group `G` is isomorphic to a group in the
universe of `G`. -/
theorem small_of_finite_ker {G : Type w} [Group G] {E : Type*} [Group E] (π : E →* G)
    [Finite π.ker] : Small.{w} E := by
  have : Small.{w} (E ⧸ π.ker) := small_of_injective (QuotientGroup.kerLift_injective π)
  exact small_map (Subgroup.groupEquivQuotientProdSubgroup (s := π.ker))

/-- **Finite kernels.** Suppose that all tame groups are `Nice`. If an abstract group `E` has a
homomorphism `π` with a finite kernel onto a definable group `G`, then `E` is isomorphic to a
definable group `X`, and the homomorphism from `X` to `G` that corresponds to `π` is definable. -/
theorem exists_definable_of_finite_ker [Nonempty M]
    (hN : ∀ (Q : Type w) [Group Q] (D : L.InterpGroup M Q), IsTame D → Nice D)
    {n : ℕ} {G : Set (Fin n → M)} [Group G] (hG : (univ : Set M).Definable L G)
    (hmul : (univ : Set M).Definable L {p : (Fin n ⊕ Fin n) ⊕ Fin n → M |
      ∃ x y : G, p = Sum.elim (Sum.elim x y) (x * y : G)})
    {E : Type*} [Group E] (π : E →* G) (hπ : Function.Surjective π) (hker : Finite π.ker) :
    ∃ (m : ℕ) (X : Set (Fin m → M)) (_ : Group X) (φ : E ≃* X) (ρ : X →* G),
      (univ : Set M).Definable L X ∧
      (univ : Set M).Definable L {p : (Fin m ⊕ Fin m) ⊕ Fin m → M |
        ∃ x y : X, p = Sum.elim (Sum.elim x y) (x * y : X)} ∧
      (univ : Set M).Definable L {p : Fin m ⊕ Fin n → M | ∃ x : X, p = Sum.elim x (ρ x)} ∧
      ∀ e, ρ (φ e) = π e := by
  -- We may assume that `E` belongs to the universe of `M`.
  have := small_of_finite_ker π
  let ψ : E ≃* Shrink.{w} E := Shrink.mulEquiv.symm
  let π' : Shrink.{w} E →* G := π.comp ψ.symm.toMonoidHom
  have : Finite π'.ker := Finite.of_injective (fun x : π'.ker => (⟨ψ.symm x, x.2⟩ : π.ker))
    fun x y h => Subtype.ext (ψ.symm.injective (congrArg Subtype.val h))
  let S : GroupExtension π'.ker (Shrink.{w} E) G :=
    { inl := π'.ker.subtype
      rightHom := π'
      inl_injective := Subtype.val_injective
      range_inl_eq_ker_rightHom := π'.ker.range_subtype
      rightHom_surjective := hπ.comp ψ.symm.surjective }
  obtain ⟨DE, hDE⟩ := exists_interpGroup_of_finite_kernel hN
    (isTame_of_isDefinableGroup (isDefinableGroup_ofDefinable hG hmul)) S
  obtain ⟨m, X, _, S', ⟨φ⟩, hX, hXmul, hXπ⟩ :=
    hasDefinableModel_iff.1 (hasDefinableModel_of_interpGroup hDE)
  refine ⟨m, X, _, ψ.trans φ.toMulEquiv, S'.rightHom, hX, hXmul, hXπ, fun e => ?_⟩
  exact (congrFun φ.rightHom_comm (ψ e)).trans (congrArg π (ψ.symm_apply_apply e))

end P0109.General
