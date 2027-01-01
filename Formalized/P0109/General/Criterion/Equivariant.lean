module

public import Formalized.P0109.General.Criterion.Extension
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group

/-!
# Products of definable structures

Let `Q` be an interpretable group in an o-minimal structure, and let `1 → Γ → E → Q → 1` be a
central extension by a finite group. For a definable subgroup `K` of `Q` we regard a definable
structure on the preimage of `K` in `E` as the structure of an interpretable group on this preimage,
see `exists_interpGroup_comap`.

* `definableOver_eq_conj`: if `A` and `B` are such preimages, or any interpretable groups with
  homomorphisms to `E`, and `e ∈ E`, then the relation `a = e * b * e⁻¹` between elements of `A` and
  `B` is definable. This contains the uniqueness of the definable structure. The proof uses that
  subgroups of finite index of finite extensions of definable subgroups of `Q` are definable.
* `tripleProd S H K j` is the map `(a, y, b) ↦ a * j y * b` from `E_H × Y × E_K` to `E`, where `E_H`
  and `E_K` are the preimages of definable subgroups `H` and `K`, and `j y` runs through a finite
  family of elements of `E`. It is definable whether two of these products are equal
  (`definableOver_tripleProd_eq`). If `K'` is another definable subgroup, then it is also definable
  whether a product for `K` is equal to a product for `K'`, over the union of the double cosets
  `H * y * (K ∩ K')` (`definableOver_tripleProd_eq'`).
-/

@[expose] public section

-- All statements are about o-minimal expansions of dense linear orders without endpoints.
set_option linter.unusedSectionVars false

open FirstOrder FirstOrder.Language Set

universe u v w

namespace P0109.General

section Sorts

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

instance definableMul_prod {G G' : Type*} [Group G] [Group G'] [PlotSpace L M G] [PlotSpace L M G']
    [DefinableMul L M G] [DefinableMul L M G'] : DefinableMul L M (G × G') :=
  ⟨.prodMk (.mul_group (.comp .fst .fst) (.comp .fst .snd))
    (.mul_group (.comp .snd .fst) (.comp .snd .snd))⟩

variable {G : Type w} [Group G] [PlotSpace L M G] [IsSort L M G] [DefinableMul L M G]

open scoped Classical in
omit [PlotSpace L M G] [IsSort L M G] [DefinableMul L M G] in
/-- The element of a subgroup with a given value, and `1` for the elements outside of the subgroup.
-/
noncomputable def toSubgroup (P : Subgroup G) (g : G) : P := if h : g ∈ P then ⟨g, h⟩ else 1

omit [PlotSpace L M G] [IsSort L M G] [DefinableMul L M G] in
theorem coe_toSubgroup {P : Subgroup G} {g : G} (h : g ∈ P) : (toSubgroup P g : G) = g :=
  congrArg Subtype.val (dite_eq_left h)

omit [PlotSpace L M G] [IsSort L M G] [DefinableMul L M G] in
theorem toSubgroup_coe {P : Subgroup G} (g : P) : toSubgroup P g = g :=
  Subtype.ext (coe_toSubgroup g.2)

theorem definableOver_toSubgroup_mul {P : Subgroup G}
    (hP : L.IsDefinableSetOver (univ : Set M) (P : Set G)) :
    L.DefinableOver (univ : Set M) fun p : (G × G) × G =>
      (p.1.1 ∈ (P : Set G) ∧ p.1.2 ∈ (P : Set G) ∧ p.2 ∈ (P : Set G)) ∧
        toSubgroup P p.1.1 * toSubgroup P p.1.2 = toSubgroup P p.2 := by
  have hP' : L.DefinableOver (univ : Set M) fun g : G => g ∈ P := hP
  have h : L.DefinableOver (univ : Set M) fun p : (G × G) × G =>
      (p.1.1 ∈ P ∧ p.1.2 ∈ P ∧ p.2 ∈ P) ∧ p.1.1 * p.1.2 = p.2 :=
    .and (.and (hP'.comp (.comp .fst .fst)) (.and (hP'.comp (.comp .snd .fst)) (hP'.comp .snd)))
      (.eq_sort (.mul_group (.comp .fst .fst) (.comp .snd .fst)) .snd)
  refine (congrArg _ (funext fun p => propext (and_congr_right fun ⟨h₁, h₂, h₃⟩ => ?_))).mp h
  rw [Subtype.ext_iff, Subgroup.coe_mul, coe_toSubgroup h₁, coe_toSubgroup h₂, coe_toSubgroup h₃]

/-- A definable subgroup of a group that is a sort is an interpretable group. -/
noncomputable def ofSubgroup (P : Subgroup G)
    (hP : L.IsDefinableSetOver (univ : Set M) (P : Set G)) : L.InterpGroup M P :=
  InterpGroup.ofParam (X := G) (A := (P : Set G)) (f := toSubgroup P)
    (fun y => ⟨y, y.2, toSubgroup_coe y⟩) (definableOver_toSubgroup_mul hP)

/-- Definable conditions on the elements of a definable subgroup. -/
theorem definableOver_ofSubgroup_iff {P : Subgroup G}
    (hP : L.IsDefinableSetOver (univ : Set M) (P : Set G)) {Y : Type*} [PlotSpace L M Y]
    {R : Y → G → Prop} :
    (letI := plots (ofSubgroup P hP); L.DefinableOver (univ : Set M) fun p : Y × P => R p.1 p.2) ↔
      L.DefinableOver (univ : Set M) fun p : Y × G => p.2 ∈ P ∧ R p.1 p.2 := by
  refine (InterpGroup.definableOver_ofParam_iff (X := G) (A := (P : Set G)) (f := toSubgroup P)
    (fun y => ⟨y, y.2, toSubgroup_coe y⟩) (definableOver_toSubgroup_mul hP)
    (R := fun y (p : P) => R y p)).trans ?_
  refine iff_of_eq (congrArg _ (funext fun p => propext (and_congr_right fun h => ?_)))
  rw [coe_toSubgroup h]

/-- The inclusion of a definable subgroup is definable. -/
theorem definableOver_ofSubgroup_val {P : Subgroup G}
    (hP : L.IsDefinableSetOver (univ : Set M) (P : Set G)) :
    letI := plots (ofSubgroup P hP); L.DefinableOver (univ : Set M) (Subtype.val : P → G) := by
  let := plots (ofSubgroup P hP)
  have h := (definableOver_ofSubgroup_iff hP (Y := G) (R := fun g p => p = g)).2
    (.and (hP.comp .snd) (.eq_sort .snd .fst))
  exact .of_graph_sort (h.comp (g := fun p : P × G => (p.2, p.1)) (by fun_prop))

end Sorts

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]
  {Q : Type w} [Group Q] {D : L.InterpGroup M Q}
  {Γ E : Type w} [CommGroup Γ] [Finite Γ] [Group E] {S : GroupExtension Γ E Q}

/-- If the definable subgroup `K` of `Q` is `Nice`, then its preimage in `E` is an interpretable
group, and the projection of the preimage to `Q` is definable. -/
theorem exists_interpGroup_comap [Nonempty M] (hS : S.inl.range ≤ Subgroup.center E)
    {K : Subgroup Q} {hK : D.IsDefinable (K : Set Q)} (h : Nice (D.subgroup K hK)) :
    ∃ DK : L.InterpGroup M (K.comap S.rightHom),
      IsDefinableHom DK D (S.rightHom.comp (K.comap S.rightHom).subtype) := by
  obtain ⟨s, hs⟩ := exists_isStructureOn hS h
  have : Infinite M := NoMaxOrder.infinite
  let := PlotSpace.discrete L M Γ
  have := isSort_discrete L M Γ
  let := plots D
  have := isSort_plots D
  have hK' : L.DefinableOver (univ : Set M) fun g => g ∈ K := isDefinable_iff_plots.1 hK
  have hsK {x : Γ × Q} (hx : x.2 ∈ K) : S.rightHom (S.inl x.1 * s x.2) = x.2 := by
    rw [map_mul, S.rightHom_inl, one_mul, hs.rightHom_eq _ hx]
  have hsK' {x : Γ × Q} (hx : x.2 ∈ K) : S.inl x.1 * s x.2 ∈ K.comap S.rightHom := by
    rw [Subgroup.mem_comap, hsK hx]
    exact hx
  let A : Set (Γ × Q) := {x | x.2 ∈ K}
  let f (x : Γ × Q) : K.comap S.rightHom := toSubgroup _ (S.inl x.1 * s x.2)
  have hf (e : K.comap S.rightHom) : ∃ x ∈ A, f x = e := by
    obtain ⟨γ, hγ⟩ := exists_eq_inl_mul S (hs.rightHom_eq _ e.2).symm
    exact ⟨(γ, S.rightHom e), e.2,
      Subtype.ext ((coe_toSubgroup (hsK' (x := (γ, S.rightHom e)) e.2)).trans hγ.symm)⟩
  have hmul : L.DefinableOver (univ : Set M) fun p : ((Γ × Q) × (Γ × Q)) × (Γ × Q) =>
      (p.1.1 ∈ A ∧ p.1.2 ∈ A ∧ p.2 ∈ A) ∧ f p.1.1 * f p.1.2 = f p.2 := by
    refine (congrArg _ (funext fun p => propext (and_congr_right fun ⟨h₁, h₂, h₃⟩ => ?_))).mp
      (definableOver_inl_mul (A := (K : Set Q)) hS hs.definableOver_mul)
    rw [Subtype.ext_iff, Subgroup.coe_mul, coe_toSubgroup (hsK' h₁), coe_toSubgroup (hsK' h₂),
      coe_toSubgroup (hsK' h₃)]
  refine ⟨InterpGroup.ofParam hf hmul, isDefinableHom_iff_plots.2 ?_⟩
  let := plots (InterpGroup.ofParam hf hmul)
  refine .of_graph_sort ?_
  have h₁ := (InterpGroup.definableOver_ofParam_iff hf hmul (Y := Q)
    (R := fun q (e : K.comap S.rightHom) => S.rightHom e = q)).2 (by
      refine (congrArg _ (funext fun p => propext (and_congr_right fun h => ?_))).mp (.and
        (hK'.comp (.comp .snd .snd)) (.eq_sort (.comp .snd .snd) .fst) :
          L.DefinableOver (univ : Set M) fun p : Q × (Γ × Q) => p.2.2 ∈ K ∧ p.2.2 = p.1)
      rw [coe_toSubgroup (hsK' h), hsK h])
  exact h₁.comp (g := fun p : (K.comap S.rightHom) × Q => (p.2, p.1)) (by fun_prop)

/-- **The key lemma.** Let `A` and `B` be interpretable groups with homomorphisms `α` and `β` to
the extension `E`, such that the compositions with `E → Q` are definable and have finite kernels,
and let `e ∈ E`. Then the relation `α a = e * β b * e⁻¹` is definable, if every subgroup of finite
index of a finite extension of the group of all common values in `Q` is definable. -/
theorem definableOver_eq_conj (hS : S.inl.range ≤ Subgroup.center E) {A B : Type w} [Group A]
    [Group B] {DA : L.InterpGroup M A} {DB : L.InterpGroup M B} {α : A →* E} {β : B →* E}
    (hα : IsDefinableHom DA D (S.rightHom.comp α)) (hβ : IsDefinableHom DB D (S.rightHom.comp β))
    (hαf : Finite (S.rightHom.comp α).ker) (hβf : Finite (S.rightHom.comp β).ker) (e : E)
    {R : Subgroup Q} {hR : D.IsDefinable (R : Set Q)}
    (hU : FiniteIndexDefinable (D.subgroup R hR))
    (hRmem : ∀ q, q ∈ R ↔ (∃ a, S.rightHom (α a) = q) ∧ ∃ b, S.rightHom (e * β b * e⁻¹) = q) :
    letI := plots DA; letI := plots DB
    L.DefinableOver (univ : Set M) fun p : A × B => α p.1 = e * β p.2 * e⁻¹ := by
  let := plots D
  have := isSort_plots D
  have := definableMul_plots D
  let := plots DA
  have := isSort_plots DA
  have := definableMul_plots DA
  let := plots DB
  have := isSort_plots DB
  have := definableMul_plots DB
  have hα' : L.DefinableOver (univ : Set M) fun a => S.rightHom (α a) :=
    isDefinableHom_iff_plots.1 hα
  have hβ' : L.DefinableOver (univ : Set M) fun b => S.rightHom (β b) :=
    isDefinableHom_iff_plots.1 hβ
  -- The fibre product.
  let ε : B →* E := (MulAut.conj e).toMonoidHom.comp β
  have hε (b : B) : ε b = e * β b * e⁻¹ := rfl
  have hε' : L.DefinableOver (univ : Set M) fun b => S.rightHom (ε b) := by
    simp only [hε, map_mul]
    fun_prop
  let P : Subgroup (A × B) := (S.rightHom.comp (α.comp (MonoidHom.fst A B))).eqLocus
    (S.rightHom.comp (ε.comp (MonoidHom.snd A B)))
  have hPmem (p : A × B) : p ∈ P ↔ S.rightHom (α p.1) = S.rightHom (ε p.2) := Iff.rfl
  have hP : L.IsDefinableSetOver (univ : Set M) (P : Set (A × B)) :=
    .eq_sort (hα'.comp .fst) (hε'.comp .snd)
  let DP := ofSubgroup P hP
  let ψ : P →* R := ((S.rightHom.comp (α.comp (MonoidHom.fst A B))).comp P.subtype).codRestrict R
    fun p => (hRmem _).2 ⟨⟨_, rfl⟩, _, ((hPmem p).1 p.2).symm⟩
  have hψ (p : P) : (ψ p : Q) = S.rightHom (α (p : A × B).1) := rfl
  have hψs : Function.Surjective ψ := by
    rintro ⟨q, hq⟩
    obtain ⟨⟨a, ha⟩, b, hb⟩ := (hRmem q).1 hq
    exact ⟨⟨(a, b), ha.trans hb.symm⟩, Subtype.ext ha⟩
  have hψD : IsDefinableHom DP (D.subgroup R hR) ψ := by
    let := plots DP
    let := plots (D.subgroup R hR)
    have := isSort_plots (D.subgroup R hR)
    refine isDefinableHom_iff_plots.2 (.of_graph_sort ?_)
    have h₁ := (definableOver_ofSubgroup_iff hP (Y := R)
      (R := fun r p => S.rightHom (α p.1) = r)).2 (.and (hP.comp .snd) (.eq_sort
        (hα'.comp (.comp .fst .snd)) ((definableOver_val hR).comp .fst)))
    refine (congrArg _ (funext fun p => propext ?_)).mp
      (h₁.comp (g := fun p : P × R => (p.2, p.1)) (by fun_prop))
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hψf : Finite ψ.ker := by
    refine Finite.of_injective (β := (S.rightHom.comp α).ker × (S.rightHom.comp β).ker)
      (fun p => (⟨((p : P) : A × B).1, ?_⟩, ⟨((p : P) : A × B).2, ?_⟩)) ?_
    · exact congrArg Subtype.val p.2
    · have h₁ : S.rightHom (α ((p : P) : A × B).1) = 1 := congrArg Subtype.val p.2
      have h₂ := ((hPmem _).1 (p : P).2).symm.trans h₁
      rw [hε, map_mul, map_mul, map_inv, mul_inv_eq_one, mul_eq_left] at h₂
      exact h₂
    · intro p p' h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val h₁) (congrArg Subtype.val h₂)))
  -- The subgroup of finite index of the pairs with `α a = ε b`.
  have hδ (p : P) : ∃ γ, α (p : A × B).1 * (ε (p : A × B).2)⁻¹ = S.inl γ := by
    obtain ⟨γ, hγ⟩ := exists_eq_inl_mul S ((hPmem p).1 p.2)
    exact ⟨γ, by rw [hγ, mul_inv_cancel_right]⟩
  let δ : P →* E := MonoidHom.mk' (fun p => α (p : A × B).1 * (ε (p : A × B).2)⁻¹) fun p q => by
    obtain ⟨γ, hγ⟩ := hδ q
    have h₁ : α ((p * q : P) : A × B).1 * (ε ((p * q : P) : A × B).2)⁻¹ =
        α (p : A × B).1 * (α (q : A × B).1 * (ε (q : A × B).2)⁻¹) * (ε (p : A × B).2)⁻¹ := by
      simp only [Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, map_mul, mul_inv_rev, mul_assoc]
    rw [h₁, hγ, mul_assoc, ← (GroupExtension.commute_inl hS (ε (p : A × B).2)⁻¹ γ).eq, mul_assoc]
  have hδker (p : P) : p ∈ δ.ker ↔ α (p : A × B).1 = ε (p : A × B).2 := mul_inv_eq_one
  have hδr : Finite δ.range := by
    refine ((Set.finite_range S.inl).subset ?_).to_subtype
    rintro _ ⟨p, rfl⟩
    obtain ⟨γ, hγ⟩ := hδ p
    exact ⟨γ, hγ.symm⟩
  have hδD : DP.IsDefinable (δ.ker : Set P) :=
    hU _ DP ψ hψs hψD hψf δ.ker (Subgroup.finiteIndex_ker δ)
  let := plots DP
  have := isSort_plots DP
  have h₁ : L.DefinableOver (univ : Set M) fun p : A × B =>
      ∃ p' : P, p' ∈ δ.ker ∧ (p' : A × B) = p :=
    .exists_sort (.and ((isDefinable_iff_plots.1 hδD).comp .snd)
      (.eq_sort ((definableOver_ofSubgroup_val hP).comp .snd) .fst))
  refine (congrArg _ (funext fun p => propext ?_)).mp h₁
  constructor
  · rintro ⟨p', hp', rfl⟩
    exact (hδker p').1 hp'
  · intro hp
    have hp : α p.1 = ε p.2 := hp
    exact ⟨⟨p, (hPmem p).2 (congrArg S.rightHom hp)⟩, (hδker _).2 hp, rfl⟩

/-! ### Products of definable structures -/

/-- The preimage of a subgroup of `Q` is a finite extension of its image. -/
theorem finite_ker_comap_subtype (S : GroupExtension Γ E Q) (K : Subgroup Q) :
    Finite (S.rightHom.comp (K.comap S.rightHom).subtype).ker := by
  have := (finite_fibre S 1).to_subtype
  refine Finite.of_injective (β := {e | S.rightHom e = 1})
    (fun x => ⟨((x : K.comap S.rightHom) : E), x.2⟩) fun x y hxy => ?_
  exact Subtype.ext (Subtype.ext (congrArg (fun z : {e | S.rightHom e = 1} => (z : E)) hxy))

/-- The product `a * y * b` of an element `a` of the preimage of `H`, an element `y` of a finite
family, and an element `b` of the preimage of `K`. -/
def tripleProd (S : GroupExtension Γ E Q) (H K : Subgroup Q) {Y : Type*} (j : Y → E)
    (p : (H.comap S.rightHom × Y) × K.comap S.rightHom) : E := p.1.1 * j p.1.2 * p.2

variable {H K K' : Subgroup Q} {DH : L.InterpGroup M (H.comap S.rightHom)}
  {DK : L.InterpGroup M (K.comap S.rightHom)} {DK' : L.InterpGroup M (K'.comap S.rightHom)}
  {Y : Type*} [Finite Y] {j : Y → E}

omit [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered]
  [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M] in
theorem mul_mul_eq_iff {G : Type*} [Group G] {a₀ b₀ a₁ b₁ y y' : G}
    (h : a₀ * y * b₀ = a₁ * y' * b₁) (a b a' b' : G) :
    (a' * (a₁⁻¹ * a₀))⁻¹ * a = y * (b₀ * b₁⁻¹ * b' * b⁻¹) * y⁻¹ ↔ a * y * b = a' * y' * b' := by
  have h₁ : y' = a₁⁻¹ * (a₀ * y * b₀) * b₁⁻¹ := by
    rw [h]
    group
  rw [h₁]
  constructor
  · intro h₂
    have h₃ : a = a' * (a₁⁻¹ * a₀) * (y * (b₀ * b₁⁻¹ * b' * b⁻¹) * y⁻¹) := by
      rw [← h₂]
      group
    rw [h₃]
    group
  · intro h₂
    have h₃ : a = a' * (a₁⁻¹ * (a₀ * y * b₀) * b₁⁻¹) * b' * b⁻¹ * y⁻¹ := by
      rw [← h₂]
      group
    rw [h₃]
    group

/-- It is definable whether the products `a * y * b` and `a' * y' * b'` of elements of the preimages
of `H` and `K` are equal. -/
theorem definableOver_tripleProd_eq (hS : S.inl.range ≤ Subgroup.center E)
    (hDH : IsDefinableHom DH D (S.rightHom.comp (H.comap S.rightHom).subtype))
    (hDK : IsDefinableHom DK D (S.rightHom.comp (K.comap S.rightHom).subtype))
    (hU : ∀ g : Q, ∃ (R : Subgroup Q) (hR : D.IsDefinable (R : Set Q)),
      FiniteIndexDefinable (D.subgroup R hR) ∧ ∀ q, q ∈ R ↔ q ∈ H ∧ g⁻¹ * q * g ∈ K) :
    letI := plots DH; letI := plots DK; letI := PlotSpace.discrete L M Y
    L.DefinableOver (univ : Set M) fun p : ((H.comap S.rightHom × Y) × K.comap S.rightHom) ×
      ((H.comap S.rightHom × Y) × K.comap S.rightHom) =>
        tripleProd S H K j p.1 = tripleProd S H K j p.2 := by
  let := plots DH
  have := isSort_plots DH
  have := definableMul_plots DH
  let := plots DK
  have := isSort_plots DK
  have := definableMul_plots DK
  let := PlotSpace.discrete L M Y
  -- It is enough to consider fixed elements `y` and `y'`.
  have h₁ (y y' : Y) : L.DefinableOver (univ : Set M) fun p : (H.comap S.rightHom ×
      K.comap S.rightHom) × (H.comap S.rightHom × K.comap S.rightHom) =>
        (p.1.1 * j y * p.1.2 : E) = p.2.1 * j y' * p.2.2 := by
    by_cases h : ∃ p : (H.comap S.rightHom × K.comap S.rightHom) × (H.comap S.rightHom ×
      K.comap S.rightHom), (p.1.1 * j y * p.1.2 : E) = p.2.1 * j y' * p.2.2
    · obtain ⟨⟨⟨a₀, b₀⟩, ⟨a₁, b₁⟩⟩, h⟩ := h
      obtain ⟨R, hR, hRU, hRmem⟩ := hU (S.rightHom (j y))
      have h₂ := definableOver_eq_conj hS hDH hDK (finite_ker_comap_subtype S H)
        (finite_ker_comap_subtype S K) (j y) hRU fun q => by
          rw [hRmem]
          refine and_congr ?_ ?_
          · constructor
            · intro hq
              obtain ⟨e, rfl⟩ := S.rightHom_surjective q
              exact ⟨⟨e, hq⟩, rfl⟩
            · rintro ⟨a, rfl⟩
              exact a.2
          · constructor
            · intro hq
              obtain ⟨e, he⟩ := S.rightHom_surjective ((S.rightHom (j y))⁻¹ * q * S.rightHom (j y))
              refine ⟨⟨e, Subgroup.mem_comap.2 (he ▸ hq)⟩, ?_⟩
              change S.rightHom (j y * e * (j y)⁻¹) = q
              rw [map_mul, map_mul, map_inv, he]
              group
            · rintro ⟨b, rfl⟩
              have hb : S.rightHom (b : E) ∈ K := b.2
              convert hb using 1
              change (S.rightHom (j y))⁻¹ * S.rightHom (j y * b * (j y)⁻¹) * S.rightHom (j y) = _
              rw [map_mul, map_mul, map_inv]
              group
      exact (congrArg _ (funext fun p => propext (mul_mul_eq_iff h _ _ _ _))).mp (h₂.comp
        (g := fun p : (H.comap S.rightHom × K.comap S.rightHom) ×
          (H.comap S.rightHom × K.comap S.rightHom) =>
            ((p.2.1 * (a₁⁻¹ * a₀))⁻¹ * p.1.1, b₀ * b₁⁻¹ * p.2.2 * p.1.2⁻¹)) (by fun_prop))
    · push Not at h
      exact (congrArg _ (funext fun p => propext ⟨False.elim, h p⟩)).mp (.const_prop False)
  have h₂ : L.DefinableOver (univ : Set M) fun p : Y × (Y × ((H.comap S.rightHom ×
      K.comap S.rightHom) × (H.comap S.rightHom × K.comap S.rightHom))) =>
        (p.2.2.1.1 * j p.1 * p.2.2.1.2 : E) = p.2.2.2.1 * j p.2.1 * p.2.2.2.2 :=
    .of_discrete fun y => .of_discrete fun y' => h₁ y y'
  exact h₂.comp (g := fun p : ((H.comap S.rightHom × Y) × K.comap S.rightHom) ×
    ((H.comap S.rightHom × Y) × K.comap S.rightHom) =>
      (p.1.1.2, (p.2.1.2, ((p.1.1.1, p.1.2), (p.2.1.1, p.2.2))))) (by fun_prop)

/-- The projection of the products `a * y * b` to `Q` is definable. -/
theorem definableOver_rightHom_tripleProd
    (hDH : IsDefinableHom DH D (S.rightHom.comp (H.comap S.rightHom).subtype))
    (hDK : IsDefinableHom DK D (S.rightHom.comp (K.comap S.rightHom).subtype)) :
    letI := plots D; letI := plots DH; letI := plots DK; letI := PlotSpace.discrete L M Y
    L.DefinableOver (univ : Set M) fun p : (H.comap S.rightHom × Y) × K.comap S.rightHom =>
      S.rightHom (tripleProd S H K j p) := by
  let := plots D
  have := isSort_plots D
  have := definableMul_plots D
  let := plots DH
  let := plots DK
  let := PlotSpace.discrete L M Y
  have h₁ : L.DefinableOver (univ : Set M) fun a : H.comap S.rightHom => S.rightHom a :=
    isDefinableHom_iff_plots.1 hDH
  have h₂ : L.DefinableOver (univ : Set M) fun a : K.comap S.rightHom => S.rightHom a :=
    isDefinableHom_iff_plots.1 hDK
  have h₃ : L.DefinableOver (univ : Set M) fun y : Y => S.rightHom (j y) := .discrete_map _
  simp only [tripleProd, map_mul]
  exact .mul_group (.mul_group (h₁.comp (.comp .fst .fst)) (h₃.comp (.comp .snd .fst)))
    (h₂.comp .snd)

/-- Let `W` be contained in the union of the double cosets of `H` and `K ∩ K'` that are given by
the elements `y`. Then it is definable over `W` whether a product `a * y * b` with `b` in the
preimage of `K` is equal to a product `a' * y' * b'` with `b'` in the preimage of `K'`. -/
theorem definableOver_tripleProd_eq' [Nonempty M] [Nonempty Y]
    (hS : S.inl.range ≤ Subgroup.center E)
    (hDH : IsDefinableHom DH D (S.rightHom.comp (H.comap S.rightHom).subtype))
    (hDK : IsDefinableHom DK D (S.rightHom.comp (K.comap S.rightHom).subtype))
    (hDK' : IsDefinableHom DK' D (S.rightHom.comp (K'.comap S.rightHom).subtype))
    (hU : ∀ g : Q, ∃ (R : Subgroup Q) (hR : D.IsDefinable (R : Set Q)),
      FiniteIndexDefinable (D.subgroup R hR) ∧ ∀ q, q ∈ R ↔ q ∈ H ∧ g⁻¹ * q * g ∈ K)
    (hU' : ∀ g : Q, ∃ (R : Subgroup Q) (hR : D.IsDefinable (R : Set Q)),
      FiniteIndexDefinable (D.subgroup R hR) ∧ ∀ q, q ∈ R ↔ q ∈ H ∧ g⁻¹ * q * g ∈ K')
    {hKK' : D.IsDefinable ((K ⊓ K' : Subgroup Q) : Set Q)}
    (hUKK' : FiniteIndexDefinable (D.subgroup (K ⊓ K') hKK')) {W : Set Q} (hW : D.IsDefinable W)
    (hWmem : ∀ q ∈ W, ∃ h ∈ H, ∃ y : Y, ∃ b ∈ K ⊓ K', q = h * S.rightHom (j y) * b) :
    letI := plots DH; letI := plots DK; letI := plots DK'; letI := PlotSpace.discrete L M Y
    L.DefinableOver (univ : Set M) fun p : ((H.comap S.rightHom × Y) × K.comap S.rightHom) ×
      ((H.comap S.rightHom × Y) × K'.comap S.rightHom) =>
        S.rightHom (tripleProd S H K j p.1) ∈ W ∧
          tripleProd S H K j p.1 = tripleProd S H K' j p.2 := by
  have : Infinite M := NoMaxOrder.infinite
  have h₁ := definableOver_tripleProd_eq (j := j) hS hDH hDK hU
  have h₂ := definableOver_tripleProd_eq (j := j) hS hDH hDK' hU'
  have h₃ := definableOver_rightHom_tripleProd (j := j) hDH hDK
  have h₄ := definableOver_eq_conj hS hDK hDK' (finite_ker_comap_subtype S K)
    (finite_ker_comap_subtype S K') 1 hUKK' fun q => by
      obtain ⟨e, rfl⟩ := S.rightHom_surjective q
      constructor
      · rintro ⟨hq, hq'⟩
        refine ⟨⟨⟨e, hq⟩, rfl⟩, ⟨e, hq'⟩, ?_⟩
        change S.rightHom (1 * e * 1⁻¹) = _
        rw [one_mul, inv_one, mul_one]
      · rintro ⟨⟨a, ha⟩, b, hb⟩
        have hb : S.rightHom (1 * (b : E) * 1⁻¹) = S.rightHom e := hb
        rw [one_mul, inv_one, mul_one] at hb
        exact ⟨ha ▸ a.2, hb ▸ b.2⟩
  let := plots D
  let := plots DH
  have := isSort_plots DH
  let := plots DK
  have := isSort_plots DK
  let := plots DK'
  have := isSort_plots DK'
  let := PlotSpace.discrete L M Y
  have := isSort_discrete L M Y
  have hW' : L.DefinableOver (univ : Set M) fun q => q ∈ W := isDefinable_iff_plots.1 hW
  have h₅ : L.DefinableOver (univ : Set M) fun p : ((H.comap S.rightHom × Y) ×
      K.comap S.rightHom) × ((H.comap S.rightHom × Y) × K'.comap S.rightHom) =>
        ∃ r : ((H.comap S.rightHom × Y) × K.comap S.rightHom) × K'.comap S.rightHom,
          (r.1.2 : E) = 1 * r.2 * 1⁻¹ ∧ S.rightHom (tripleProd S H K j p.1) ∈ W ∧
            tripleProd S H K j p.1 = tripleProd S H K j r.1 ∧
              tripleProd S H K' j (r.1.1, r.2) = tripleProd S H K' j p.2 :=
    .exists_sort (.and (h₄.comp (.prodMk (.comp .snd (.comp .fst .snd)) (.comp .snd .snd)))
      (.and (hW'.comp (h₃.comp (.comp .fst .fst))) (.and
        (h₁.comp (.prodMk (.comp .fst .fst) (.comp .fst .snd)))
        (h₂.comp (.prodMk (.prodMk (.comp .fst (.comp .fst .snd)) (.comp .snd .snd))
          (.comp .snd .fst))))))
  refine (congrArg _ (funext fun p => propext ?_)).mp h₅
  constructor
  · rintro ⟨r, hr, hpW, h₆, h₇⟩
    refine ⟨hpW, h₆.trans (.trans ?_ h₇)⟩
    simp only [tripleProd]
    rw [hr, one_mul, inv_one, mul_one]
  · rintro ⟨hpW, h₆⟩
    obtain ⟨h, hh, y, b₀, ⟨hb, hb'⟩, h₇⟩ := hWmem _ hpW
    obtain ⟨b, rfl⟩ := S.rightHom_surjective b₀
    have ha : tripleProd S H K j p.1 * b⁻¹ * (j y)⁻¹ ∈ H.comap S.rightHom := by
      rw [Subgroup.mem_comap, map_mul, map_mul, h₇, map_inv, map_inv, mul_inv_cancel_right,
        mul_inv_cancel_right]
      exact hh
    have h₈ : tripleProd S H K j p.1 * b⁻¹ * (j y)⁻¹ * j y * b = tripleProd S H K j p.1 := by
      group
    refine ⟨(((⟨_, ha⟩, y), ⟨b, hb⟩), ⟨b, hb'⟩), ?_, hpW, h₈.symm, h₈.trans h₆⟩
    rw [one_mul, inv_one, mul_one]

end P0109.General
