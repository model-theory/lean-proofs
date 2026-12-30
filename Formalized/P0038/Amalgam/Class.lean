module

public import Formalized.P0038.Amalgam.Cosets
public import Formalized.P0038.Amalgam.SideStep

/-!
# Frames for an amalgamated product

Let `K` be the amalgamated product of the groups `G₁` and `G₂` over `U`. This file studies the class
of all frames `(Q, L)` for `K` such that the restrictions to `G₁` and `G₂` are good, `U` is
tower-strong in both restrictions, and every additive map `L → L` that is linear for `U` is the sum
of a map that is linear for `G₁` and a map that is linear for `G₂`.

* `P0038.AmalgamFrame`: the class.
* `P0038.AmalgamFrame.exists_add'`, `P0038.AmalgamFrame.exists_add_gen`,
  `P0038.AmalgamFrame.exists_add_of_tf`: the decomposition of additive maps for vector spaces over
  `L`, for the generated division subring, and for modules whose points are separated by the linear
  maps to `L`.
* `P0038.AmalgamFrame.faithful`, `P0038.AmalgamFrame.star`, `P0038.AmalgamFrame.strong₁`,
  `P0038.AmalgamFrame.strong₂`: these frames are faithful, they have the extension property, and
  both factors are strong.
-/

@[expose] public section

namespace P0038

variable {U G₁ G₂ K : Type} [Group U] [Group G₁] [Group G₂] [Group K]

/-- The class of frames for the amalgamated product `K` of `G₁` and `G₂` over `U`: the restrictions
to both factors are good, `U` is tower-strong in both restrictions, and every additive map `L → L`
that is linear for `U` is the sum of a map that is linear for `G₁` and a map that is linear for
`G₂`. -/
structure AmalgamFrame (φ₁ : U →* G₁) (φ₂ : U →* G₂) (ψ₁ : G₁ →* K) (ψ₂ : G₂ →* K) (F : Frame K) :
    Prop where
  good₁ : (F.res ψ₁).Good
  good₂ : (F.res ψ₂).Good
  towerStrong₁ : (F.res ψ₁).TowerStrong φ₁
  towerStrong₂ : (F.res ψ₂).TowerStrong φ₂
  exists_add : ∀ ω : F.L →+ F.L,
    ((F.res (ψ₁.comp φ₁)).space F.L).IsLin ((F.res (ψ₁.comp φ₁)).space F.L) ω →
    ∃ α β : F.L →+ F.L, ((F.res ψ₁).space F.L).IsLin ((F.res ψ₁).space F.L) α ∧
      ((F.res ψ₂).space F.L).IsLin ((F.res ψ₂).space F.L) β ∧ ω = α + β

/-- The unit together with the representatives of the other right cosets of a strong subgroup is
independent. -/
theorem Frame.Strong.indep_rep {F : Frame K} {G : Type} [Group G] {φ : U →* G} {ψ : G →* K}
    {θ : U →* K} (h : ψ.comp φ = θ) (hs : (F.res ψ).Strong φ) (hf : (F.res ψ).Faithful) :
    Indep (F.res θ).gen.subtype
      fun o : Option (OtherCosets φ) => o.elim 1 fun q => F.γ (ψ q.rep) := by
  subst h
  have h := hs.indep hf (x := fun o : Option (OtherCosets φ) => o.elim 1 OtherCosets.rep)
    OtherCosets.mul_ne
  have h1 : (fun o : Option (OtherCosets φ) => o.elim 1 fun q => F.γ (ψ q.rep)) =
      fun o => (F.res ψ).γ (o.elim 1 OtherCosets.rep) := by
    ext o
    cases o with
    | none => exact (F.res ψ).γ.map_one.symm
    | some q => rfl
  rw [h1]
  exact h

namespace AmalgamFrame

variable {φ₁ : U →* G₁} {φ₂ : U →* G₂} {ψ₁ : G₁ →* K} {ψ₂ : G₂ →* K} {F : Frame K}

/-- The roles of the two factors can be exchanged. -/
theorem symm (hF : AmalgamFrame φ₁ φ₂ ψ₁ ψ₂ F) (hK : IsAmalgam φ₁ φ₂ ψ₁ ψ₂) :
    AmalgamFrame φ₂ φ₁ ψ₂ ψ₁ F where
  good₁ := hF.good₂
  good₂ := hF.good₁
  towerStrong₁ := hF.towerStrong₂
  towerStrong₂ := hF.towerStrong₁
  exists_add := by
    rw [← hK.comm]
    intro ω hω
    obtain ⟨α, β, hα, hβ, h⟩ := hF.exists_add ω hω
    exact ⟨β, α, hβ, hα, h.trans (add_comm α β)⟩

/-- The decomposition of additive maps for arbitrary vector spaces over the ambient division
ring. -/
theorem exists_add' (hF : AmalgamFrame φ₁ φ₂ ψ₁ ψ₂ F) {W V : Type} [AddCommGroup W]
    [AddCommGroup V] [Module F.L W] [Module F.L V] {ω : W →+ V}
    (hω : ((F.res (ψ₁.comp φ₁)).space W).IsLin ((F.res (ψ₁.comp φ₁)).space V) ω) :
    ∃ α β : W →+ V, ((F.res ψ₁).space W).IsLin ((F.res ψ₁).space V) α ∧
      ((F.res ψ₂).space W).IsLin ((F.res ψ₂).space V) β ∧ ω = α + β := by
  obtain ⟨I, J, w, π, A, hA, hA₁, hA₂⟩ := exists_assemble F.L W V
  have key (a c) := hF.exists_add ((π c).toAddMonoidHom.comp
    (ω.comp ((smulAddHom F.L W).flip (w a)))) ⟨fun q b => by
      have h := hω.map_q q (b • w a)
      simp only [Frame.space_q] at h
      simp [mul_smul, h], fun g b => by
      have h := hω.map_g g (b • w a)
      simp only [Frame.space_g] at h
      simp only [Frame.space_g, AddMonoidHom.comp_apply, AddMonoidHom.flip_apply,
        smulAddHom_apply, smul_eq_mul, mul_smul, h, LinearMap.toAddMonoidHom_coe, map_smul]⟩
  choose α β hα hβ hαβ using key
  refine ⟨A α, A β, ⟨fun q v => ?_, fun g v => ?_⟩, ⟨fun q v => ?_, fun g v => ?_⟩, ?_⟩
  · simp only [Frame.space_q]
    rw [← hA₁, ← hA₂]
    congr 3
    ext a c b
    exact (hα a c).map_q q b
  · simp only [Frame.space_g]
    rw [← hA₁, ← hA₂]
    congr 3
    ext a c b
    exact (hα a c).map_g g b
  · simp only [Frame.space_q]
    rw [← hA₁, ← hA₂]
    congr 3
    ext a c b
    exact (hβ a c).map_q q b
  · simp only [Frame.space_g]
    rw [← hA₁, ← hA₂]
    congr 3
    ext a c b
    exact (hβ a c).map_g g b
  · exact (hA ω).symm.trans
      ((congrArg A (funext fun a => funext fun c => hαβ a c)).trans (map_add A α β))

/-- The decomposition of additive maps holds for the generated division subring. -/
theorem exists_add_gen (hF : AmalgamFrame φ₁ φ₂ ψ₁ ψ₂ F) (ω : F.gen →+ F.gen)
    (hω : ∀ (x : (F.res (ψ₁.comp φ₁)).gen) (b : F.gen),
      ω (Subfield.inclusion (F.gen_res_le _) x * b) =
        Subfield.inclusion (F.gen_res_le _) x * ω b) :
    ∃ α β : F.gen →+ F.gen,
      (∀ (x : (F.res ψ₁).gen) (b : F.gen), α (Subfield.inclusion (F.gen_res_le _) x * b) =
        Subfield.inclusion (F.gen_res_le _) x * α b) ∧
      (∀ (x : (F.res ψ₂).gen) (b : F.gen), β (Subfield.inclusion (F.gen_res_le _) x * b) =
        Subfield.inclusion (F.gen_res_le _) x * β b) ∧ ω = α + β := by
  obtain ⟨ρ, hρ, hρ'⟩ := exists_retraction F.gen.subtype
  obtain ⟨α, β, hα, hβ, h⟩ := hF.exists_add
    (F.gen.subtype.toAddMonoidHom.comp (ω.comp ρ)) (Frame.isLin_of_gen fun x hx b =>
      congrArg F.gen.subtype ((congrArg ω (hρ ⟨x, F.gen_res_le _ hx⟩ b)).trans
        (hω ⟨x, hx⟩ (ρ b))))
  refine ⟨ρ.comp (α.comp F.gen.subtype.toAddMonoidHom),
    ρ.comp (β.comp F.gen.subtype.toAddMonoidHom), fun x b => ?_, fun x b => ?_, ?_⟩
  · exact (congrArg ρ (Frame.map_smul_of_mem_gen hα x.2 (b : F.L))).trans
      (hρ (Subfield.inclusion (F.gen_res_le _) x) _)
  · exact (congrArg ρ (Frame.map_smul_of_mem_gen hβ x.2 (b : F.L))).trans
      (hρ (Subfield.inclusion (F.gen_res_le _) x) _)
  · ext1 b
    have h1 := congrArg ρ (DFunLike.congr_fun h (b : F.L))
    refine Eq.trans ?_ (h1.trans (map_add ρ _ _))
    exact ((congrArg ω (hρ' b)).symm.trans (hρ' _).symm)

open TwoGroups in
/-- The frames of the class are faithful. -/
theorem faithful (hF : AmalgamFrame φ₁ φ₂ ψ₁ ψ₂ F) (hK : IsAmalgam φ₁ φ₂ ψ₁ ψ₂)
    (h₁ : Function.Injective φ₁) : F.Faithful := by
  classical
  -- the two factors as a family
  let θ : U →* K := ψ₁.comp φ₁
  have hθ : ∀ i, (outMap ψ₁ ψ₂ i).comp (inMap φ₁ φ₂ i) = θ
    | true => rfl
    | false => hK.comm.symm
  have hgood : ∀ i, (F.res (outMap ψ₁ ψ₂ i)).Good
    | true => hF.good₁
    | false => hF.good₂
  have hstrong : ∀ i, (F.res (outMap ψ₁ ψ₂ i)).Strong (inMap φ₁ φ₂ i)
    | true => hF.towerStrong₁ _ .refl
    | false => hF.towerStrong₂ _ .refl
  let z (i : Bool) (q : OtherCosets (inMap φ₁ φ₂ i)) : F.L := F.γ (outMap ψ₁ ψ₂ i q.rep)
  -- the words in the representatives are independent over the division ring that belongs to `U`
  have hwords := indep_words (ι := (F.res θ).gen.subtype)
    (S := fun i => (F.res (outMap ψ₁ ψ₂ i)).gen)
    (fun i e => F.gen_res_le_of_comp_eq (hθ i) e.2)
    (fun ω hω => by
      obtain ⟨α, β, hα, hβ, h⟩ := hF.exists_add ω (Frame.isLin_of_gen fun x hx b => hω ⟨x, hx⟩ b)
      refine ⟨fun i => bif i then α else β, fun i x hx b => ?_, h⟩
      cases i
      · exact Frame.map_smul_of_mem_gen hβ hx b
      · exact Frame.map_smul_of_mem_gen hα hx b)
    (z := z) (fun i q => ((F.res (outMap ψ₁ ψ₂ i)).genγ q.rep).2)
    (fun i => (hstrong i).indep_rep (hθ i) ((hgood i).faithful .refl))
  -- the expressions of the elements of the group
  choose u w hw hk using mem_expressions hθ fun S hS => hK.eq_top (hS true) (hS false)
  refine indep_of_dual fun k₀ => ?_
  obtain ⟨ν, hν, hνw⟩ := hwords.exists_extend (W := (F.res θ).gen)
    fun v => if v.1 = w k₀ then 1 else 0
  obtain ⟨μ, hμ, hμg⟩ := (hF.good₁.faithful .refl).exists_extend (W := F.Q)
    fun g => if g = φ₁ (u k₀) then 1 else 0
  have key (k : K) : ν (F.γ k) = (F.res θ).genγ (u k) * if w k = w k₀ then 1 else 0 := by
    have h : F.γ k = (F.res θ).gen.subtype ((F.res θ).genγ (u k)) • wordVal z (w k) := by
      conv_lhs => rw [hk k, map_mul, map_wordVal]
      rfl
    rw [h, hν, smul_eq_mul]
    exact congrArg _ (hνw ⟨w k, hw k⟩)
  refine ⟨μ.comp ((F.res θ).gen.subtype.toAddMonoidHom.comp ν), fun q x => ?_, ?_,
    fun k hne => ?_⟩
  · have h := hν ((F.res θ).genι q) x
    exact (congrArg (fun y : (F.res θ).gen => μ y) h).trans (hμ q _)
  · refine (congrArg (fun y : (F.res θ).gen => μ y) (key k₀)).trans ?_
    rw [ite_eq_left rfl, mul_one]
    exact (hμg (φ₁ (u k₀))).trans (ite_eq_left rfl)
  · refine (congrArg (fun y : (F.res θ).gen => μ y) (key k)).trans ?_
    by_cases hwk : w k = w k₀
    · rw [ite_eq_left hwk, mul_one]
      refine (hμg (φ₁ (u k))).trans (ite_eq_right fun h => hne ?_)
      rw [hk k, hk k₀, hwk, h₁ h]
    · rw [ite_eq_right hwk, mul_zero]
      exact map_zero μ

/-- An additive map that is linear for `U` on a module whose points are separated by the linear maps
to `L` is the sum of a map that is linear for `G₁` and a map that is linear for `G₂`. -/
theorem exists_add_of_tf (hF : AmalgamFrame φ₁ φ₂ ψ₁ ψ₂ F) {Y V : Type} [AddCommGroup Y]
    [AddCommGroup V] [Module F.L V] {A : SMod F.act Y} (hA : F.TF A) {g : Y →+ V}
    (hg : (A.res (ψ₁.comp φ₁)).IsLin ((F.res (ψ₁.comp φ₁)).space V) g) :
    ∃ g₁ g₂ : Y →+ V, (A.res ψ₁).IsLin ((F.res ψ₁).space V) g₁ ∧
      (A.res ψ₂).IsLin ((F.res ψ₂).space V) g₂ ∧ g = g₁ + g₂ := by
  obtain ⟨W, _, _, f, hf, hfl⟩ := Frame.tf_iff_exists.1 hA
  obtain ⟨k, h, hk, hh, hg'⟩ := (hF.towerStrong₁ _ .refl).exists_add (W := W) (V := V)
    (A := A.res ψ₁) hf (hfl.res ψ₁) hg
  obtain ⟨α, β, hα, hβ, hαβ⟩ := hF.exists_add' hk
  refine ⟨α.comp f + h, β.comp f, (hα.comp (hfl.res ψ₁)).add hh, hβ.comp (hfl.res ψ₂), ?_⟩
  ext y
  rw [hg', hαβ]
  simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply]
  abel

/-- The frames of the class have the extension property. -/
theorem star (hF : AmalgamFrame φ₁ φ₂ ψ₁ ψ₂ F) (hK : IsAmalgam φ₁ φ₂ ψ₁ ψ₂) : F.Star := by
  refine Frame.star_iff_cocycle.2 fun X _ A hA c hc => ?_
  obtain ⟨u₁, hu₁⟩ := hF.good₁.star.exists_coboundary (hA.res ψ₁) (hc.res ψ₁)
  obtain ⟨u₂, hu₂⟩ := hF.good₂.star.exists_coboundary (hA.res ψ₂) (hc.res ψ₂)
  have q₁ (r x) : u₁ (A.q r x) = F.ι r • u₁ x := hu₁.map_q r x
  have q₂ (r x) : u₂ (A.q r x) = F.ι r • u₂ x := hu₂.map_q r x
  have e₁ (a : G₁) (x : X) :
      c (ψ₁ a) x = F.γ (ψ₁ a) • u₁ (A.g (ψ₁ a)⁻¹ x) - u₁ x := by
    rw [← map_inv]
    exact hu₁.eq a x
  have e₂ (a : G₂) (x : X) :
      c (ψ₂ a) x = F.γ (ψ₂ a) • u₂ (A.g (ψ₂ a)⁻¹ x) - u₂ x := by
    rw [← map_inv]
    exact hu₂.eq a x
  have hinv (k : K) (x : X) : A.g k (A.g k⁻¹ x) = x := by
    change (A.g k * A.g k⁻¹) x = x
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  -- the difference of the two solutions is linear for `U`
  have hU : (A.res (ψ₁.comp φ₁)).IsLin ((F.res (ψ₁.comp φ₁)).space F.L) (u₁ - u₂) := by
    have hd (r x) : (u₁ - u₂) (A.q r x) = F.ι r • (u₁ - u₂) x := by
      rw [AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, q₁, q₂, smul_sub]
    refine (F.isCoboundary_coboundary hd).isLin fun a => ?_
    ext x
    have h₂ := e₂ (φ₂ a) x
    rw [show ψ₂ (φ₂ a) = ψ₁ (φ₁ a) from (DFunLike.congr_fun hK.comm a).symm, e₁] at h₂
    refine ((F.isCoboundary_coboundary hd).eq _ x).trans ?_
    rw [AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, smul_sub, MonoidHom.comp_apply,
      sub_sub_sub_comm, h₂, sub_self, AddMonoidHom.zero_apply]
  obtain ⟨g₁, g₂, hg₁, hg₂, hg⟩ := hF.exists_add_of_tf hA hU
  have hu (r x) : (u₁ - g₁) (A.q r x) = F.ι r • (u₁ - g₁) x := by
    have h : g₁ (A.q r x) = F.ι r • g₁ x := hg₁.map_q r x
    rw [AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, q₁, h, smul_sub]
  have hcob := F.isCoboundary_coboundary (A := A) hu
  have hg' : u₁ - g₁ = u₂ + g₂ := by
    rw [sub_eq_iff_eq_add, add_right_comm, add_assoc, ← hg, add_sub_cancel]
  have hZ : (hc.sub hcob.isCocycle).zeros = ⊤ := by
    refine hK.eq_top (fun a => ?_) fun a => ?_
    · refine sub_eq_zero.2 (AddMonoidHom.ext fun x => ?_)
      have h : g₁ (A.g (ψ₁ a) (A.g (ψ₁ a)⁻¹ x)) = F.γ (ψ₁ a) • g₁ (A.g (ψ₁ a)⁻¹ x) :=
        hg₁.map_g a _
      rw [hinv] at h
      rw [e₁, hcob.eq, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, smul_sub, ← h]
      abel
    · refine sub_eq_zero.2 (AddMonoidHom.ext fun x => ?_)
      have h : g₂ (A.g (ψ₂ a) (A.g (ψ₂ a)⁻¹ x)) = F.γ (ψ₂ a) • g₂ (A.g (ψ₂ a)⁻¹ x) :=
        hg₂.map_g a _
      rw [hinv] at h
      rw [e₂, hcob.eq, hg', AddMonoidHom.add_apply, AddMonoidHom.add_apply, smul_add, ← h]
      abel
  refine ⟨u₁ - g₁, hu, fun a x => ?_⟩
  have h := (hc.sub hcob.isCocycle).mem_zeros.1 (hZ ▸ Subgroup.mem_top a)
  exact (sub_eq_zero.1 (DFunLike.congr_fun h x)).trans (hcob.eq a x)

/-- The first factor is strong. -/
theorem strong₁ (hF : AmalgamFrame φ₁ φ₂ ψ₁ ψ₂ F) (hK : IsAmalgam φ₁ φ₂ ψ₁ ψ₂) :
    F.Strong ψ₁ := by
  intro P W _ _ _ A j hj hjl f hf
  have hU : ((A.res ψ₂).res φ₂).IsLin (((F.res ψ₂).res φ₂).space F.L) f := by
    have h : (A.res (ψ₁.comp φ₁)).IsLin ((F.res (ψ₁.comp φ₁)).space F.L) f := hf.res φ₁
    rw [hK.comm] at h
    exact h
  obtain ⟨k, h₂, hk, hh₂, hf₂⟩ := hF.towerStrong₂ _ .refl P W (A.res ψ₂) j hj (hjl.res ψ₂) f hU
  have hk' : ((F.res (ψ₁.comp φ₁)).space W).IsLin ((F.res (ψ₁.comp φ₁)).space F.L) k := by
    rw [hK.comm]
    exact hk
  obtain ⟨k₁, k₂, hk₁, hk₂, hkk⟩ := hF.exists_add' hk'
  have h₁l : (A.res ψ₁).IsLin ((F.res ψ₁).space F.L) (f - k₁.comp j) :=
    hf.sub (hk₁.comp (hjl.res ψ₁))
  have h₂l : (A.res ψ₂).IsLin ((F.res ψ₂).space F.L) (f - k₁.comp j) := by
    have h : f - k₁.comp j = k₂.comp j + h₂ := by
      ext p
      rw [AddMonoidHom.sub_apply, hf₂, hkk]
      simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply]
      abel
    rw [h]
    exact (hk₂.comp (hjl.res ψ₂)).add hh₂
  have htop : A.commSubgroup (F.space F.L) (f - k₁.comp j) = ⊤ :=
    hK.eq_top (fun a x => h₁l.map_g a x) fun a x => h₂l.map_g a x
  exact ⟨k₁, f - k₁.comp j, hk₁, ⟨h₁l.map_q, fun a =>
    (htop ▸ Subgroup.mem_top a : a ∈ A.commSubgroup (F.space F.L) (f - k₁.comp j))⟩,
    fun p => (add_sub_cancel _ _).symm⟩

/-- The second factor is strong. -/
theorem strong₂ (hF : AmalgamFrame φ₁ φ₂ ψ₁ ψ₂ F) (hK : IsAmalgam φ₁ φ₂ ψ₁ ψ₂) : F.Strong ψ₂ :=
  (hF.symm hK).strong₁ hK.symm

end AmalgamFrame

end P0038
