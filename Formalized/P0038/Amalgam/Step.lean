module

public import Formalized.P0038.Amalgam.Data
public import Formalized.P0038.Frame.Tensor

/-!
# Amalgamation of good frames

Let `F` be a frame of the class `P0038.AmalgamFrame` for the amalgamated product `K` of `G₁` and
`G₂` over `U`. The frame that was constructed in `Formalized.P0038.Amalgam.Data` is a step of `F`:
the generated division subring of `F` is a coproduct field of the two division subrings that belong
to `G₁` and `G₂`, and the permutations of the natural numbers give automorphisms that allow us to
embed it in the new ambient division ring.

* `P0038.AmalgamFrame.isCoproductField_gen`: the generated division subring as a coproduct field.
* `P0038.AmalgamData.exists_ringHom`: the embedding.
* `P0038.AmalgamFrame.exists_step`: a frame of the class `P0038.AmalgamFrame` has for every bimodule
  a step for the finitely supported sequences that belongs to the class again.
* `P0038.AmalgamFrame.good`, `P0038.AmalgamFrame.towerStrong_left`,
  `P0038.AmalgamFrame.towerStrong_right`: the frames of the class are good, and both factors are
  tower-strong.
* `P0038.exists_amalgam_pair`: amalgamation of good pairs over a common tower-strong subgroup.
-/

@[expose] public section

namespace P0038

variable {U G₁ G₂ K : Type} [Group U] [Group G₁] [Group G₂] [Group K]
  {φ₁ : U →* G₁} {φ₂ : U →* G₂} {ψ₁ : G₁ →* K} {ψ₂ : G₂ →* K}

variable {F : Frame K}

/-- The generated division subring of a frame of the class is a coproduct field of the two division
subrings that belong to the factors, over the division subring that belongs to `U`. -/
theorem AmalgamFrame.isCoproductField_gen (hF : AmalgamFrame φ₁ φ₂ ψ₁ ψ₂ F)
    (hK : IsAmalgam φ₁ φ₂ ψ₁ ψ₂) :
    IsCoproductField
      (Subfield.inclusion (F.gen_res_le_of_comp_eq (φ := φ₁) (ψ := ψ₁) (θ := ψ₁.comp φ₁) rfl))
      (Subfield.inclusion (F.gen_res_le_of_comp_eq (φ := φ₂) (ψ := ψ₂) (θ := ψ₁.comp φ₁)
        hK.comm.symm))
      (Subfield.inclusion (F.gen_res_le ψ₁)) (Subfield.inclusion (F.gen_res_le ψ₂)) := by
  refine ⟨fun _ => rfl, top_le_iff.1 fun x _ => F.gen_induction (fun q => ?_) (fun k => ?_) x,
    hF.exists_add_gen⟩
  · exact Subfield.subset_closure (Or.inl ⟨(F.res ψ₁).genι q, rfl⟩)
  · have h : fieldSubgroup F.genγ (Subfield.closure
        (Set.range (Subfield.inclusion (F.gen_res_le ψ₁)) ∪
          Set.range (Subfield.inclusion (F.gen_res_le ψ₂)))) = ⊤ :=
      hK.eq_top (fun g => Subfield.subset_closure (Or.inl ⟨(F.res ψ₁).genγ g, rfl⟩))
        fun g => Subfield.subset_closure (Or.inr ⟨(F.res ψ₂).genγ g, rfl⟩)
    exact (h ▸ Subgroup.mem_top k : k ∈ fieldSubgroup F.genγ _)

/-- The homomorphisms of the old division subrings that belong to the factors have a common
extension to the old generated division subring. -/
theorem AmalgamData.exists_ringHom {N : Bimod F.act} (D : AmalgamData φ₁ φ₂ ψ₁ ψ₂ F N)
    (hF : AmalgamFrame φ₁ φ₂ ψ₁ ψ₂ F) (hK : IsAmalgam φ₁ φ₂ ψ₁ ψ₂) :
    ∃ ε : F.gen →+* D.L,
      (∀ x, ε (Subfield.inclusion (F.gen_res_le ψ₁) x) = D.i (D.D₁.s.genε x)) ∧
      ∀ x, ε (Subfield.inclusion (F.gen_res_le ψ₂) x) = D.j (D.D₂.s.genε x) := by
  let r₁ := D.D₁.s.resOf (N := N.pow) (θ := ψ₁.comp φ₁) rfl D.star₁
  let p₀ (σ : Equiv.Perm ℕ) := Step.perm (F := F.res (ψ₁.comp φ₁)) (N := N.res (ψ₁.comp φ₁)) r₁ σ
  let p₁ (σ : Equiv.Perm ℕ) := Step.perm (F := F.res ψ₁) (N := N.res ψ₁) D.D₁.s σ
  let p₂ (σ : Equiv.Perm ℕ) := Step.perm (F := F.res ψ₂) (N := N.res ψ₂) D.D₂.s σ
  have hp₀ σ : p₀ σ = (p₁ σ).res φ₁ := Step.resOf_perm D.D₁.s rfl D.star₁ σ
  refine (hF.isCoproductField_gen hK).exists_ringHom_of_fixed D.isCoproductField
    (ε₀ := r₁.genε) (ε₁ := D.D₁.s.genε) (ε₂ := D.D₂.s.genε) (fun _ => rfl)
    (fun x => Subtype.ext (D.E_ε x).symm) (fun σ => (p₀ σ).genEquiv)
    (fun σ => (p₁ σ).genEquiv) (fun σ => (p₂ σ).genEquiv) (fun σ e => Subtype.ext ?_)
    (fun σ e => Subtype.ext ?_) (fun σ x => Subtype.ext ?_) (fun σ x => Subtype.ext ?_)
    fun e he => ?_
  · exact (DFunLike.congr_fun (congrArg Frame.Equiv.ε (hp₀ σ)) e).symm
  · have h : D.E.trans ((p₂ σ).res φ₂) = (p₀ σ).trans D.E := by
      refine Frame.Equiv.ext_e fun q => ?_
      change (p₂ σ).e (D.E.e q) = D.E.e ((p₀ σ).e q)
      rw [D.E_e, D.E_e, hp₀]
      exact (D.D₁.perm_e_eq D.D₂ σ q).symm
    exact DFunLike.congr_fun (congrArg Frame.Equiv.ε h) e
  · exact Step.perm_ε (F := F.res ψ₁) (N := N.res ψ₁) D.D₁.s σ x
  · exact Step.perm_ε (F := F.res ψ₂) (N := N.res ψ₂) D.D₂.s σ x
  · exact Step.exists_of_fixed (F := F.res (ψ₁.comp φ₁)) (N := N.res (ψ₁.comp φ₁)) r₁
      fun σ => congrArg Subtype.val (he σ)

namespace AmalgamFrame

/-- **Steps of amalgams.** A frame of the class has for every bimodule a step for the finitely
supported sequences in the class. -/
theorem exists_step (hF : AmalgamFrame φ₁ φ₂ ψ₁ ψ₂ F) (hK : IsAmalgam φ₁ φ₂ ψ₁ ψ₂)
    (h₁ : Function.Injective φ₁) (h₂ : Function.Injective φ₂) (N : Bimod F.act) :
    ∃ F' : Frame K, AmalgamFrame φ₁ φ₂ ψ₁ ψ₂ F' ∧ Nonempty (Step F F' N.pow) := by
  obtain ⟨D⟩ := hF.exists_data hK h₁ h₂ N
  have hD := D.amalgamFrame hF hK
  obtain ⟨ε, hε₁, hε₂⟩ := D.exists_ringHom hF hK
  refine ⟨D.frame hK, hD, ⟨D.κ, D.t, ε, hD.star hK, D.isTensorField, D.κ_act, D.t_act,
    fun q => ?_, fun k => ?_⟩⟩
  · refine (hε₁ ((F.res ψ₁).genι q)).trans (congrArg D.i ?_)
    rw [D.D₁.s.genε_ι, D.D₁.s_κ]
  · have h : (ε : F.gen →* D.L).comp F.genγ = D.γ := by
      have h' : MonoidHom.eqLocus ((ε : F.gen →* D.L).comp F.genγ) D.γ = ⊤ := by
        refine hK.eq_top (fun g => ?_) fun g => ?_
        · exact (hε₁ ((F.res ψ₁).genγ g)).trans
            ((congrArg D.i (D.D₁.s.genε_γ g)).trans (D.γ₁ g).symm)
        · exact (hε₂ ((F.res ψ₂).genγ g)).trans
            ((congrArg D.j (D.D₂.s.genε_γ g)).trans (D.γ₂ g).symm)
      exact MonoidHom.ext fun k => (h' ▸ Subgroup.mem_top k :
        k ∈ MonoidHom.eqLocus ((ε : F.gen →* D.L).comp F.genγ) D.γ)
    exact DFunLike.congr_fun h k

/-- The frames of the class are good. -/
theorem good (hF : AmalgamFrame φ₁ φ₂ ψ₁ ψ₂ F) (hK : IsAmalgam φ₁ φ₂ ψ₁ ψ₂)
    (h₁ : Function.Injective φ₁) (h₂ : Function.Injective φ₂) : F.Good :=
  Frame.good_of_class (AmalgamFrame φ₁ φ₂ ψ₁ ψ₂) (fun _ h => h.faithful hK h₁)
    (fun _ h => h.star hK) (fun _ h => h.exists_step hK h₁ h₂) hF

/-- The first factor is tower-strong. -/
theorem towerStrong_left (hF : AmalgamFrame φ₁ φ₂ ψ₁ ψ₂ F) (hK : IsAmalgam φ₁ φ₂ ψ₁ ψ₂)
    (h₁ : Function.Injective φ₁) (h₂ : Function.Injective φ₂) : F.TowerStrong ψ₁ :=
  Frame.towerStrong_of_class (AmalgamFrame φ₁ φ₂ ψ₁ ψ₂) (fun _ h => h.exists_step hK h₁ h₂)
    (fun _ h => h.strong₁ hK) hF

/-- The second factor is tower-strong. -/
theorem towerStrong_right (hF : AmalgamFrame φ₁ φ₂ ψ₁ ψ₂ F) (hK : IsAmalgam φ₁ φ₂ ψ₁ ψ₂)
    (h₁ : Function.Injective φ₁) (h₂ : Function.Injective φ₂) : F.TowerStrong ψ₂ :=
  Frame.towerStrong_of_class (AmalgamFrame φ₁ φ₂ ψ₁ ψ₂) (fun _ h => h.exists_step hK h₁ h₂)
    (fun _ h => h.strong₂ hK) hF

end AmalgamFrame

/-- **Amalgamation of pairs.** Let `D₁` and `D₂` be good pairs for `G₁` and `G₂`, and let `U` be a
common subgroup that is tower-strong in both pairs and for which the restrictions are equivalent.
Then the amalgamated product has a good pair with strong embeddings of both pairs. -/
theorem exists_amalgam_pair (hK : IsAmalgam φ₁ φ₂ ψ₁ ψ₂) (h₁ : Function.Injective φ₁)
    (h₂ : Function.Injective φ₂) {P₁ : Pair G₁} {P₂ : Pair G₂} (hP₁ : P₁.frame.Good)
    (hP₂ : P₂.frame.Good) (hφ₁ : P₁.frame.TowerStrong φ₁) (hφ₂ : P₂.frame.TowerStrong φ₂)
    (E : (P₁.frame.res φ₁).Equiv (P₂.frame.res φ₂)) :
    ∃ (P : Pair K) (e₁ : P₁.StrongEmb P) (e₂ : P₂.StrongEmb P), P.frame.Good ∧ e₁.i = ψ₁ ∧
      e₂.i = ψ₂ := by
  -- the elements of the two division rings as elements of the generated division subrings
  let k₁ : P₁.D →+* P₁.frame.gen := (RingHom.id P₁.D).codRestrict P₁.frame.gen fun x =>
    P₁.gen_frame ▸ Subfield.mem_top x
  let k₂ : P₂.D →+* P₂.frame.gen := (RingHom.id P₂.D).codRestrict P₂.frame.gen fun x =>
    P₂.gen_frame ▸ Subfield.mem_top x
  have : CharZero P₁.frame.gen := charZero_of_injective_ringHom P₁.frame.genι.injective
  have : CharZero P₂.frame.gen := charZero_of_injective_ringHom P₂.frame.genι.injective
  obtain ⟨D, _, i, j, hD⟩ := exists_isCoproductField
    (Subfield.inclusion (P₁.frame.gen_res_le φ₁))
    ((Subfield.inclusion (P₂.frame.gen_res_le φ₂)).comp
      (E.genEquiv : (P₁.frame.res φ₁).gen →+* (P₂.frame.res φ₂).gen))
  have : CharZero D := charZero_of_injective_ringHom i.injective
  obtain ⟨γ, hγ₁, hγ₂⟩ := hK.exists_lift (((i.comp k₁ : P₁.D →+* D) : P₁.D →* D).comp P₁.γ)
    (((j.comp k₂ : P₂.D →+* D) : P₂.D →* D).comp P₂.γ) (MonoidHom.ext fun u =>
      (hD.comm ((P₁.frame.res φ₁).genγ u)).trans (congrArg j (Subtype.ext (E.ε_γ u))))
  replace hγ₁ (g : G₁) : i (k₁ (P₁.γ g)) = γ (ψ₁ g) := (DFunLike.congr_fun hγ₁ g).symm
  replace hγ₂ (g : G₂) : j (k₂ (P₂.γ g)) = γ (ψ₂ g) := (DFunLike.congr_fun hγ₂ g).symm
  have htop : Subfield.closure (Set.range γ) = ⊤ := by
    refine top_le_iff.1 (hD.closure_eq ▸ Subfield.closure_le.2 ?_)
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact P₁.map_mem (i.comp k₁) (S := Subfield.closure (Set.range γ))
        (fun g => Subfield.subset_closure ⟨ψ₁ g, (hγ₁ g).symm⟩) x
    · exact P₂.map_mem (j.comp k₂) (S := Subfield.closure (Set.range γ))
        (fun g => Subfield.subset_closure ⟨ψ₂ g, (hγ₂ g).symm⟩) x
  let P : Pair K := ⟨D, γ, htop⟩
  let e₁ : (P₁.frame.res (MonoidHom.id G₁)).Equiv (P.frame.res ψ₁) := Pair.equivOfRingHom i hγ₁
  let e₂ : (P₂.frame.res (MonoidHom.id G₂)).Equiv (P.frame.res ψ₂) := Pair.equivOfRingHom j hγ₂
  have hP : AmalgamFrame φ₁ φ₂ ψ₁ ψ₂ P.frame := .of_isCoproductField e₁ e₂ hP₁ hP₂ hφ₁ hφ₂ hD
  exact ⟨P, ⟨ψ₁, i.comp k₁, hK.injective₁, hP.towerStrong_left hK h₁ h₂, hγ₁⟩,
    ⟨ψ₂, j.comp k₂, hK.injective₂, hP.towerStrong_right hK h₁ h₂, hγ₂⟩, hP.good hK h₁ h₂, rfl, rfl⟩

end P0038
