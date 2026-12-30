module

public import Formalized.P0038.Amalgam.Class
public import Formalized.P0038.Amalgam.Fixed
public import Mathlib.Algebra.CharP.Algebra

/-!
# The construction of steps for amalgamated products

Let `K` be the amalgamated product of `G₁` and `G₂` over `U`, let `F` be a frame of the class
`P0038.AmalgamFrame`, and `N` a bimodule. To construct a step of `F` for the finitely supported
sequences in `N` we take a tensor field `Q'` of this bimodule with its action of `K`, and steps of
the two restrictions of `F` with the ring of coefficients `Q'`. The restrictions of these two steps
to `U` are equivalent. The new ambient division ring is a coproduct field of the two ambient
division rings over the common part that belongs to `U`.

* `P0038.AmalgamFrame.of_isCoproductField`: a criterion for the class.
* `P0038.AmalgamData`: all data of this construction.
* `P0038.AmalgamFrame.exists_data`: the data exist.
* `P0038.AmalgamData.frame`: the new frame.
* `P0038.AmalgamData.equiv₁`, `P0038.AmalgamData.equiv₂`: its restrictions to the two factors are
  equivalent to the given steps.
* `P0038.AmalgamData.amalgamFrame`: the new frame belongs to the class.
-/

@[expose] public section

namespace P0038

variable {U G₁ G₂ K : Type} [Group U] [Group G₁] [Group G₂] [Group K]

/-- Let the restrictions of a frame for `K` to the two factors be equivalent to good frames in which
`U` is tower-strong, and let the ambient division ring of the frame be a coproduct field of the two
division rings, over the common part that belongs to `U`. Then the frame belongs to the class. -/
theorem AmalgamFrame.of_isCoproductField {φ₁ : U →* G₁} {φ₂ : U →* G₂} {ψ₁ : G₁ →* K}
    {ψ₂ : G₂ →* K} {F : Frame K} {F₁ : Frame G₁} {F₂ : Frame G₂} (e₁ : F₁.Equiv (F.res ψ₁))
    (e₂ : F₂.Equiv (F.res ψ₂)) (h₁ : F₁.Good) (h₂ : F₂.Good) (hφ₁ : F₁.TowerStrong φ₁)
    (hφ₂ : F₂.TowerStrong φ₂) {g : (F₁.res φ₁).gen →+* F₂.gen}
    (hL : IsCoproductField (Subfield.inclusion (F₁.gen_res_le φ₁)) g e₁.ε e₂.ε) :
    AmalgamFrame φ₁ φ₂ ψ₁ ψ₂ F where
  good₁ := e₁.good_iff.1 h₁
  good₂ := e₂.good_iff.1 h₂
  towerStrong₁ := (e₁.towerStrong_iff φ₁).1 hφ₁
  towerStrong₂ := (e₂.towerStrong_iff φ₂).1 hφ₂
  exists_add ω hω := by
    obtain ⟨α, β, hα, hβ, h⟩ := hL.exists_add ω fun x b => by
      refine (F₁.res φ₁).gen_induction (S := (commutant ω).comap
        (e₁.ε.comp (Subfield.inclusion (F₁.gen_res_le φ₁)))) (fun q b => ?_) (fun u b => ?_) x b
      · have h : e₁.ε (F₁.genι q) = F.ι (e₁.e q) := e₁.ε_ι q
        change ω (e₁.ε (F₁.genι q) * b) = e₁.ε (F₁.genι q) * ω b
        rw [h]
        exact hω.map_q (e₁.e q) b
      · have h : e₁.ε (F₁.genγ (φ₁ u)) = F.γ (ψ₁ (φ₁ u)) := e₁.ε_γ (φ₁ u)
        change ω (e₁.ε (F₁.genγ (φ₁ u)) * b) = e₁.ε (F₁.genγ (φ₁ u)) * ω b
        rw [h]
        exact hω.map_g u b
    refine ⟨α, β, ⟨fun q b => ?_, fun g b => ?_⟩, ⟨fun q b => ?_, fun g b => ?_⟩, h⟩
    · have h : F.ι q = e₁.ε (F₁.genι (e₁.e.symm q)) := by
        rw [e₁.ε_ι, e₁.e.apply_symm_apply]
      change α (F.ι q * b) = F.ι q * α b
      rw [h, hα]
    · have h : F.γ (ψ₁ g) = e₁.ε (F₁.genγ g) := (e₁.ε_γ g).symm
      change α (F.γ (ψ₁ g) * b) = F.γ (ψ₁ g) * α b
      rw [h, hα]
    · have h : F.ι q = e₂.ε (F₂.genι (e₂.e.symm q)) := by
        rw [e₂.ε_ι, e₂.e.apply_symm_apply]
      change β (F.ι q * b) = F.ι q * β b
      rw [h, hβ]
    · have h : F.γ (ψ₂ g) = e₂.ε (F₂.genγ g) := (e₂.ε_γ g).symm
      change β (F.γ (ψ₂ g) * b) = F.γ (ψ₂ g) * β b
      rw [h, hβ]

/-- The data for the construction of a step of a frame for an amalgamated product. -/
structure AmalgamData (φ₁ : U →* G₁) (φ₂ : U →* G₂) (ψ₁ : G₁ →* K) (ψ₂ : G₂ →* K) (F : Frame K)
    (N : Bimod F.act) where
  /-- the new coefficients -/
  Q : Type
  [divQ : DivisionRing Q]
  [charQ : CharZero Q]
  /-- the action of the group on the new coefficients -/
  act : K →* RingAut Q
  /-- the old coefficients as new coefficients -/
  κ : F.Q →+* Q
  /-- the elements of the bimodule as new coefficients -/
  t : N.pow.N →+ Q
  isTensorField : IsTensorField κ t
  κ_act : ∀ g q, κ (F.act g q) = act g (κ q)
  t_act : ∀ g n, t (N.pow.g g n) = act g (t n)
  /-- the step for the first factor -/
  D₁ : SideStep F N.pow ψ₁ act κ t
  /-- the step for the second factor -/
  D₂ : SideStep F N.pow ψ₂ act κ t
  star₁ : (D₁.frame.res φ₁).Star
  star₂ : (D₂.frame.res φ₂).Star
  /-- the identification of the common parts -/
  E : (D₁.frame.res φ₁).Equiv (D₂.frame.res φ₂)
  E_e : ∀ q, E.e q = q
  comm : ψ₂.comp φ₂ = ψ₁.comp φ₁
  E_ε : ∀ x, E.ε ((D₁.s.resOf rfl star₁).genε x) = (D₂.s.resOf comm star₂).ε x
  /-- the new ambient division ring -/
  L : Type
  [divL : DivisionRing L]
  /-- the embedding of the first division ring -/
  i : D₁.frame.gen →+* L
  /-- the embedding of the second division ring -/
  j : D₂.frame.gen →+* L
  isCoproductField : IsCoproductField (Subfield.inclusion (D₁.frame.gen_res_le φ₁))
    ((Subfield.inclusion (D₂.frame.gen_res_le φ₂)).comp
      (E.genEquiv : (D₁.frame.res φ₁).gen →+* (D₂.frame.res φ₂).gen)) i j
  /-- the elements of the group as elements of the new ambient division ring -/
  γ : K →* L
  γ₁ : ∀ g, γ (ψ₁ g) = i (D₁.frame.genγ g)
  γ₂ : ∀ g, γ (ψ₂ g) = j (D₂.frame.genγ g)

attribute [instance] AmalgamData.divQ AmalgamData.charQ AmalgamData.divL

variable {φ₁ : U →* G₁} {φ₂ : U →* G₂} {ψ₁ : G₁ →* K} {ψ₂ : G₂ →* K} {F : Frame K}

/-- The data for the construction exist. -/
theorem AmalgamFrame.exists_data (hF : AmalgamFrame φ₁ φ₂ ψ₁ ψ₂ F) (hK : IsAmalgam φ₁ φ₂ ψ₁ ψ₂)
    (h₁ : Function.Injective φ₁) (h₂ : Function.Injective φ₂) (N : Bimod F.act) :
    Nonempty (AmalgamData φ₁ φ₂ ψ₁ ψ₂ F N) := by
  obtain ⟨Q, _, κ, t, h⟩ := exists_isTensorField F.Q N.pow.N
  have : CharZero Q := charZero_of_injective_ringHom κ.injective
  obtain ⟨act, hκ, ht⟩ := exists_act N.pow h
  obtain ⟨D₁⟩ := hF.good₁.exists_sideStep N h hκ ht
  obtain ⟨D₂⟩ := hF.good₂.exists_sideStep N h hκ ht
  have star₁ := (hF.good₁.of_reach D₁.reach).star_res h₁
  have star₂ := (hF.good₂.of_reach D₂.reach).star_res h₂
  obtain ⟨E, hE, hEε⟩ := D₁.exists_equiv D₂ hK.comm star₁ star₂
  have : CharZero D₁.frame.gen := charZero_of_injective_ringHom D₁.frame.genι.injective
  have : CharZero D₂.frame.gen := charZero_of_injective_ringHom D₂.frame.genι.injective
  obtain ⟨L, _, i, j, hL⟩ := exists_isCoproductField
    (Subfield.inclusion (D₁.frame.gen_res_le φ₁))
    ((Subfield.inclusion (D₂.frame.gen_res_le φ₂)).comp
      (E.genEquiv : (D₁.frame.res φ₁).gen →+* (D₂.frame.res φ₂).gen))
  obtain ⟨γ, hγ₁, hγ₂⟩ := hK.exists_lift ((i : D₁.frame.gen →* L).comp D₁.frame.genγ)
    ((j : D₂.frame.gen →* L).comp D₂.frame.genγ) (MonoidHom.ext fun u => by
      refine (hL.comm ((D₁.frame.res φ₁).genγ u)).trans (congrArg j (Subtype.ext ?_))
      exact E.ε_γ u)
  exact ⟨⟨Q, act, κ, t, h, hκ, ht, D₁, D₂, star₁, star₂, E, hE, hK.comm.symm, hEε, L, i, j, hL,
    γ, DFunLike.congr_fun hγ₁, DFunLike.congr_fun hγ₂⟩⟩

namespace AmalgamData

variable {N : Bimod F.act}

/-- The two embeddings agree on the coefficients. -/
theorem i_ι (D : AmalgamData φ₁ φ₂ ψ₁ ψ₂ F N) (q : D.Q) :
    D.i (D.D₁.frame.genι q) = D.j (D.D₂.frame.genι q) := by
  refine (D.isCoproductField.comm ((D.D₁.frame.res φ₁).genι q)).trans
    (congrArg D.j (Subtype.ext ?_))
  refine (D.E.ε_ι q).trans ?_
  rw [D.E_e]
  rfl

theorem conj (D : AmalgamData φ₁ φ₂ ψ₁ ψ₂ F N) (hK : IsAmalgam φ₁ φ₂ ψ₁ ψ₂) (k : K) (q : D.Q) :
    D.γ k * D.i (D.D₁.frame.genι q) = D.i (D.D₁.frame.genι (D.act k q)) * D.γ k := by
  have h : conjSubgroup D.act (D.i.comp D.D₁.frame.genι) D.γ = ⊤ := by
    refine hK.eq_top (fun g q => ?_) fun g q => ?_
    · rw [D.γ₁]
      exact (map_mul D.i _ _).symm.trans ((congrArg D.i (Subtype.ext (D.D₁.conj g q))).trans
        (map_mul D.i _ _))
    · rw [D.γ₂]
      change _ * D.i (D.D₁.frame.genι q) = D.i (D.D₁.frame.genι _) * _
      rw [D.i_ι, D.i_ι]
      exact (map_mul D.j _ _).symm.trans ((congrArg D.j (Subtype.ext (D.D₂.conj g q))).trans
        (map_mul D.j _ _))
  exact (h ▸ Subgroup.mem_top k : k ∈ conjSubgroup D.act (D.i.comp D.D₁.frame.genι) D.γ) q

/-- The new frame. -/
noncomputable abbrev frame (D : AmalgamData φ₁ φ₂ ψ₁ ψ₂ F N) (hK : IsAmalgam φ₁ φ₂ ψ₁ ψ₂) :
    Frame K :=
  ⟨D.Q, D.act, D.L, D.i.comp D.D₁.frame.genι, D.γ, D.conj hK⟩

/-- The restriction of the new frame to the first factor is equivalent to the given step. -/
noncomputable def equiv₁ (D : AmalgamData φ₁ φ₂ ψ₁ ψ₂ F N) (hK : IsAmalgam φ₁ φ₂ ψ₁ ψ₂) :
    D.D₁.frame.Equiv ((D.frame hK).res ψ₁) where
  e := RingEquiv.refl D.Q
  ε := D.i
  e_act _ _ := rfl
  ε_ι _ := rfl
  ε_γ g := (D.γ₁ g).symm

/-- The restriction of the new frame to the second factor is equivalent to the given step. -/
noncomputable def equiv₂ (D : AmalgamData φ₁ φ₂ ψ₁ ψ₂ F N) (hK : IsAmalgam φ₁ φ₂ ψ₁ ψ₂) :
    D.D₂.frame.Equiv ((D.frame hK).res ψ₂) where
  e := RingEquiv.refl D.Q
  ε := D.j
  e_act _ _ := rfl
  ε_ι q := (D.i_ι q).symm
  ε_γ g := (D.γ₂ g).symm

/-- The new frame belongs to the class. -/
theorem amalgamFrame (D : AmalgamData φ₁ φ₂ ψ₁ ψ₂ F N) (hF : AmalgamFrame φ₁ φ₂ ψ₁ ψ₂ F)
    (hK : IsAmalgam φ₁ φ₂ ψ₁ ψ₂) : AmalgamFrame φ₁ φ₂ ψ₁ ψ₂ (D.frame hK) :=
  .of_isCoproductField (D.equiv₁ hK) (D.equiv₂ hK) (hF.good₁.of_reach D.D₁.reach)
    (hF.good₂.of_reach D.D₂.reach) (hF.towerStrong₁.of_reach D.D₁.reach)
    (hF.towerStrong₂.of_reach D.D₂.reach) D.isCoproductField

end AmalgamData

end P0038
