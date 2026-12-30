module

public import Formalized.P0038.Amalgam.Basic
public import Formalized.P0038.Frame.Good

/-!
# Steps of restrictions with prescribed coefficients

Let `F` be a frame for the group `K`, and let `ψ : G → K` be a homomorphism for which the
restriction `F.res ψ` is good. For a bimodule `N` we fix a tensor field `Q'` of the finitely
supported sequences in `N`, with its action of `K`. The restriction of `F` to `G` has a step whose
ring of coefficients is `Q'`, with the action of `G` through `ψ`. Such steps are used to construct a
step of the frame `F` itself.

* `P0038.SideStep`: a step of `F.res ψ` with prescribed coefficients.
* `P0038.Frame.Good.exists_sideStep`: the existence.
* `P0038.SideStep.exists_equiv`: two such steps for different groups `G₁` and `G₂` are equivalent
  after restriction to a common subgroup.
* `P0038.SideStep.exists_transition`: the homomorphism of the generated division subrings, if one
  group is mapped to the other.
-/

@[expose] public section

namespace P0038

variable {U G G₁ G₂ K : Type} [Group U] [Group G] [Group G₁] [Group G₂] [Group K]

/-- The division subring that belongs to a subgroup is contained in the one that belongs to a larger
subgroup. -/
theorem Frame.gen_res_le_of_comp_eq (F : Frame K) {φ : U →* G} {ψ : G →* K} {θ : U →* K}
    (h : ψ.comp φ = θ) : (F.res θ).gen ≤ (F.res ψ).gen := by
  subst h
  exact (F.res ψ).gen_res_le φ

namespace Step

variable {F : Frame K} {ψ : G →* K} {F' : Frame G} {φ : U →* G} {θ : U →* K}

/-- Restriction of the group in a step of a restriction. -/
def resOf {N : Bimod F.act} (s : Step (F.res ψ) F' (N.res ψ)) (hθ : ψ.comp φ = θ)
    (h : (F'.res φ).Star) : Step (F.res θ) (F'.res φ) (N.res θ) where
  κ := s.κ
  t := s.t
  ε := s.ε.comp (Subfield.inclusion (F.gen_res_le_of_comp_eq hθ))
  star := h
  isTensorField := s.isTensorField
  κ_act g q := by subst hθ; exact s.κ_act (φ g) q
  t_act g n := by subst hθ; exact s.t_act (φ g) n
  ε_ι := s.ε_ι
  ε_γ g := by subst hθ; exact s.ε_γ (φ g)

/-- The automorphisms of the restriction of a step are the restrictions of the automorphisms. -/
theorem resOf_perm {N : Bimod F.act} (s : Step (F.res ψ) F' (N.pow.res ψ)) (hθ : ψ.comp φ = θ)
    (h : (F'.res φ).Star) (σ : Equiv.Perm ℕ) :
    Step.perm (F := F.res θ) (N := N.res θ) (resOf (N := N.pow) s hθ h) σ =
      (Step.perm (F := F.res ψ) (N := N.res ψ) s σ).res φ := by
  subst hθ
  exact Step.res_perm (F := F.res ψ) (N := N.res ψ) s σ φ h

end Step

/-- A step of the restriction of the frame `F` along `ψ` with the prescribed coefficients `Q'`: the
action `act'` of the whole group on `Q'` and the maps `κ` and `t` to `Q'` are given. -/
structure SideStep (F : Frame K) (N : Bimod F.act) (ψ : G →* K) {Q' : Type} [DivisionRing Q']
    [CharZero Q'] (act' : K →* RingAut Q') (κ : F.Q →+* Q') (t : N.N →+ Q') where
  /-- the ambient division ring -/
  L : Type
  [divL : DivisionRing L]
  /-- the coefficients as elements of the ambient division ring -/
  ι : Q' →+* L
  /-- the elements of the group as elements of the ambient division ring -/
  γ : G →* L
  conj : ∀ g q, γ g * ι q = ι (act'.comp ψ g q) * γ g
  /-- the step -/
  s : Step (F.res ψ) ⟨Q', act'.comp ψ, L, ι, γ, conj⟩ (N.res ψ)
  s_κ : s.κ = κ
  s_t : s.t = t

attribute [instance] SideStep.divL

variable {F : Frame K} {ψ : G →* K} {Q' : Type} [DivisionRing Q'] [CharZero Q']
  {act' : K →* RingAut Q'} {κ : F.Q →+* Q'}

/-- If the restriction is good, then it has a step with the prescribed coefficients. -/
theorem Frame.Good.exists_sideStep (hF : (F.res ψ).Good) (N : Bimod F.act) {t : N.pow.N →+ Q'}
    (h : IsTensorField κ t) (hκ : ∀ g q, κ (F.act g q) = act' g (κ q))
    (ht : ∀ g n, t (N.pow.g g n) = act' g (t n)) :
    Nonempty (SideStep F N.pow ψ act' κ t) := by
  obtain ⟨F'', ⟨s⟩⟩ := hF.exists_step .refl (N.res ψ)
  obtain ⟨L, _, ι, γ, hc, s', h₁, h₂, -⟩ := s.exists_normal (act' := act'.comp ψ) h
    (fun g => hκ (ψ g)) fun g => ht (ψ g)
  exact ⟨⟨L, ι, γ, hc, s', h₁, h₂⟩⟩

namespace SideStep

/-- The new frame. -/
abbrev frame {N : Bimod F.act} {t : N.N →+ Q'} (D : SideStep F N ψ act' κ t) : Frame G :=
  ⟨Q', act'.comp ψ, D.L, D.ι, D.γ, D.conj⟩

variable {N : Bimod F.act} {t : N.pow.N →+ Q'}

theorem reach (D : SideStep F N.pow ψ act' κ t) : Reach (F.res ψ) D.frame :=
  Reach.refl.tail (N.res ψ) D.s

/-- For two steps with the same prescribed coefficients, the restrictions to a common subgroup are
equivalent, and the equivalence is the identity on the coefficients and on the old division
ring. -/
theorem exists_equiv {ψ₁ : G₁ →* K} {ψ₂ : G₂ →* K} (D₁ : SideStep F N.pow ψ₁ act' κ t)
    (D₂ : SideStep F N.pow ψ₂ act' κ t) {φ₁ : U →* G₁} {φ₂ : U →* G₂}
    (h : ψ₁.comp φ₁ = ψ₂.comp φ₂) (h₁ : (D₁.frame.res φ₁).Star) (h₂ : (D₂.frame.res φ₂).Star) :
    ∃ E : (D₁.frame.res φ₁).Equiv (D₂.frame.res φ₂), (∀ q, E.e q = q) ∧
      ∀ x, E.ε ((D₁.s.resOf rfl h₁).genε x) = (D₂.s.resOf h.symm h₂).ε x := by
  obtain ⟨E, hκ, ht, hε⟩ := (D₁.s.resOf rfl h₁).exists_equiv (D₂.s.resOf h.symm h₂)
  have hκ' (q : F.Q) : D₂.s.κ q = D₁.s.κ q := by rw [D₁.s_κ, D₂.s_κ]
  have ht' (n : N.pow.N) : D₂.s.t n = D₁.s.t n := by rw [D₁.s_t, D₂.s_t]
  exact ⟨E, fun q => DFunLike.congr_fun (D₁.s.isTensorField.ringHom_ext (φ := (E.e : Q' →+* Q'))
    (φ' := RingHom.id Q') (fun q => (hκ q).trans (hκ' q)) fun n => (ht n).trans (ht' n)) q, hε⟩

/-- If one group is mapped to the other, then the generated division subring of the first step is
mapped to the one of the second step. -/
theorem exists_transition {ψ₁ : G₁ →* K} {ψ₂ : G₂ →* K} (D₁ : SideStep F N.pow ψ₁ act' κ t)
    (D₂ : SideStep F N.pow ψ₂ act' κ t) {φ : G₁ →* G₂} (h : ψ₂.comp φ = ψ₁)
    (h₁ : D₁.frame.Star) (h₂ : (D₂.frame.res φ).Star) :
    ∃ k : D₁.frame.gen →+* D₂.frame.gen, (∀ q, k (D₁.frame.genι q) = D₂.frame.genι q) ∧
      ∀ g, k (D₁.frame.genγ g) = D₂.frame.genγ (φ g) := by
  obtain ⟨E, hE, -⟩ := D₁.exists_equiv D₂ (φ₁ := MonoidHom.id G₁) (φ₂ := φ) h.symm h₁ h₂
  refine ⟨(Subfield.inclusion (D₂.frame.gen_res_le φ)).comp
    (E.genEquiv : (D₁.frame.res (MonoidHom.id G₁)).gen →+* (D₂.frame.res φ).gen),
    fun q => Subtype.ext ?_, fun g => Subtype.ext (E.ε_γ g)⟩
  refine (E.ε_ι q).trans ?_
  rw [hE]
  rfl

/-- The automorphisms of the coefficients that belong to the permutations of the natural numbers are
the same for all steps with the same prescribed coefficients. -/
theorem perm_e_eq {ψ₁ : G₁ →* K} {ψ₂ : G₂ →* K} (D₁ : SideStep F N.pow ψ₁ act' κ t)
    (D₂ : SideStep F N.pow ψ₂ act' κ t) (σ : Equiv.Perm ℕ) (q : Q') :
    (Step.perm (F := F.res ψ₁) (N := N.res ψ₁) D₁.s σ).e q =
      (Step.perm (F := F.res ψ₂) (N := N.res ψ₂) D₂.s σ).e q := by
  have hκ₁ := D₁.s.perm_κ (F := F.res ψ₁) (N := N.res ψ₁) σ
  have hκ₂ := D₂.s.perm_κ (F := F.res ψ₂) (N := N.res ψ₂) σ
  have ht₁ := D₁.s.perm_t (F := F.res ψ₁) (N := N.res ψ₁) σ
  have ht₂ := D₂.s.perm_t (F := F.res ψ₂) (N := N.res ψ₂) σ
  have h := D₁.s.isTensorField
  rw [D₁.s_κ] at hκ₁ h
  rw [D₂.s_κ] at hκ₂
  rw [D₁.s_t] at ht₁ h
  rw [D₂.s_t] at ht₂
  exact DFunLike.congr_fun (h.ringHom_ext
    (φ := ((Step.perm (F := F.res ψ₁) (N := N.res ψ₁) D₁.s σ).e : Q' →+* Q'))
    (φ' := ((Step.perm (F := F.res ψ₂) (N := N.res ψ₂) D₂.s σ).e : Q' →+* Q'))
    (fun q => (hκ₁ q).trans (hκ₂ q).symm) fun n => (ht₁ n).trans (ht₂ n).symm) q

end SideStep

end P0038
