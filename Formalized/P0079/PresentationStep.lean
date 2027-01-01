module

public import Mathlib.GroupTheory.NoncommCoprod
public import Formalized.Common.Automorphism
public import Formalized.P0079.PresentationCompanion

/-!
# P0079: one more automorphism

Infinite symplectic spaces over the field with two elements are the nondegenerate spaces with an
action of the trivial group by isometries (`P0079.Presentation.base`). Let `T` be the theory of all
infinite nondegenerate spaces with an action of a group `G` by isometries. An automorphism of a
model of `T` is an isometry that commutes with the action of `G`. So the models of the theory `T_σ`
of all models of `T` with a distinguished automorphism are the infinite nondegenerate spaces with an
action of the group `G × ℤ` by isometries (`P0079.Presentation.step`).

Let `S` be the model companion of `T`. The main result
`P0079.Presentation.isModelCompanion_step_companion` says that the model companion of `T_σ` is also
the model companion of the theory `S_σ` of all models of `S` with a distinguished automorphism. The
reason is that in a model of the model companion of `T_σ` the reduct to the language of `T` is a
model of `S`: the schemes (D) and (O) pass from an action of `G × ℤ` to its restriction to `G`.
-/

@[expose] public noncomputable section

namespace P0079

open FirstOrder Language Structure MonoidAlgebra FormAction Theory

variable {G : Type} [Group G] {L : Language.{0, 0}}

/-! ### The trivial group -/

namespace FormAction

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- A space with an alternating form and the trivial action of the group. -/
def ofForm (G : Type) [Group G] (B : V →ₗ[k] V →ₗ[k] k) (hB : ∀ v, B v v = 0) : FormAction G V where
  B := B
  ρ := Representation.trivial k G V
  alt := hB
  isometry _ _ _ := rfl

end FormAction

/-- The signature of symplectic spaces, without symbols for automorphisms. -/
def Signature.base (G : Type) [Group G] [Subsingleton G] : Signature G sympLanguage where
  zero := zeroFunc
  add := addFunc
  one := oneRel
  Gen := Empty
  aut s := s.elim
  gen s := s.elim
  closure_range_gen := Subsingleton.elim _ _
  function_cases h₀ h₁ _ := by
    rintro _ (_ | _)
    exacts [h₀, h₁]
  relation_cases h := by
    rintro _ ⟨⟩
    exact h

theorem Signature.represents_base_iff [Subsingleton G] {V : Type*} [AddCommGroup V] [Module k V]
    [sympLanguage.Structure V] {F : FormAction G V} :
    (Signature.base G).Represents F ↔ P0079.Represents F.B :=
  ⟨fun h => ⟨h.funMap_zero, h.funMap_add, h.relMap_one⟩,
    fun h => ⟨h.funMap_zero, h.funMap_add, fun s => s.elim, h.relMap_one⟩⟩

/-- **Symplectic spaces** are the nondegenerate spaces with an action of the trivial group. -/
def Presentation.base (G : Type) [Group G] [Subsingleton G] : Presentation G sympLanguage where
  toSignature := .base G
  T := sympTheory
  model_iff := model_sympTheory_iff.trans
    ⟨fun ⟨_, _, B, hB, h₀, h₁, h⟩ =>
        ⟨_, _, .ofForm G B h₀, Signature.represents_base_iff.2 hB, h₁, h⟩,
      fun ⟨_, _, F, hF, h₁, h⟩ => ⟨_, _, F.B, Signature.represents_base_iff.1 hF, F.alt, h₁, h⟩⟩
  exists_represents F :=
    ⟨sympStructure F.B, @Signature.represents_base_iff _ _ _ _ _ _ (_) _ |>.2
      (represents_sympStructure F.B)⟩

/-! ### One more automorphism of a space -/

namespace FormAction

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {F : FormAction G V} {H : FormAction G W}

theorem IsEmbedding.symm {u : V ≃ₗ[k] W} (hu : IsEmbedding F H u) :
    IsEmbedding H F (u.symm : W →ₗ[k] V) where
  injective := u.symm.injective
  map_form v w := by
    simpa using (hu.map_form (u.symm v) (u.symm w)).symm
  map_ρ g v := u.injective <| by
    simpa using (hu.map_ρ g (u.symm v)).symm

/-- The powers of an isometry that commutes with the action of `G` are isometries that commute with
the action of `G`. -/
theorem IsEmbedding.zpow {u : V ≃ₗ[k] V} (hu : IsEmbedding F F u) (n : ℤ) :
    IsEmbedding F F ((u ^ n : V ≃ₗ[k] V) : V →ₗ[k] V) :=
  zpow_induction_left (P := fun a : V ≃ₗ[k] V => IsEmbedding F F (a : V →ₗ[k] V))
    ⟨Function.injective_id, fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ h => hu.comp h)
    (fun _ h => hu.symm.comp h) n

variable (F) in
/-- The action of `G × ℤ` that is given by an action of `G` and an isometry `u` that commutes with
it. -/
def addAut (u : V ≃ₗ[k] V) (hu : IsEmbedding F F u) : FormAction (G × Multiplicative ℤ) V where
  B := F.B
  ρ := MonoidHom.noncommCoprod F.ρ
    (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (zpowersHom _ u))
    fun g n => LinearMap.ext fun v => ((hu.zpow n.toAdd).map_ρ g v).symm
  alt := F.alt
  isometry a v w := (F.isometry a.1 _ _).trans ((hu.zpow a.2.toAdd).map_form v w)

theorem comap_addAut (u : V ≃ₗ[k] V) (hu : IsEmbedding F F u) :
    (F.addAut u hu).comap (MonoidHom.inl G _) = F := by
  have : (F.addAut u hu).ρ.comp (MonoidHom.inl G _) = F.ρ := MonoidHom.ext fun g => by
    change F.ρ g * ((u ^ (0 : ℤ) : V ≃ₗ[k] V) : V →ₗ[k] V) = F.ρ g
    rw [zpow_zero]
    rfl
  obtain ⟨B, ρ, _, _⟩ := F
  simp only [comap, this]
  rfl

theorem addAut_ρ (u : V ≃ₗ[k] V) (hu : IsEmbedding F F u) (v : V) :
    (F.addAut u hu).ρ (1, .ofAdd 1) v = u v := by
  change F.ρ 1 ((u ^ (1 : ℤ)) v) = u v
  rw [map_one, zpow_one, one_apply_eq_self]

/-- In a space with an action of `G × ℤ`, the generator of the second factor is an isometry that
commutes with the action of `G`. -/
theorem isEmbedding_ρ_inr (F : FormAction (G × Multiplicative ℤ) V) (z : Multiplicative ℤ) :
    IsEmbedding (F.comap (MonoidHom.inl G _)) (F.comap (MonoidHom.inl G _)) (F.ρ (1, z)) where
  injective := (F.ρ.apply_bijective _).injective
  map_form v w := F.isometry _ v w
  map_ρ g v := by
    simp only [comap, MonoidHom.comp_apply, MonoidHom.inl_apply, ← mul_apply_eq_comp, ← map_mul,
      Prod.mk_mul_mk, one_mul, mul_one]

end FormAction

/-! ### One more automorphism of a structure -/

namespace Signature

/-- The signature for spaces with an action of `G × ℤ` in the language with one more function
symbol, which stands for the generator of the second factor. -/
def step (𝒮 : Signature G L) : Signature (G × Multiplicative ℤ) L.withAut where
  zero := Sum.inl 𝒮.zero
  add := Sum.inl 𝒮.add
  one := Sum.inl 𝒮.one
  Gen := Option 𝒮.Gen
  aut s := s.elim autSymbol fun s => Sum.inl (𝒮.aut s)
  gen s := s.elim (1, .ofAdd 1) fun s => (𝒮.gen s, 1)
  closure_range_gen := by
    rw [eq_top_iff]
    rintro ⟨g, z⟩ -
    generalize hS : Subgroup.closure (G := G × Multiplicative ℤ) _ = S
    have h₀ : ((1 : G), Multiplicative.ofAdd (1 : ℤ)) ∈ S :=
      hS ▸ Subgroup.subset_closure ⟨none, rfl⟩
    have h₁ : ∀ s, (𝒮.gen s, (1 : Multiplicative ℤ)) ∈ S := fun s =>
      hS ▸ Subgroup.subset_closure ⟨some s, rfl⟩
    have h₂ : ⊤ ≤ S.comap (MonoidHom.inl G (Multiplicative ℤ)) := by
      rw [← 𝒮.closure_range_gen, Subgroup.closure_le]
      exact Set.range_subset_iff.2 h₁
    have h₃ : (g, (1 : Multiplicative ℤ)) ∈ S := h₂ (Subgroup.mem_top g)
    simpa [← ofAdd_zsmul] using S.mul_mem h₃ (S.zpow_mem h₀ z.toAdd)
  function_cases := fun {P} h₀ h₁ h₂ => by
    rintro n (f | f)
    · exact 𝒮.function_cases (P := fun n f => P n (Sum.inl f)) h₀ h₁ (fun s => h₂ (some s)) n f
    · cases f
      exact h₂ none
  relation_cases := fun {P} h => by
    rintro n (r | r)
    · exact 𝒮.relation_cases (P := fun n r => P n (Sum.inl r)) h n r
    · exact r.elim

variable {𝒮 : Signature G L} {V : Type*} [AddCommGroup V] [Module k V] [L.Structure V]

/-- A linear automorphism that is an isometry and commutes with the action of the group is an
automorphism of the structure. -/
theorem Represents.exists_equiv {F : FormAction G V} (hF : 𝒮.Represents F) {u : V ≃ₗ[k] V}
    (hu : F.IsEmbedding F u) : ∃ σ : V ≃[L] V, ∀ v, σ v = u v :=
  ⟨{ u.toEquiv with
      map_fun' := (hF.toEmbedding hF hu).map_fun'
      map_rel' := (hF.toEmbedding hF hu).map_rel' }, fun _ => rfl⟩

/-- An automorphism of the structure is linear and an isometry, and commutes with the action of the
group. -/
theorem Represents.exists_linearEquiv {F : FormAction G V} (hF : 𝒮.Represents F) (σ : V ≃[L] V) :
    ∃ u : V ≃ₗ[k] V, (∀ v, u v = σ v) ∧ F.IsEmbedding F u := by
  obtain ⟨f, hf, hf'⟩ := hF.exists_isEmbedding hF σ.toEmbedding
  exact ⟨.ofBijective f ⟨hf'.injective, hf ▸ σ.surjective⟩, fun v => congrFun hf v, hf'⟩

variable [L.withAut.Structure V] [(LHom.sumInl : L →ᴸ L.withAut).IsExpansionOn V]

theorem represents_step_iff {F : FormAction (G × Multiplicative ℤ) V} :
    𝒮.step.Represents F ↔ 𝒮.Represents (F.comap (MonoidHom.inl G _)) ∧
      ∀ v : V, autFun L v = F.ρ (1, .ofAdd 1) v := by
  have hf : ∀ {n} (f : L.Functions n) (x : Fin n → V),
      funMap (L := L.withAut) (Sum.inl f) x = funMap f x := fun f x =>
    LHom.map_onFunction (LHom.sumInl : L →ᴸ L.withAut) f x
  have hr : ∀ {n} (r : L.Relations n) (x : Fin n → V),
      RelMap (L := L.withAut) (Sum.inl r) x ↔ RelMap r x := fun r x =>
    iff_of_eq (LHom.map_onRelation (LHom.sumInl : L →ᴸ L.withAut) r x)
  constructor
  · intro h
    exact ⟨⟨fun x => (hf _ x).symm.trans (h.funMap_zero x),
      fun x => (hf _ x).symm.trans (h.funMap_add x),
      fun s x => (hf _ x).symm.trans (h.funMap_aut (some s) x),
      fun x => (hr _ x).symm.trans (h.relMap_one x)⟩, fun v => h.funMap_aut none ![v]⟩
  · rintro ⟨h, h'⟩
    refine ⟨fun x => (hf _ x).trans (h.funMap_zero x), fun x => (hf _ x).trans (h.funMap_add x),
      fun s x => ?_, fun x => (hr _ x).trans (h.relMap_one x)⟩
    cases s with
    | none =>
      obtain ⟨v, rfl⟩ : ∃ v, x = ![v] := ⟨x 0, List.ofFn_inj.1 rfl⟩
      exact h' v
    | some s => exact (hf _ x).trans (h.funMap_aut s x)

/-- A space with an action of `G` and an automorphism `σ` of the structure is a space with an action
of `G × ℤ`. -/
theorem Represents.exists_step {F : FormAction G V} (hF : 𝒮.Represents F) (σ : V ≃[L] V)
    (hσ : ∀ v : V, autFun L v = σ v) :
    ∃ F' : FormAction (G × Multiplicative ℤ) V, 𝒮.step.Represents F' ∧
      F'.comap (MonoidHom.inl G _) = F := by
  obtain ⟨u, hu, hu'⟩ := hF.exists_linearEquiv σ
  refine ⟨F.addAut u hu', represents_step_iff.2 ⟨?_, fun v => ?_⟩, comap_addAut u hu'⟩
  · rwa [comap_addAut]
  · rw [addAut_ρ, hσ, hu]

/-- A space with an action of `G × ℤ` is a space with an action of `G` and an automorphism of the
structure. -/
theorem Represents.exists_aut {F : FormAction (G × Multiplicative ℤ) V}
    (hF : 𝒮.step.Represents F) : 𝒮.Represents (F.comap (MonoidHom.inl G _)) ∧
      ∃ σ : V ≃[L] V, ∀ v : V, autFun L v = σ v := by
  obtain ⟨h, h'⟩ := represents_step_iff.1 hF
  obtain ⟨σ, hσ⟩ := h.exists_equiv (u := .ofBijective _ (F.ρ.apply_bijective (1, .ofAdd 1)))
    (F.isEmbedding_ρ_inr _)
  exact ⟨h, σ, fun v => (h' v).trans (hσ v).symm⟩

end Signature

namespace Presentation

/-- **One more automorphism.** If the models of `T` are the infinite nondegenerate spaces with an
action of `G`, then the models of `T_σ` are the infinite nondegenerate spaces with an action of
`G × ℤ`. -/
def step (𝒮 : Presentation G L) : Presentation (G × Multiplicative ℤ) L.withAut where
  toSignature := 𝒮.toSignature.step
  T := 𝒮.T.withAut
  model_iff := fun {M} _ => by
    let _ : L.Structure M := (LHom.sumInl : L →ᴸ L.withAut).reduct M
    rw [Theory.model_withAut_iff, 𝒮.model_iff]
    constructor
    · rintro ⟨⟨_, _, F, hF, h₁, h⟩, σ, hσ⟩
      obtain ⟨F', hF', rfl⟩ := hF.exists_step σ hσ
      exact ⟨_, _, F', hF', h₁, h⟩
    · rintro ⟨_, _, F, hF, h₁, h⟩
      exact ⟨⟨_, _, _, hF.exists_aut.1, h₁, h⟩, hF.exists_aut.2⟩
  exists_represents := fun {V} _ _ F => by
    obtain ⟨_, h⟩ := 𝒮.exists_represents (F.comap (MonoidHom.inl G _))
    obtain ⟨σ, hσ⟩ := h.exists_equiv (u := .ofBijective _ (F.ρ.apply_bijective (1, .ofAdd 1)))
      (F.isEmbedding_ρ_inr _)
    let _ := withAutStructure σ
    have := withAutStructure_isExpansionOn σ
    exact ⟨_, Signature.represents_step_iff.2 ⟨h, hσ⟩⟩

variable (𝒮 : Presentation G L)

/-- The model companion of `T_σ` is also the model companion of `S_σ`, where `S` is the model
companion of `T`. -/
theorem isModelCompanion_step_companion :
    𝒮.step.companion.IsModelCompanion 𝒮.companion.withAut where
  isModelComplete := 𝒮.step.isModelComplete_companion
  exists_embedding_companion M := by
    let _ : L.Structure M := (LHom.sumInl : L →ᴸ L.withAut).reduct M
    obtain ⟨hM, hσ⟩ := Theory.model_withAut_iff.1 M.is_model
    have : M ⊨ 𝒮.step.T := Theory.model_withAut_iff.2 ⟨hM.mono 𝒮.T_subset_companion, hσ⟩
    exact 𝒮.step.isModelCompanion_companion.exists_embedding_companion (.of _ M)
  exists_embedding_original M := by
    let _ : L.Structure M := (LHom.sumInl : L →ᴸ L.withAut).reduct M
    obtain ⟨_, _, F, hF, h₁, h, hD, hO⟩ := model_companion_iff.1 M.is_model
    have : M ⊨ 𝒮.companion := model_companion_iff.2
      ⟨_, _, _, hF.exists_aut.1, h₁, h, hD.comap _, hO.comap _ (MonoidHom.fst G _) fun _ => rfl⟩
    have : M ⊨ 𝒮.companion.withAut := Theory.model_withAut_iff.2 ⟨this, hF.exists_aut.2⟩
    exact ⟨.of _ M, ⟨.refl _ _⟩⟩

end Presentation

end P0079
