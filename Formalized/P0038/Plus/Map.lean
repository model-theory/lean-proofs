module

public import Formalized.P0038.Plus.Basic

/-!
# The construction `Q ↦ Q⁺` on homomorphisms

Let `φ : Q → Q'` be an injective homomorphism such that the closure operator of `Q'` extends the one
of `Q`: if `x` is outside of the closure of the finite set `A` in `Q`, then `φ x` is outside of the
closure of `φ A` in `Q'` (`P0038.ClosureEmb`). The other direction holds for every injective
homomorphism. Then `φ` maps triples to triples, and it induces a homomorphism from `Q⁺` to `Q'⁺`
with `q_u ↦ φ(q)_{φ(u)}` (`P0038.Plus.map`).
-/

@[expose] public section

universe u

namespace P0038

variable {Q Q' Q'' : Type u} [Group Q] [Group Q'] [Group Q'']

/-- The homomorphism `φ : Q → Q'` is injective, and the closure operator of `Q'` extends the one of
`Q`. -/
structure ClosureEmb (φ : Q →* Q') : Prop where
  injective : Function.Injective φ
  notMem : ∀ A : Set Q, A.Finite → ∀ x ∉ hughesClosure A, φ x ∉ hughesClosure (φ '' A)

theorem ClosureEmb.id : ClosureEmb (MonoidHom.id Q) where
  injective := Function.injective_id
  notMem A _ x hx := by simpa using hx

theorem ClosureEmb.comp {ψ : Q' →* Q''} {φ : Q →* Q'} (hψ : ClosureEmb ψ) (hφ : ClosureEmb φ) :
    ClosureEmb (ψ.comp φ) where
  injective := hψ.injective.comp hφ.injective
  notMem A hA x hx := by
    have h := hψ.notMem _ (hA.image φ) _ (hφ.notMem A hA x hx)
    rwa [← Set.image_comp] at h

/-- Isomorphisms preserve the closure operator. -/
theorem ClosureEmb.of_mulEquiv (σ : Q ≃* Q') : ClosureEmb (σ : Q →* Q') where
  injective := σ.injective
  notMem _ _ _ hx h := hx ((mem_hughesClosure_map_iff σ).1 h)

/-- The image of a triple. -/
@[simps] def Triple.map (φ : Q →* Q') (hφ : ClosureEmb φ) (l : Triple Q) : Triple Q' where
  A := φ '' l.A
  x := φ l.x
  y := φ l.y
  finite := l.finite.image φ
  hx := hφ.notMem _ l.finite _ l.hx
  hy := hφ.notMem _ l.finite _ l.hy

theorem Triple.map_injective {φ : Q →* Q'} (hφ : ClosureEmb φ) :
    Function.Injective (Triple.map φ hφ) := fun l l' h => by
  have h' := Triple.ext_iff.1 h
  exact Triple.ext (hφ.injective.image_injective h'.1) (hφ.injective h'.2.1)
    (hφ.injective h'.2.2)

theorem Triple.map_id : Triple.map (MonoidHom.id Q) .id = id := funext fun l => by
  ext <;> simp

theorem Triple.map_map {ψ : Q' →* Q''} {φ : Q →* Q'} (hψ : ClosureEmb ψ) (hφ : ClosureEmb φ)
    (l : Triple Q) :
    Triple.map ψ hψ (Triple.map φ hφ l) = Triple.map (ψ.comp φ) (hψ.comp hφ) l := by
  ext <;> simp

theorem Triple.map_congr {φ φ' : Q →* Q'} (hφ : ClosureEmb φ) (h : φ = φ') (l : Triple Q) :
    Triple.map φ hφ l = Triple.map φ' (h ▸ hφ) l := by subst h; rfl

/-- A triple in `Q'` whose elements are in the image of `φ` is the image of a triple in `Q`. -/
theorem Triple.exists_map_eq {φ : Q →* Q'} (hφ : ClosureEmb φ) (l : Triple Q')
    (hA : l.A ⊆ Set.range φ) (hx : l.x ∈ Set.range φ) (hy : l.y ∈ Set.range φ) :
    ∃ l₀ : Triple Q, Triple.map φ hφ l₀ = l := by
  obtain ⟨⟨x, hx⟩, y, hy⟩ := hx, hy
  have h : φ '' (φ ⁻¹' l.A) = l.A := Set.image_preimage_eq_of_subset hA
  refine ⟨⟨φ ⁻¹' l.A, x, y, l.finite.preimage hφ.injective.injOn, fun h' => ?_, fun h' => ?_⟩, ?_⟩
  · have h₁ := mem_hughesClosure_map hφ.injective h'
    rw [h, hx] at h₁
    exact l.hx h₁
  · have h₁ := mem_hughesClosure_map hφ.injective h'
    rw [h, hy] at h₁
    exact l.hy h₁
  · exact Triple.ext h hx hy

namespace Plus

/-- The homomorphism from `Q⁺` to `Q'⁺` with `q_u ↦ φ(q)_{φ(u)}`. -/
def map (φ : Q →* Q') (hφ : ClosureEmb φ) : Plus Q →* Plus Q' :=
  lift (fun u => (copy (FreeGroup.map (Triple.map φ hφ) u)).comp φ)
    (fun u l f hf => by
      change copy _ (φ f) = copy _ (φ f)
      rw [_root_.map_mul, FreeGroup.map.of]
      exact copy_of_mem_closure _ (Triple.map φ hφ l) (mem_hughesClosure_map hφ.injective hf))
    (fun u l => by
      change copy _ (φ l.y) = copy _ (φ l.x)
      rw [_root_.map_mul, FreeGroup.map.of]
      exact copy_y _ (Triple.map φ hφ l))

@[simp] theorem map_copy (φ : Q →* Q') (hφ : ClosureEmb φ) (u : FreeGroup (Triple Q)) (q : Q) :
    map φ hφ (copy u q) = copy (FreeGroup.map (Triple.map φ hφ) u) (φ q) := lift_copy _ _ _ u q

theorem map_id : map (MonoidHom.id Q) .id = MonoidHom.id _ := hom_ext fun u q => by
  rw [map_copy, Triple.map_id, FreeGroup.map.id]
  rfl

theorem map_map {ψ : Q' →* Q''} {φ : Q →* Q'} (hψ : ClosureEmb ψ) (hφ : ClosureEmb φ)
    (p : Plus Q) : map ψ hψ (map φ hφ p) = map (ψ.comp φ) (hψ.comp hφ) p := by
  refine DFunLike.congr_fun (f := (map ψ hψ).comp (map φ hφ)) (hom_ext fun u q => ?_) p
  rw [MonoidHom.comp_apply, map_copy, map_copy, map_copy, FreeGroup.map.comp]
  refine congrArg (fun g => copy (FreeGroup.map g u) _) (funext fun l => ?_)
  exact Triple.map_map hψ hφ l

theorem map_congr {φ φ' : Q →* Q'} (hφ : ClosureEmb φ) (h : φ = φ') (p : Plus Q) :
    map φ hφ p = map φ' (h ▸ hφ) p := by subst h; rfl

/-- The isomorphism from `Q⁺` to `Q'⁺` that belongs to an isomorphism from `Q` to `Q'`. -/
def mapEquiv (σ : Q ≃* Q') : Plus Q ≃* Plus Q' :=
  MonoidHom.toMulEquiv (map (σ : Q →* Q') (.of_mulEquiv σ))
    (map (σ.symm : Q' →* Q) (.of_mulEquiv σ.symm))
    (MonoidHom.ext fun p => by
      rw [MonoidHom.comp_apply, map_map, map_congr _ (σ.toMonoidHom_symm_comp_toMonoidHom), map_id])
    (MonoidHom.ext fun p => by
      rw [MonoidHom.comp_apply, map_map, map_congr _ (σ.toMonoidHom_comp_toMonoidHom_symm), map_id])

/-- The isomorphism `P0038.Plus.mapEquiv` extends `σ`. -/
theorem mapEquiv_copy_one (σ : Q ≃* Q') (q : Q) : mapEquiv σ (copy 1 q) = copy 1 (σ q) := by
  change map (σ : Q →* Q') _ (copy 1 q) = _
  rw [map_copy, _root_.map_one]
  rfl

end Plus

end P0038
