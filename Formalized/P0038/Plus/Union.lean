module

public import Formalized.P0038.Plus.Stages

/-!
# The union `G(S)` of the groups `Q_n(S)`

* `P0038.GGroup.of_injective`: the homomorphisms from `Q_n(S)` to `G(S)` are injective.
* `P0038.GGroup.lift`: homomorphisms from `G(S)` to a group are given by compatible homomorphisms
  from the groups `Q_n(S)`.
* `P0038.gFunctor`: the functor `S ↦ G(S)`.
* `P0038.GGroup.exists_mulEquiv_extend`: every automorphism of `Q_n(S)` extends to an automorphism
  of `G(S)`.
* `P0038.GGroup.exists_mulEquiv`: **homogeneity**. If `x` and `y` are outside of the closure of the
  finite set `A`, then some automorphism of `G(S)` fixes `A` pointwise and maps `x` to `y`.
-/

@[expose] public section

universe u

open Set

namespace P0038

variable {S T : Type u}

theorem QGroup.succ_injective (n : ℕ) : Function.Injective (QGroup.succ (S := S) n) :=
  Plus.copy_injective _

theorem QGroup.map_injective {m n : ℕ} (h : m ≤ n) :
    Function.Injective (QGroup.map (S := S) h) := by
  induction h with
  | refl => rw [map_self]; exact Function.injective_id
  | step h ih => rw [map_succ h]; exact (succ_injective _).comp ih

theorem QGroup.succ_eq_map (n : ℕ) (q : QGroup S n) : succ n q = map (Nat.le_succ n) q := by
  rw [map_succ le_rfl, map_self]
  rfl

theorem QGroup.map_succ_apply {m n : ℕ} (h : m ≤ n) (h' : m + 1 ≤ n + 1) (q : QGroup S m) :
    map h' (succ m q) = succ n (map h q) := by
  rw [succ_eq_map, succ_eq_map, map_map, map_map]

namespace GGroup

theorem of_map {m n : ℕ} (h : m ≤ n) (q : QGroup S m) : of n (QGroup.map h q) = of m q :=
  (DirectLimit.eq_of_le (f := fun _ _ h => QGroup.map h) ⟨m, q⟩ n h).symm

theorem of_succ (n : ℕ) (q : QGroup S n) : of (n + 1) (QGroup.succ n q) = of n q := by
  rw [QGroup.succ_eq_map, of_map]

theorem of_injective (n : ℕ) : Function.Injective (of (S := S) n) :=
  DirectLimit.mk_injective (fun _ _ h => QGroup.map h) (fun _ _ h => QGroup.map_injective h) n

/-- Every element of `G(S)` comes from some `Q_n(S)`, and we can take `n ≥ m`. -/
theorem exists_of (m : ℕ) (p : GGroup S) : ∃ n, m ≤ n ∧ ∃ q, of n q = p := by
  obtain ⟨n, q, rfl⟩ := DirectLimit.exists_eq_mk (f := fun _ _ h => QGroup.map h) p
  exact ⟨max m n, le_max_left .., QGroup.map (le_max_right ..) q, of_map ..⟩

/-- Finitely many elements of `G(S)` come from the same `Q_n(S)`. -/
theorem exists_of_finite {A : Set (GGroup S)} (hA : A.Finite) :
    ∃ n, A ⊆ range (of (S := S) n) := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact ⟨0, empty_subset _⟩
  | @insert p A _ _ ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨n, hn, q, hq⟩ := exists_of m p
    refine ⟨n, insert_subset ⟨q, hq⟩ (hm.trans ?_)⟩
    rintro _ ⟨r, rfl⟩
    exact ⟨_, of_map hn r⟩

section Lift

variable {M : Type*} [Group M] (φ : ∀ n, QGroup S n →* M)
  (h : ∀ n q, φ (n + 1) (QGroup.succ n q) = φ n q)

include h in
theorem lift_aux {m n : ℕ} (hmn : m ≤ n) (q : QGroup S m) : φ m q = φ n (QGroup.map hmn q) := by
  induction hmn with
  | refl => rw [QGroup.map_self]; rfl
  | step hmn ih => rw [ih, QGroup.map_succ hmn, MonoidHom.comp_apply, h]

/-- The homomorphism from `G(S)` to `M` that belongs to compatible homomorphisms from the groups
`Q_n(S)`. -/
def lift : GGroup S →* M where
  toFun := DirectLimit.lift (fun _ _ h => QGroup.map h) (fun n => φ n)
    fun _ _ hmn q => lift_aux φ h hmn q
  map_one' := by
    refine (congrArg _ (DirectLimit.one_def 0)).trans ?_
    exact map_one (φ 0)
  map_mul' p p' := by
    obtain ⟨n, q, q', rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ (fun _ _ h => QGroup.map h) p p'
    refine (congrArg _ (DirectLimit.mul_def n q q')).trans ?_
    exact map_mul (φ n) q q'

@[simp] theorem lift_of (n : ℕ) (q : QGroup S n) : lift φ h (of n q) = φ n q := rfl

theorem hom_ext {φ ψ : GGroup S →* M} (h : ∀ n q, φ (of n q) = ψ (of n q)) : φ = ψ :=
  MonoidHom.ext fun p => by
    obtain ⟨n, -, q, rfl⟩ := exists_of 0 p
    exact h n q

end Lift

end GGroup

/-! ### Functoriality -/

theorem qFunctor_map_succ [Infinite S] (f : S ↪ T) (n : ℕ) (q : QGroup S n) :
    (qFunctor (n + 1)).map S T f (QGroup.succ n q) =
      QGroup.succ n ((qFunctor n).map S T f q) := by
  refine ((qFunctor n).plusMap_copy f 1 q).trans ?_
  rw [map_one]
  rfl

/-- The functor that maps `S` to `G(S)`. -/
noncomputable def gFunctor : SetFunctor.{u} GGroup where
  map S T _ f := GGroup.lift (fun n => (GGroup.of n).comp ((qFunctor n).map S T f)) fun n q => by
    rw [MonoidHom.comp_apply, qFunctor_map_succ, GGroup.of_succ]; rfl
  map_refl S _ := GGroup.hom_ext fun n q => by
    rw [GGroup.lift_of, MonoidHom.comp_apply, (qFunctor n).map_refl]; rfl
  map_trans f g := GGroup.hom_ext fun n q => by
    rw [MonoidHom.comp_apply, GGroup.lift_of, GGroup.lift_of, MonoidHom.comp_apply,
      GGroup.lift_of, MonoidHom.comp_apply, MonoidHom.comp_apply, (qFunctor n).map_map]
  injective f := by
    refine (injective_iff_map_eq_one _).2 fun p hp => ?_
    obtain ⟨n, -, q, rfl⟩ := GGroup.exists_of 0 p
    rw [GGroup.lift_of, MonoidHom.comp_apply, map_eq_one_iff _ (GGroup.of_injective n),
      map_eq_one_iff _ ((qFunctor n).injective f)] at hp
    rw [hp, map_one]
  exists_supports p := by
    obtain ⟨n, -, q, rfl⟩ := GGroup.exists_of 0 p
    obtain ⟨B, hB, h₁, h₂⟩ := (qFunctor n).exists_supports q
    refine ⟨B, hB, fun T f g hfg => ?_, fun R _ f hf => ?_⟩
    · exact congrArg (GGroup.of n) (h₁ T f g hfg)
    · obtain ⟨r, hr⟩ := h₂ R f hf
      exact ⟨GGroup.of n r, congrArg (GGroup.of n) hr⟩

theorem gFunctor_map_of [Infinite S] (f : S ↪ T) (n : ℕ) (q : QGroup S n) :
    gFunctor.map S T f (GGroup.of n q) = GGroup.of n ((qFunctor n).map S T f q) := rfl

/-! ### Automorphisms -/

namespace GGroup

/-- The automorphism of `Q_{n+k}(S)` that extends the automorphism `σ` of `Q_n(S)`. -/
def extend {n : ℕ} (σ : QGroup S n ≃* QGroup S n) : ∀ k, QGroup S (n + k) ≃* QGroup S (n + k)
  | 0 => σ
  | k + 1 => Plus.mapEquiv (Q := QGroup S (n + k)) (Q' := QGroup S (n + k)) (extend σ k)

theorem extend_succ {n : ℕ} (σ : QGroup S n ≃* QGroup S n) (k : ℕ) (q : QGroup S (n + k)) :
    extend σ (k + 1) (QGroup.succ (n + k) q) = QGroup.succ (n + k) (extend σ k q) :=
  Plus.mapEquiv_copy_one (Q := QGroup S (n + k)) (Q' := QGroup S (n + k)) (extend σ k) q

theorem extend_symm {n : ℕ} (σ : QGroup S n ≃* QGroup S n) :
    ∀ k, extend σ.symm k = (extend σ k).symm
  | 0 => rfl
  | k + 1 => by rw [extend, extend_symm σ k]; rfl

theorem extend_map {n : ℕ} (σ : QGroup S n ≃* QGroup S n) {k l : ℕ} (h : k ≤ l)
    (q : QGroup S (n + k)) : extend σ l (QGroup.map (Nat.add_le_add_left h n) q) =
      QGroup.map (Nat.add_le_add_left h n) (extend σ k q) := by
  induction h with
  | refl => rw [QGroup.map_self]; rfl
  | @step l h ih =>
    rw [QGroup.map_succ (Nat.add_le_add_left h n), MonoidHom.comp_apply, MonoidHom.comp_apply]
    exact (extend_succ σ l _).trans (congrArg _ ih)

/-- The endomorphism of `G(S)` that extends the automorphism `σ` of `Q_n(S)`. -/
noncomputable def extendHom {n : ℕ} (σ : QGroup S n ≃* QGroup S n) : GGroup S →* GGroup S :=
  lift (fun m => (of (n + m)).comp (((extend σ m : QGroup S (n + m) →* _)).comp
    (QGroup.map (Nat.le_add_left m n)))) fun m q => by
      change of (n + (m + 1)) (extend σ (m + 1) _) = of (n + m) (extend σ m _)
      rw [← of_succ (n + m), ← extend_succ]
      exact congrArg (fun x => of (n + (m + 1)) (extend σ (m + 1) x))
        (QGroup.map_succ_apply (Nat.le_add_left m n) _ q)

theorem extendHom_of {n : ℕ} (σ : QGroup S n ≃* QGroup S n) (k : ℕ) (q : QGroup S (n + k)) :
    extendHom σ (of (n + k) q) = of (n + k) (extend σ k q) := by
  change of (n + (n + k)) (extend σ (n + k) _) = _
  have h := extend_map σ (Nat.le_add_left k n) q
  rw [h, of_map]

theorem extendHom_symm {n : ℕ} (σ : QGroup S n ≃* QGroup S n) :
    (extendHom σ.symm).comp (extendHom σ) = MonoidHom.id _ := MonoidHom.ext fun p => by
  obtain ⟨m, hm, q, rfl⟩ := exists_of n p
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [MonoidHom.comp_apply, extendHom_of, extendHom_of, extend_symm, MulEquiv.symm_apply_apply]
  rfl

/-- Every automorphism of `Q_n(S)` extends to an automorphism of `G(S)`. -/
theorem exists_mulEquiv_extend {n : ℕ} (σ : QGroup S n ≃* QGroup S n) :
    ∃ τ : GGroup S ≃* GGroup S, ∀ q, τ (of n q) = of n (σ q) :=
  ⟨MonoidHom.toMulEquiv (extendHom σ) (extendHom σ.symm) (extendHom_symm σ)
    (extendHom_symm σ.symm), extendHom_of σ 0⟩

/-- **Homogeneity** of `G(S)`. If `x` and `y` are outside of the closure of the finite set `A`, then
some automorphism of the group `G(S)` fixes `A` pointwise and maps `x` to `y`. -/
theorem exists_mulEquiv {A : Set (GGroup S)} (hA : A.Finite) {x y : GGroup S}
    (hx : x ∉ hughesClosure A) (hy : y ∉ hughesClosure A) :
    ∃ σ : GGroup S ≃* GGroup S, (∀ a ∈ A, σ a = a) ∧ σ x = y := by
  obtain ⟨n, hn⟩ := exists_of_finite ((hA.insert y).insert x)
  obtain ⟨x, rfl⟩ := hn (mem_insert ..)
  obtain ⟨y, rfl⟩ := hn (mem_insert_of_mem _ (mem_insert ..))
  have hA' : of n '' (of n ⁻¹' A) = A := image_preimage_eq_of_subset fun a ha =>
    hn (mem_insert_of_mem _ (mem_insert_of_mem _ ha))
  have h : ∀ z, of n z ∉ hughesClosure A → z ∉ hughesClosure (of n ⁻¹' A) := fun z hz hz' => by
    have h := mem_hughesClosure_map (of_injective n) hz'
    rw [hA'] at h
    exact hz h
  obtain ⟨σ, hσ, hσ'⟩ := Plus.exists_mulEquiv (hA.preimage (of_injective n).injOn) (h x hx) (h y hy)
  obtain ⟨τ, hτ⟩ := exists_mulEquiv_extend (S := S) (n := n + 1) σ
  have hτ' : ∀ q, τ (of n q) = of (n + 1) (σ (QGroup.succ n q)) := fun q => by
    rw [← of_succ, hτ]
    rfl
  refine ⟨τ, fun a ha => ?_, ?_⟩
  · rw [← hA'] at ha
    obtain ⟨a, ha, rfl⟩ := ha
    rw [hτ']
    exact (congrArg _ (hσ a (subset_hughesClosure _ ha))).trans (of_succ n a)
  · rw [hτ']
    exact (congrArg _ hσ').trans (of_succ n y)

end GGroup

end P0038
