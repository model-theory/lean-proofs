module

public import Formalized.P0109.General.Linear.LieAlgebra
import Mathlib.GroupTheory.Schreier
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.DenselyOrdered

/-!
# The Lie algebra of a group without normal abelian subgroups

Let `S` be a group of points of dimension `n` in a saturated o-minimal expansion of an ordered
field, and let `ρ` be an injective definable representation of `S` by matrices. We suppose that

* an element of `S` with finitely many conjugates is `1`;
* every definable abelian normal subgroup of `S` is trivial.

We show that the tangent space `𝔤` of `ρ` has no nonzero abelian subspace that is invariant under
conjugation with the matrices `ρ g` (`eq_bot_of_invariant`). The main tool is
`definableOver_conj_of_commute`: a criterion for conjugates `h * g * h⁻¹`, `h ∈ H`, to be definable
over the parameters of `g` and of the subgroup `H`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology Cardinal CoordSpace

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {S : Type w} [Group S] {n : ℕ} [PointGroup L K S n]
  {κ : Cardinal.{w}} {N : ℕ} (hK : IsBig L K κ) (hS : ∃ s : S, IsGen L (∅ : Set K) (pt L K s))
  {ρ : S →* Matrix (Fin N) (Fin N) K} {D : Set K} (hD : #D < κ)

omit [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] [L.IsOrdered]
  [L.OrderedStructure K] [L.IsOMinimal K] [DefinableField L K] in
/-- For an injective representation an element of the group is definable over the entries of its
matrix. -/
theorem definableOver_const_of_map (hρ : ∀ i j, L.DefinableOver D fun g => ρ g i j)
    (hinj : Function.Injective ρ) {s : S} (h : ∀ i j, ρ s i j ∈ L.dcl K D) :
    L.DefinableOver D fun _ : K => s := by
  refine definableOver_of_pt_graph ((congrArg _ (funext fun p => propext ?_)).mp
    (.exists_pointGroup (P := fun (p : K × (Fin n → K)) (s' : S) =>
      pt L K s' = p.2 ∧ ∀ i j, ρ s' i j = ρ s i j) (.and (by fun_prop)
        (.forall_finite fun i => .forall_finite fun j => .eq ((hρ i j).comp .snd)
          (.const (h i j))))))
  constructor
  · rintro ⟨s', h₁, h₂⟩
    rwa [hinj (Matrix.ext h₂)] at h₁
  · intro h₁
    exact ⟨s, h₁, fun _ _ => rfl⟩

variable {z₀ : S} {T₀ : (Fin n → K) →ₗ[K] Matrix (Fin N) (Fin N) K}

include hK hD in
/-- The differential of an injective representation is injective. -/
theorem injective_of_hasDiff_repMap (hρ : ∀ i j, L.DefinableOver D fun g => ρ g i j)
    (hinj : Function.Injective ρ) (hz₀ : IsGen L D (pt L K z₀))
    (hT₀ : HasDiff (K := K) (repMap L ρ) T₀ (pt L K z₀)) : Function.Injective T₀ := by
  let f : (Fin n → K) → Fin N × Fin N → K := fun x p => ρ (ofPt L S x) p.1 p.2
  have hf : L.DefinableOver D f := .pi fun p => (hρ p.1 p.2).comp definableOver_ofPt
  obtain ⟨T, hT⟩ := hz₀.exists_hasDiff hK hD hf
  have h₁ : Function.Injective T := by
    refine hz₀.injective_of_hasDiff hK hD hf (crd_pt_subset_iff.2 ?_) hT
    refine definableOver_const_of_map (fun i j => (hρ i j).mono subset_union_left) hinj
      fun i j => ?_
    refine (L.dcl K).le_closure _ (.inr ⟨(i, j), ?_⟩)
    simp [f]
  rw [injective_iff_map_eq_zero]
  intro v hv
  refine h₁ ?_
  rw [map_zero]
  let c : K → Fin n → K := fun t => pt L K z₀ + t • v
  have h₀ : c 0 = pt L K z₀ := by simp [c]
  have hc : HasVel c v := hasVel_line _ v
  have h₂ := hT₀ c v h₀ hc
  rw [hv, hasVel_matrix_iff] at h₂
  refine (hT c v h₀ hc).unique_coord (hasVel_iff_coord.2 fun p => ?_)
  exact h₂ p.1 p.2

include hK hS hD in
/-- Let `H` be a subgroup and `g` an element of `S` that are both definable over `D₁`. Suppose that
every element of the tangent space that commutes with all matrices that are fixed by `H` commutes
with the matrices of `h * g * h⁻¹` for all `h ∈ H`. Then all these conjugates of `g` are definable
over `D₁`. The reason is that the velocities of the curves in `H` commute with the matrices that are
fixed by `H`. So the conjugate `h * g * h⁻¹` does not change if `h` varies in `H`. -/
theorem definableOver_conj_of_commute (hρ : ∀ i j, L.DefinableOver D fun g => ρ g i j)
    (hinj : Function.Injective ρ) (hz₀ : IsGen L D (pt L K z₀))
    (hT₀ : HasDiff (K := K) (repMap L ρ) T₀ (pt L K z₀)) {D₁ : Set K} (hD₁ : #D₁ < κ)
    (hDD₁ : D ⊆ D₁) {H : Subgroup S} (hH : L.DefinableOver D₁ fun s : S => s ∈ H) {g : S}
    (hg : L.DefinableOver D₁ fun _ : K => g)
    (hcomm : ∀ X ∈ tangent ρ z₀ T₀, (∀ Y, (∀ h ∈ H, ρ h * Y * ρ h⁻¹ = Y) → X * Y = Y * X) →
      ∀ h ∈ H, X * ρ (h * g * h⁻¹) = ρ (h * g * h⁻¹) * X) {h : S} (hh : h ∈ H) :
    L.DefinableOver D₁ fun _ : K => h * g * h⁻¹ := by
  have hρ₁ : ∀ i j, L.DefinableOver D₁ fun g => ρ g i j := fun i j => (hρ i j).mono hDD₁
  -- the point of `h` is the value of a definable function at a generic point `u`
  obtain ⟨σ, f, hf, hu, hfu⟩ := exists_param (L := L) D₁ (pt L K h)
  set u : Fin (dim L D₁ (pt L K h)) → K := fun i => coord K (pt L K h) (σ i) with hu_def
  let q : (Fin (dim L D₁ (pt L K h)) → K) → S := fun x => ofPt L S (f x)
  have hq : L.DefinableOver D₁ q := .ofPoint hf
  have hqu : q u = h := by
    change ofPt L S (f u) = h
    rw [hfu, ofPt_pt]
  have hqi : L.DefinableOver D₁ fun x => (q x)⁻¹ := hq.inv_pointGroup
  obtain ⟨T₁, hT₁⟩ := exists_hasDiff_matrix hK hD₁ hu (f := fun x => ρ (q x))
    fun i j => (hρ₁ i j).comp hq
  obtain ⟨T₂, hT₂⟩ := exists_hasDiff_matrix hK hD₁ hu (f := fun x => ρ (q x)⁻¹)
    fun i j => (hρ₁ i j).comp hqi
  let F : (Fin (dim L D₁ (pt L K h)) → K) → Fin N × Fin N → K :=
    fun x p => ρ (q x * g * (q x)⁻¹) p.1 p.2
  have hF : L.DefinableOver D₁ F := .pi fun p => (hρ₁ p.1 p.2).comp
    ((hq.mul_pointGroup (definableOver_const_of_const hg)).mul_pointGroup hqi)
  obtain ⟨T, hT⟩ := hu.exists_hasDiff hK hD₁ hF
  -- the differential of the conjugates is zero
  suffices hzero : T = 0 by
    rw [hzero] at hT
    have h₁ := hu.crd_subset_of_hasDiff_zero hK hD₁ hF hT
    refine definableOver_const_of_map hρ₁ hinj fun i j => h₁ ⟨(i, j), ?_⟩
    simp only [F, coord_pi]
    rw [hqu]
  refine LinearMap.ext fun v => ?_
  let c : K → Fin (dim L D₁ (pt L K h)) → K := fun t => u + t • v
  have h₀ : c 0 = u := by simp [c]
  have hc : HasVel c v := hasVel_line _ v
  have hv₁ := hT₁ c v h₀ hc
  have hv₂ := hT₂ c v h₀ hc
  -- the velocity belongs to the tangent space
  let X : Matrix (Fin N) (Fin N) K := T₁ v * ρ h⁻¹
  have hXh : X * ρ h = T₁ v := by
    change T₁ v * ρ h⁻¹ * ρ h = T₁ v
    rw [mul_assoc, map_inv_mul_map, mul_one]
  have hX : X ∈ tangent ρ z₀ T₀ := by
    have hDu := hK.mk_union_lt hD₁ (hK.mk_crd_lt u)
    obtain ⟨k, hk⟩ := exists_isGen_pt hK hS hDu
    obtain ⟨-, huk⟩ := isGen_prod_iff.1 (isGen_prod_comm.1 (isGen_prod_iff.2 ⟨hu, hk⟩))
    have hhu : L.DefinableOver (D₁ ∪ crd u) fun _ : K => h := by
      have h₁ := hf.crd_subset u
      rw [hfu] at h₁
      exact crd_pt_subset_iff.1 h₁
    have hkh : IsGen L D (pt L K (k * h)) := (isGen_mul_right hk hhu).mono
      ((hDD₁.trans subset_union_left).trans ((L.dcl K).le_closure _))
    obtain ⟨Q, hQ⟩ := huk.exists_hasDiff hK (hK.mk_union_lt hD₁ (hK.mk_crd_lt _))
      (f := fun x => pt L K (k * q x)) (.point (.mul_pointGroup
        (definableOver_const_of_const (definableOver_const_self _ k)) (hq.mono subset_union_left)))
    obtain ⟨T', hT'⟩ := exists_hasDiff_repMap hK ρ hD hρ hkh
    have h₁ := hT' ((fun x => pt L K (k * q x)) ∘ c) (Q v)
      (by rw [Function.comp_apply, h₀, hqu]) (hQ c v h₀ hc)
    have h₂ := (hasVel_const (ρ k)).mul hv₁
    rw [zero_mul, zero_add] at h₂
    have h₃ : ρ k * T₁ v = T' (Q v) := by
      refine h₂.unique (h₁.congr ?_ (.of_forall fun t => ?_)) <;> simp
    have h₄ := conj_mem_tangent hK hS hD hρ hz₀ hT₀ k⁻¹
      (mem_tangent hK hS hD hρ hz₀ hT₀ hkh hT' (Q v))
    have h₅ : ρ k⁻¹ * (T' (Q v) * ρ (k * h)⁻¹) * ρ k⁻¹⁻¹ = X := by
      change _ = T₁ v * ρ h⁻¹
      rw [← h₃, inv_inv, mul_inv_rev, map_mul]
      calc ρ k⁻¹ * (ρ k * T₁ v * (ρ h⁻¹ * ρ k⁻¹)) * ρ k
          = (ρ k⁻¹ * ρ k) * T₁ v * ρ h⁻¹ * (ρ k⁻¹ * ρ k) := by simp only [mul_assoc]
        _ = T₁ v * ρ h⁻¹ := by rw [map_inv_mul_map, one_mul, mul_one]
    rwa [h₅] at h₄
  have hv₁' : HasVel ((fun x => ρ (q x)) ∘ c) (X * ((fun x => ρ (q x)) ∘ c) 0) := by
    rw [Function.comp_apply, h₀, hqu, hXh]
    exact hv₁
  have hconj := fun Y => hv₁'.conj hv₂ (fun t => map_mul_map_inv ρ _)
    (fun t => map_inv_mul_map ρ _) Y
  simp only [Function.comp_apply, h₀, hqu] at hconj
  -- so it commutes with all matrices that are fixed by `H`
  have hXY : ∀ Y, (∀ h ∈ H, ρ h * Y * ρ h⁻¹ = Y) → X * Y = Y * X := by
    intro Y hY
    have h₁ : ∀ᶠ t in 𝓝[≠] (0 : K), q (c t) ∈ H :=
      hu.eventually_curve hK hD₁ (P := fun x => q x ∈ H) (hH.comp hq)
        (hqu ▸ hh) h₀ hc
    have h₂ := (hconj Y).unique ((hasVel_const Y).congr (by rw [h₀, hqu, hY h hh])
      (h₁.mono fun t ht => (hY _ ht).symm))
    rwa [hY h hh, sub_eq_zero] at h₂
  have h₁ := hconj (ρ g)
  have h₂ : ρ h * ρ g * ρ h⁻¹ = ρ (h * g * h⁻¹) := by rw [map_mul, map_mul]
  rw [h₂, hcomm X hX hXY h hh, sub_self, hasVel_matrix_iff] at h₁
  refine HasVel.unique_coord (hT c v h₀ hc) (hasVel_iff_coord.2 fun p => ?_)
  have h₃ := h₁ p.1 p.2
  simp only [← map_mul] at h₃
  exact h₃

variable (H1 : ∀ g : S, {x | ∃ z : S, z * g * z⁻¹ = x}.Finite → g = 1)

include hK hS hD H1 in
/-- An element whose matrix commutes with the tangent space is trivial. -/
theorem eq_one_of_commute_tangent (hρ : ∀ i j, L.DefinableOver D fun g => ρ g i j)
    (hinj : Function.Injective ρ) (hz₀ : IsGen L D (pt L K z₀))
    (hT₀ : HasDiff (K := K) (repMap L ρ) T₀ (pt L K z₀)) {g : S}
    (hg : ∀ X ∈ tangent ρ z₀ T₀, X * ρ g = ρ g * X) : g = 1 := by
  refine H1 g ?_
  have hD₁ := hK.mk_union_lt hD (hK.mk_crd_lt (pt L K g))
  have hgD := definableOver_const_self (L := L) D g
  have h₁ : ∀ h : S, L.DefinableOver (D ∪ crd (pt L K g)) fun _ : K => h * g * h⁻¹ := by
    intro h
    refine definableOver_conj_of_commute hK hS hD hρ hinj hz₀ hT₀ hD₁ subset_union_left
      (H := ⊤) (by simpa using .const_prop True) hgD ?_ (Subgroup.mem_top h)
    intro X hX _ h _
    have h₂ := hg _ (conj_mem_tangent hK hS hD hρ hz₀ hT₀ h⁻¹ hX)
    rw [inv_inv] at h₂
    calc X * ρ (h * g * h⁻¹) = ρ h * (ρ h⁻¹ * X * ρ h * ρ g) * ρ h⁻¹ := by
          rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
            map_mul_map_inv, one_mul]
      _ = ρ h * (ρ g * (ρ h⁻¹ * X * ρ h)) * ρ h⁻¹ := by rw [h₂]
      _ = ρ (h * g * h⁻¹) * X := by
          rw [map_mul, map_mul]
          simp only [mul_assoc]
          rw [map_mul_map_inv, mul_one]
  have h₂ : L.DefinableOver (D ∪ crd (pt L K g)) fun x : S => ∃ z : S, z * g * z⁻¹ = x := by
    have hg' : L.DefinableOver (D ∪ crd (pt L K g)) fun _ : S × S => g :=
      definableOver_const_of_const hgD
    exact .exists_pointGroup (.eq_pointGroup (by fun_prop) .fst)
  refine finite_of_crd_pt_subset hK hD₁ h₂ ?_
  rintro _ ⟨z, rfl⟩
  exact h₁ z

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered]
  [L.OrderedStructure K] [L.IsOMinimal K] [DefinableField L K] in
/-- The largest dimension of an element of a subgroup. -/
theorem exists_max_dim (D : Set K) (H : Subgroup S) :
    ∃ r, (∀ h ∈ H, dim L D (pt L K h) ≤ r) ∧ ∃ h ∈ H, r ≤ dim L D (pt L K h) := by
  let A : Set ℕ := {r | ∃ h ∈ H, dim L D (pt L K h) = r}
  have hA : BddAbove A := by
    refine ⟨n, ?_⟩
    rintro _ ⟨h, -, rfl⟩
    exact (dim_le_card _).trans_eq (Fintype.card_fin n)
  obtain ⟨h, hh, hr⟩ := Nat.sSup_mem (s := A) ⟨_, 1, H.one_mem, rfl⟩ hA
  exact ⟨sSup A, fun h hh => le_csSup hA ⟨h, hh, rfl⟩, h, hh, hr.ge⟩

/-- If a normal subgroup has only finitely many commutators, and elements with finitely many
conjugates are trivial, then the subgroup is commutative. -/
theorem mul_comm_of_finite_commutators {S : Type*} [Group S]
    (H1 : ∀ g : S, {x | ∃ z : S, z * g * z⁻¹ = x}.Finite → g = 1) {H : Subgroup S} [H.Normal]
    (h : {x | ∃ a ∈ H, ∃ b ∈ H, a * b * a⁻¹ * b⁻¹ = x}.Finite) {a b : S} (ha : a ∈ H)
    (hb : b ∈ H) : a * b = b * a := by
  open scoped commutatorElement in
  -- by a theorem of Schur the commutator subgroup is finite
  have h₁ : Finite (commutatorSet H) := by
    refine Finite.of_finite_image (f := Subtype.val) (h.subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨_, ⟨x, y, rfl⟩, rfl⟩
    exact ⟨x, x.2, y, y.2, rfl⟩
  have h₂ : ((⁅H, H⁆ : Subgroup S) : Set S).Finite := by
    have h₃ : Finite (_root_.commutator H) := inferInstance
    have h₄ : ((_root_.commutator H : Subgroup H) : Set H).Finite := h₃
    rw [← H.map_subtype_commutator]
    exact h₄.image H.subtype
  have h₃ : ⁅a, b⁆ = 1 := by
    refine H1 _ (h₂.subset ?_)
    rintro _ ⟨z, rfl⟩
    exact (Subgroup.commutator_normal H H).conj_mem _ (Subgroup.commutator_mem_commutator ha hb) z
  rwa [commutatorElement_eq_one_iff_mul_comm] at h₃

include hK hS hD H1 in
/-- **There are no invariant abelian subspaces.** Let `𝔞` be a subspace of the tangent space that is
invariant under conjugation with the matrices `ρ g`, and suppose that the elements of `𝔞` commute
with each other. If all definable abelian normal subgroups of `S` are trivial, then `𝔞 = 0`.

Let `𝔠` be the centralizer of `𝔞` in the tangent space, and let `H` be the subgroup of all `g` such
that `ρ g` commutes with `𝔠`. By `definableOver_conj_of_commute` the group `H` has only finitely
many commutators, so it is commutative and therefore trivial. So an element `z` is determined by the
matrices `ρ z * Y * ρ z⁻¹` for `Y ∈ 𝔠`. But the differential of these matrices in the directions of
`𝔞` is zero. -/
theorem eq_bot_of_invariant (H2 : ∀ H : Subgroup S, H.Normal →
      L.DefinableOver (univ : Set K) (fun s : S => s ∈ H) →
        (∀ a ∈ H, ∀ b ∈ H, a * b = b * a) → H = ⊥)
    (hρ : ∀ i j, L.DefinableOver D fun g => ρ g i j)
    (hinj : Function.Injective ρ) (hz₀ : IsGen L D (pt L K z₀))
    (hT₀ : HasDiff (K := K) (repMap L ρ) T₀ (pt L K z₀))
    {𝔞 : Submodule K (Matrix (Fin N) (Fin N) K)} (h𝔞 : 𝔞 ≤ tangent ρ z₀ T₀)
    (hinv : ∀ g, ∀ X ∈ 𝔞, ρ g * X * ρ g⁻¹ ∈ 𝔞) (hab : ∀ X ∈ 𝔞, ∀ Y ∈ 𝔞, X * Y = Y * X) :
    𝔞 = ⊥ := by
  -- the centralizer of `𝔞`
  let 𝔠 : Submodule K (Matrix (Fin N) (Fin N) K) :=
    { carrier := {Y | Y ∈ tangent ρ z₀ T₀ ∧ ∀ X ∈ 𝔞, X * Y = Y * X}
      add_mem' := fun {Y Y'} h h' => ⟨add_mem h.1 h'.1, fun X hX => by
        rw [mul_add, add_mul, h.2 X hX, h'.2 X hX]⟩
      zero_mem' := ⟨zero_mem _, fun X _ => by rw [mul_zero, zero_mul]⟩
      smul_mem' := fun c Y h => ⟨Submodule.smul_mem _ c h.1, fun X hX => by
        rw [mul_smul_comm, smul_mul_assoc, h.2 X hX]⟩ }
  have h𝔠 : ∀ {Y}, Y ∈ 𝔠 ↔ Y ∈ tangent ρ z₀ T₀ ∧ ∀ X ∈ 𝔞, X * Y = Y * X := Iff.rfl
  have h𝔞𝔠 : 𝔞 ≤ 𝔠 := fun X hX => ⟨h𝔞 hX, fun Y hY => hab Y hY X hX⟩
  have hinv𝔠 : ∀ g, ∀ Y ∈ 𝔠, ρ g * Y * ρ g⁻¹ ∈ 𝔠 := by
    intro g Y hY
    refine ⟨conj_mem_tangent hK hS hD hρ hz₀ hT₀ g hY.1, fun X hX => ?_⟩
    have h₁ := hY.2 _ (hinv g⁻¹ X hX)
    rw [inv_inv] at h₁
    calc X * (ρ g * Y * ρ g⁻¹) = ρ g * (ρ g⁻¹ * X * ρ g * Y) * ρ g⁻¹ := by
          simp only [← mul_assoc]
          rw [map_mul_map_inv, one_mul]
      _ = ρ g * (Y * (ρ g⁻¹ * X * ρ g)) * ρ g⁻¹ := by rw [h₁]
      _ = ρ g * Y * ρ g⁻¹ * X := by
          simp only [mul_assoc]
          rw [map_mul_map_inv, mul_one]
  -- the subgroup of the elements that commute with `𝔠`
  let H : Subgroup S :=
    { carrier := {g | ∀ Y ∈ 𝔠, Y * ρ g = ρ g * Y}
      mul_mem' := fun {a b} ha hb Y hY => by
        rw [map_mul, ← mul_assoc, ha Y hY, mul_assoc, hb Y hY, mul_assoc]
      one_mem' := fun Y _ => by rw [map_one, mul_one, one_mul]
      inv_mem' := fun {a} ha Y hY => by
        have h₁ : ρ a⁻¹ * (Y * ρ a) * ρ a⁻¹ = ρ a⁻¹ * (ρ a * Y) * ρ a⁻¹ := by rw [ha Y hY]
        simp only [mul_assoc] at h₁
        rw [map_mul_map_inv, mul_one, ← mul_assoc (ρ a⁻¹) (ρ a), map_inv_mul_map, one_mul] at h₁
        exact h₁.symm }
  have hHmem : ∀ {g}, g ∈ H ↔ ∀ Y ∈ 𝔠, Y * ρ g = ρ g * Y := Iff.rfl
  have hfix : ∀ g ∈ H, ∀ Y ∈ 𝔠, ρ g * Y * ρ g⁻¹ = Y := fun g hg Y hY => by
    rw [← hHmem.1 hg Y hY, mul_assoc, map_mul_map_inv, mul_one]
  have hHn : H.Normal := by
    refine ⟨fun g hg x Y hY => ?_⟩
    have h₁ := hHmem.1 hg _ (hinv𝔠 x⁻¹ Y hY)
    rw [inv_inv] at h₁
    calc Y * ρ (x * g * x⁻¹) = ρ x * (ρ x⁻¹ * Y * ρ x * ρ g) * ρ x⁻¹ := by
          rw [map_mul, map_mul]
          simp only [← mul_assoc]
          rw [map_mul_map_inv, one_mul]
      _ = ρ x * (ρ g * (ρ x⁻¹ * Y * ρ x)) * ρ x⁻¹ := by rw [h₁]
      _ = ρ (x * g * x⁻¹) * Y := by
          rw [map_mul, map_mul]
          simp only [mul_assoc]
          rw [map_mul_map_inv, mul_one]
  -- the entries of a basis of `𝔠` are the parameters in the definition of `H`
  obtain ⟨m, Y, hY, hspan⟩ : ∃ (m : ℕ) (Y : Fin m → Matrix (Fin N) (Fin N) K), (∀ i, Y i ∈ 𝔠) ∧
      ∀ g : S, (∀ i, Y i * ρ g = ρ g * Y i) → g ∈ H := by
    let b := Module.finBasis K 𝔠
    refine ⟨_, fun i => b i, fun i => (b i).2, fun g hg Z hZ => ?_⟩
    have h₁ : Z = ∑ i, b.repr ⟨Z, hZ⟩ i • (b i : Matrix (Fin N) (Fin N) K) := by
      have h₂ := congrArg 𝔠.subtype (b.sum_repr ⟨Z, hZ⟩)
      simp only [map_sum, map_smul] at h₂
      exact h₂.symm
    rw [h₁, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc, mul_smul_comm, hg i]
  let E : Set K := range fun p : Fin m × Fin N × Fin N => Y p.1 p.2.1 p.2.2
  let D' : Set K := D ∪ E
  have hD' : #D' < κ := hK.mk_union_lt hD (hK.mk_lt_of_finite (finite_range _))
  have hρ' : ∀ i j, L.DefinableOver D' fun g => ρ g i j := fun i j =>
    (hρ i j).mono subset_union_left
  have hYD : ∀ i j k, Y i j k ∈ L.dcl K D' := fun i j k =>
    (L.dcl K).le_closure _ (.inr ⟨(i, j, k), rfl⟩)
  have hH : L.DefinableOver D' fun g => g ∈ H := by
    have h₁ : L.DefinableOver D' fun g : S => ∀ i j k,
        ∑ l, Y i j l * ρ g l k = ∑ l, ρ g j l * Y i l k := by
      fun_prop (disch := exact hYD _ _ _)
    refine (congrArg _ (funext fun g => propext ?_)).mp h₁
    constructor
    · intro h₂
      refine hspan g fun i => Matrix.ext fun j k => ?_
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact h₂ i j k
    · intro h₂ i j k
      have h₃ := congrFun (congrFun (hHmem.1 h₂ (Y i) (hY i)) j) k
      rwa [Matrix.mul_apply, Matrix.mul_apply] at h₃
  -- `H` is commutative, so it is trivial
  have hHbot : H = ⊥ := by
    obtain ⟨r, hr, hr'⟩ := exists_max_dim (L := L) D' H
    have h₁ := finite_commutators hK hD' hH hr hr' fun g hg z hz => by
      refine definableOver_conj_of_commute hK hS hD hρ hinj hz₀ hT₀
        (hK.mk_union_lt hD' (hK.mk_crd_lt _)) (subset_union_left.trans subset_union_left)
        (hH.mono subset_union_left) (definableOver_const_self _ g) (fun X hX hX' h hh => ?_) hz
      refine hHmem.1 (H.mul_mem (H.mul_mem hh hg) (H.inv_mem hh)) X ⟨hX, fun X₁ hX₁ => ?_⟩
      exact (hX' X₁ fun g hg => hfix g hg X₁ (h𝔞𝔠 hX₁)).symm
    exact H2 H hHn (hH.mono (subset_univ _)) fun a ha b hb =>
      mul_comm_of_finite_commutators H1 h₁ ha hb
  -- a generic element, and the matrices that determine it
  obtain ⟨z, hz⟩ := exists_isGen_pt hK hS hD'
  have hzD : IsGen L D (pt L K z) := hz.mono (subset_union_left.trans ((L.dcl K).le_closure _))
  obtain ⟨T, hT⟩ := exists_hasDiff_repMap hK ρ hD hρ hzD
  let ψ : (Fin n → K) → Fin m × Fin N × Fin N → K := fun x p =>
    (ρ (ofPt L S x) * Y p.1 * ρ (ofPt L S x)⁻¹) p.2.1 p.2.2
  have hψ : L.DefinableOver D' ψ := by
    refine .pi fun p => ?_
    have h₁ : ∀ i j, L.DefinableOver D' fun x : Fin n → K => ρ (ofPt L S x) i j := fun i j =>
      (hρ' i j).comp definableOver_ofPt
    have h₂ : ∀ i j, L.DefinableOver D' fun x : Fin n → K => ρ (ofPt L S x)⁻¹ i j := fun i j =>
      (hρ' i j).comp definableOver_ofPt.inv_pointGroup
    simp only [ψ, Matrix.mul_apply]
    fun_prop (disch := exact hYD _ _ _)
  obtain ⟨T', hT'⟩ := hz.exists_hasDiff hK hD' hψ
  have hinjT' : Function.Injective T' := by
    refine hz.injective_of_hasDiff hK hD' hψ ?_ hT'
    -- `z` is the only element of the group with these matrices
    have h₁ : L.IsDefinableSetOver (D' ∪ crd (ψ (pt L K z)))
        {x : Fin n → K | ∃ s : S, pt L K s = x ∧ ψ (pt L K s) = ψ (pt L K z)} := by
      have h₂ : ∀ p, ψ (pt L K z) p ∈ L.dcl K (D' ∪ crd (ψ (pt L K z))) := fun p =>
        (L.dcl K).le_closure _ (.inr ⟨p, rfl⟩)
      have h₃ := hψ.mono (subset_union_left (t := crd (ψ (pt L K z))))
      exact .exists_pointGroup (.and (by fun_prop)
        (.eq_tuple (h₃.comp (DefinableOver.snd.point)) (.const_tuple h₂)))
    refine crd_subset_of_finite h₁ ((finite_singleton (pt L K z)).subset ?_) ⟨z, rfl, rfl⟩
    rintro _ ⟨s, rfl, hs⟩
    have h₂ : z⁻¹ * s ∈ H := by
      refine hspan _ fun i => ?_
      have h₃ : ρ s * Y i * ρ s⁻¹ = ρ z * Y i * ρ z⁻¹ := by
        ext j k
        have h₄ := congrFun hs (i, j, k)
        simpa only [ψ, ofPt_pt] using h₄
      calc Y i * ρ (z⁻¹ * s) = ρ z⁻¹ * (ρ z * Y i * ρ z⁻¹) * ρ s := by
            rw [map_mul]
            simp only [← mul_assoc]
            rw [map_inv_mul_map, one_mul]
        _ = ρ z⁻¹ * (ρ s * Y i * ρ s⁻¹) * ρ s := by rw [h₃]
        _ = ρ (z⁻¹ * s) * Y i := by
            rw [map_mul]
            simp only [mul_assoc]
            rw [map_inv_mul_map, mul_one]
    rw [hHbot, Subgroup.mem_bot, inv_mul_eq_one] at h₂
    rw [h₂]
    rfl
  -- the differential of `ψ` vanishes in the directions of `𝔞`
  rw [Submodule.eq_bot_iff]
  intro X hX
  obtain ⟨w, hw⟩ := (mem_tangent_iff ρ).1 (h𝔞 hX)
  obtain ⟨v, hv⟩ := (mem_tangent_iff ρ).1 (hw ▸ mem_tangent hK hS hD hρ hzD hT hz₀ hT₀ w)
  suffices hv0 : v = 0 by rw [← hv, hv0, map_zero, zero_mul]
  refine hinjT' ?_
  rw [map_zero]
  let c : K → Fin n → K := fun t => pt L K z + t • v
  have h₀ : c 0 = pt L K z := by simp [c]
  have hc : HasVel c v := hasVel_line _ v
  have h₁ : HasVel (repMap L ρ ∘ c) (X * (repMap L ρ ∘ c) 0) := by
    have h₂ := hT c v h₀ hc
    rwa [Function.comp_apply, h₀, repMap_pt, ← hv, mul_assoc, map_inv_mul_map, mul_one]
  obtain ⟨T₂, hT₂⟩ := exists_hasDiff_matrix hK hD hzD (f := fun x => ρ (ofPt L S x)⁻¹)
    fun i j => (hρ i j).comp definableOver_ofPt.inv_pointGroup
  refine (hT' c v h₀ hc).unique_coord (hasVel_iff_coord.2 fun p => ?_)
  have h₂ := h₁.conj (hT₂ c v h₀ hc) (fun t => map_mul_map_inv ρ _)
    (fun t => map_inv_mul_map ρ _) (Y p.1)
  simp only [Function.comp_apply, h₀, repMap_pt, ofPt_pt] at h₂
  rw [(hinv𝔠 z _ (hY p.1)).2 X hX, sub_self, hasVel_matrix_iff] at h₂
  exact h₂ p.2.1 p.2.2

end P0109.General
