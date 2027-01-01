module

public import Formalized.P0109.General.Compact.GroupData
public import Formalized.P0109.General.Twist.Covering

/-!
# A local section of a central extension

Let `A` be a group with local data in the sense of `P0109.Twist.GroupData`, for two subsets `U` and
`V`. Let `q : E → G` be a central extension of a subgroup `G` of `A` that contains the `e`-th powers
of all elements of `A`. Suppose that lifts of `a ^ m` and `g` commute if `a` and `g` commute. Then
there is a section of `q` over `V` that is a local homomorphism (`exists_section`). It is given by
an explicit formula, so it is definable as soon as the extension is definable.

This is the argument of `P0109.Twist.exists_local_section`, without topology. So it can be used over
all real closed fields.
-/

@[expose] public section

open Set

namespace P0109.Twist

variable {A : Type*} [Group A] {G : Subgroup A}

/-- A chain of twist moves with elements of the group `A`, for tuples in the subgroup `G`, is a
chain of twist moves in `G`. -/
theorem MoveChain.restrict {e m M : ℕ} (he : ∀ a : A, a ^ e ∈ G) {b : Fin M → G}
    {l : List (Finset (Fin M))} {x y : Fin M → G}
    (h : MoveChain (e * m) (⊤ : Subgroup A) (fun k => (b k : A)) l (fun k => (x k : A))
      fun k => (y k : A)) : MoveChain m (⊤ : Subgroup G) b l x y := by
  induction l generalizing x with
  | nil => exact funext fun k => Subtype.ext (congrFun h k)
  | cons I l ih =>
    obtain ⟨a, -, hap, h⟩ := h
    refine ⟨⟨a ^ e, he a⟩, Subgroup.mem_top _, ?_, ih ?_⟩
    · have h₁ : ((subProd (· ∈ I) fun i => x i * b i * (x i)⁻¹ : G) : A) =
          subProd (· ∈ I) fun i => (x i : A) * b i * (x i : A)⁻¹ :=
        map_subProd G.subtype (· ∈ I) _
      refine Subtype.ext ?_
      change a ^ e * _ = _ * a ^ e
      rw [h₁]
      exact hap.pow_left e
    · have h₁ : (fun k => ((twistMove (· ∈ I) ((⟨a ^ e, he a⟩ : G) ^ m) b x k : G) : A)) =
          twistMove (· ∈ I) (a ^ (e * m)) (fun k => (b k : A)) fun k => (x k : A) := by
        ext1 k
        refine (map_twistMove G.subtype (· ∈ I) _ b x k).trans ?_
        rw [map_pow, pow_mul]
        rfl
      rw [h₁]
      exact h

/-- **A local section.** Let `A` be a group with local data for the subsets `U` and `V`, and let
`q : E → G` be a central extension of a subgroup of `A`, such that lifts of `a ^ m` and `g` commute
if `a` and `g` commute. Then there is a section `σ` of `q` over `V` with `σ (y y') = σ y σ y'` for
`y, y', y y' ∈ V`. It is given by lifts `b k` of fixed elements: if `y ∈ V` is the product of the
elements `uₖ q(bₖ) uₖ⁻¹` with `uₖ ∈ U`, then `σ y` is the product of the lifts of these elements, up
to a constant. -/
theorem exists_section {E : Type*} [Group E] {q : E →* G} (hq : Function.Surjective q)
    (hZ : q.ker ≤ Subgroup.center E) {U V : Set A} (hU : 1 ∈ U) {e m N : ℕ}
    (he : ∀ a : A, a ^ e ∈ G)
    (hmild : ∀ f g : E, ∀ a : G, Commute a (q g) → q f = a ^ m → Commute f g)
    (hdata : GroupData (⊤ : Subgroup A) U V (e * m) N) :
    ∃ (b : Fin N → E) (σ : A → E), (∀ y ∈ V, (q (σ y) : A) = y) ∧
      (∀ y ∈ V, ∀ y' ∈ V, y * y' ∈ V → σ (y * y') = σ y * σ y') ∧
      (∀ y ∈ V, ∃ u : Fin N → E, (∀ k, (q (u k) : A) ∈ U) ∧
        (List.ofFn fun k => (q (u k * b k * (u k)⁻¹) : A)).prod = y) ∧
      ∀ y ∈ V, ∀ u : Fin N → E, (∀ k, (q (u k) : A) ∈ U) →
        (List.ofFn fun k => (q (u k * b k * (u k)⁻¹) : A)).prod = y →
          σ y = (List.ofFn b).prod⁻¹ * (List.ofFn fun k => u k * b k * (u k)⁻¹).prod := by
  obtain ⟨h₁, h₂, b', hb', hone, h₃, h₄⟩ := hdata
  have hmem : ∀ g : A, (∃ a, a ∈ (⊤ : Subgroup A) ∧ a ^ (e * m) = g) → g ∈ G := by
    rintro _ ⟨a, -, rfl⟩
    rw [pow_mul]
    exact G.pow_mem (he a) m
  choose b hb using fun k => hq ⟨b' k, hmem _ (hb' k)⟩
  obtain rfl : (fun k => (q (b k) : A)) = b' := funext fun k => congrArg Subtype.val (hb k)
  let P (x : Fin N → G) : E := liftProd hq hZ b x
  have hP : ∀ x : Fin N → G, (q (P x) : A) =
      (List.ofFn fun k => (x k : A) * q (b k) * (x k : A)⁻¹).prod := fun x => by
    rw [map_liftProd, ← Subgroup.subtype_apply, map_list_prod, List.map_ofFn]
    rfl
  have happ : ∀ (x x' : Fin N → G), (fun k => ((Fin.append x x' k : G) : A)) =
      Fin.append (fun k => (x k : A)) fun k => (x' k : A) := fun x x' => by
    ext1 k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  -- The product of two lifts is a function of its image.
  have hmain : ∀ x₁ x₂ x₃ x₄ : Fin N → G, (∀ k, (x₁ k : A) ∈ U) → (∀ k, (x₂ k : A) ∈ U) →
      (∀ k, (x₃ k : A) ∈ U) → (∀ k, (x₄ k : A) ∈ U) → q (P x₁ * P x₂) = q (P x₃ * P x₄) →
        P x₁ * P x₂ = P x₃ * P x₄ := by
    intro x₁ x₂ x₃ x₄ e₁ e₂ e₃ e₄ hq₁
    have hbb : (fun k => ((q (Fin.append b b k) : G) : A)) =
        Fin.append (fun k => (q (b k) : A)) fun k => (q (b k) : A) := by
      ext1 k
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · simp only [Fin.append_left]
      · simp only [Fin.append_right]
    have hUU : ∀ x x' : Fin N → G, (∀ k, (x k : A) ∈ U) → (∀ k, (x' k : A) ∈ U) →
        ∀ k, ((Fin.append x x' k : G) : A) ∈ (⊤ : Subgroup A) ∧
          ((Fin.append x x' k : G) : A) ∈ U := fun x x' hx hx' k => by
      refine ⟨Subgroup.mem_top _, Fin.addCases (fun k => ?_) (fun k => ?_) k⟩
      · rw [Fin.append_left]
        exact hx k
      · rw [Fin.append_right]
        exact hx' k
    have hprod : ∀ x x' : Fin N → G, (List.ofFn fun k => ((Fin.append x x' k : G) : A) *
        Fin.append (fun k => (q (b k) : A)) (fun k => (q (b k) : A)) k *
          ((Fin.append x x' k : G) : A)⁻¹).prod = (q (P x * P x') : A) := fun x x' => by
      rw [← liftProd_append, map_liftProd, ← hbb, ← Subgroup.subtype_apply, map_list_prod,
        List.map_ofFn]
      rfl
    have h₅ := h₄ (fun k => ((Fin.append x₁ x₂ k : G) : A))
      (fun k => ((Fin.append x₃ x₄ k : G) : A)) (hUU x₁ x₂ e₁ e₂) (hUU x₃ x₄ e₃ e₄)
      (by rw [hprod, hprod, hq₁])
    rw [← hbb] at h₅
    have h₆ := MoveChain.liftProd_eq hq hZ (H := (⊤ : Subgroup G))
      (fun f g a _ hfg hf => hmild f g a hfg hf) (h₅.restrict he)
    rw [liftProd_append, liftProd_append] at h₆
    exact h₆.symm
  have h1U : ∀ k : Fin N, (((1 : Fin N → G) k : G) : A) ∈ U := fun _ => hU
  -- The lift of the trivial tuple is central.
  have hP1 : P 1 = (List.ofFn b).prod := by
    refine congrArg (fun f => (List.ofFn f).prod) (funext fun k => ?_)
    simp
  have h1 : q (P 1) = 1 := Subtype.ext (by
    rw [hP1, ← Subgroup.subtype_apply, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
    exact hone)
  have hcent : ∀ f, f * P 1 = P 1 * f := Subgroup.mem_center_iff.1 (hZ h1)
  -- The formula for the lift of a tuple that is given by elements of `E`.
  have hPu : ∀ u : Fin N → E, P (fun k => q (u k)) =
      (List.ofFn fun k => u k * b k * (u k)⁻¹).prod := fun u =>
    congrArg (fun f => (List.ofFn f).prod) (funext fun k => centralConj_apply hq hZ (u k) (b k))
  have hqu : ∀ u : Fin N → E, (List.ofFn fun k => (q (u k * b k * (u k)⁻¹) : A)).prod =
      q (P fun k => q (u k)) := fun u => by
    rw [hP]
    congr 2
    ext1 k
    simp
  have hex : ∀ y ∈ V, ∃ u : Fin N → E, (∀ k, (q (u k) : A) ∈ U) ∧
      (List.ofFn fun k => (q (u k * b k * (u k)⁻¹) : A)).prod = y := fun y hy => by
    obtain ⟨x, hx, hxy⟩ := h₃ y (Subgroup.mem_top y) hy
    choose u hu using fun k => hq ⟨x k, hmem _ (h₁ _ (Subgroup.mem_top _) (hx k).2)⟩
    have hu' : ∀ k, (q (u k) : A) = x k := fun k => congrArg Subtype.val (hu k)
    refine ⟨u, fun k => by rw [hu']; exact (hx k).2, ?_⟩
    rw [hqu, hP]
    simp only [hu']
    exact hxy
  choose! u hu hu' using hex
  have hmap : ∀ y ∈ V, (q (P fun k => q (u y k)) : A) = y := fun y hy => by rw [← hqu, hu' y hy]
  refine ⟨b, fun y => (P 1)⁻¹ * P fun k => q (u y k), fun y hy => ?_, fun y hy y' hy' hyy' => ?_,
    fun y hy => ⟨u y, hu y hy, hu' y hy⟩, fun y hy v hv hvy => ?_⟩
  · rw [map_mul, map_inv, h1, inv_one, one_mul, hmap y hy]
  · have h₅ := hmain (fun k => q (u y k)) (fun k => q (u y' k)) (fun k => q (u (y * y') k)) 1
      (hu y hy) (hu y' hy') (hu _ hyy') h1U (Subtype.ext (by
        rw [map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, hmap y hy, hmap y' hy',
          hmap _ hyy', h1, Subgroup.coe_one, mul_one]))
    have h₆ : (P fun k => q (u y k)) * (P 1)⁻¹ = (P 1)⁻¹ * P fun k => q (u y k) := by
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, hcent, inv_mul_cancel_left]
    rw [mul_assoc, ← mul_assoc (P fun k => q (u y k)), h₆, mul_assoc, h₅, hcent,
      inv_mul_cancel_left]
  · have h₅ := hmain (fun k => q (u y k)) 1 (fun k => q (v k)) 1 (hu y hy) h1U hv h1U
      (Subtype.ext (by rw [map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, hmap y hy, ← hqu,
        hvy]))
    rw [← hP1, ← hPu, ← mul_right_cancel h₅]

end P0109.Twist
