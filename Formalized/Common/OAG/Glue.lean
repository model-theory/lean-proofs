module

public import Formalized.Common.OAG.Extension
public import Formalized.Common.OAG.Saturation
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-!
# Gluing automorphisms of a saturated ordered abelian group

Let `G` be an ordered abelian group that is an `ℵ₁`-monster model, and `D` its divisible hull.

* `OAG.IsMonster.exists_extension_pair`: extension of a partial homomorphism of `D` and a compatible
  partial homomorphism of `D ⧸ G` along a chain of convex subspaces.
* `OAG.IsMonster.exists_glue`: let `⊤ = C 0 ≥ C 1 ≥ … ≥ C n = ⊥` be tall convex subspaces of `D`,
  and let `κ j` be automorphisms that preserve them. Let `f` be a partial linear map of `D`, and
  `f'` a compatible partial homomorphism of `D ⧸ G`. If `f` and `f'` induce the same maps as `κ j`
  on the quotients of `C j` by `C (j + 1)`, then they are induced by an automorphism.
* `OAG.IsMonster.exists_fix_class` and `OAG.IsMonster.exists_fix_elem`: consequences, in which an
  automorphism `α` is changed to an automorphism that agrees with `α` on a given subspace and fixes
  a given element of `D ⧸ G` or of `D`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace OAG

universe u

variable {D : Type u} [AddCommGroup D] [LinearOrder D] [IsOrderedAddMonoid D] [Module ℚ D]
  [IsStrictOrderedModule ℚ D] {G : AddSubgroup D}

theorem isDivisible_toAddSubgroup (C : Submodule ℚ D) : IsDivisible C.toAddSubgroup :=
  fun n hn q hq => ⟨(n : ℚ)⁻¹ • q, C.smul_mem _ hq, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul]⟩

theorem isDivisible_modG (C : Submodule ℚ D) : IsDivisible (modG G C) :=
  fun _ hn _ hq => exists_nsmul_eq hq hn

theorem isDivisible_top : IsDivisible (⊤ : AddSubgroup (D ⧸ G)) := by
  simpa using isDivisible_modG (G := G) (⊤ : Submodule ℚ D)

namespace IsMonster

variable (hG : IsMonster G)
include hG

/-- **Relative lifting.** Let `C'` be tall, and let `χ` be a homomorphism from `D` to `D ⧸ G` that
maps the subspace `Z` to `(G + C') / G`. Two liftings of `χ` that are given on subspaces `Y₁` and
`Y₂` of `Z`, and that agree on `Y₁ ∩ Y₂`, have a common extension to a lifting on `Z`. -/
theorem exists_common_lift {C' Z : Submodule ℚ D} (hC' : IsTall G C') (χ : D →+ D ⧸ G)
    (hχ : ∀ z ∈ Z, χ z ∈ modG G C') {Y₁ Y₂ : Submodule ℚ D} (h₁Z : Y₁ ≤ Z) (h₂Z : Y₂ ≤ Z)
    (u₁ u₂ : D →+ D) (h : ∀ y ∈ Y₁, y ∈ Y₂ → u₁ y = u₂ y)
    (h₁ : ∀ y ∈ Y₁, u₁ y ∈ C' ∧ ((u₁ y : D) : D ⧸ G) = χ y)
    (h₂ : ∀ y ∈ Y₂, u₂ y ∈ C' ∧ ((u₂ y : D) : D ⧸ G) = χ y) :
    ∃ e : D →+ D, (∀ y ∈ Y₁, e y = u₁ y) ∧ (∀ y ∈ Y₂, e y = u₂ y) ∧
      ∀ z ∈ Z, e z ∈ C' ∧ ((e z : D) : D ⧸ G) = χ z := by
  -- a common extension `e₀`, which is a lifting on `Y = Y₁ + Y₂`
  obtain ⟨e₀, he₀, he₁, he₂⟩ := exists_common_extension (isDivisible_toAddSubgroup C')
    (X₁ := Y₁.toAddSubgroup) (X₂ := Y₂.toAddSubgroup) u₁ u₂ h (fun y hy => (h₁ y hy).1)
    fun y hy => (h₂ y hy).1
  let χ' : D →+ D ⧸ G := χ - (QuotientAddGroup.mk' G).comp e₀
  have hχ' (v : D) : χ' v = χ v - ((e₀ v : D) : D ⧸ G) := rfl
  have hY : ∀ y ∈ Y₁ ⊔ Y₂, χ' y = 0 := by
    intro y hy
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hy
    rw [map_add, hχ', hχ', he₁ y₁ hy₁, he₂ y₂ hy₂, (h₁ y₁ hy₁).2, (h₂ y₂ hy₂).2, sub_self, sub_self,
      add_zero]
  -- a lifting `δ` of the difference, and a projection `q` to `Y`
  obtain ⟨δ₀, hδ₀⟩ := hG.exists_lift hC' (χ'.comp Z.toAddSubgroup.subtype : Z →+ D ⧸ G)
    fun z => sub_mem (hχ z z.2) (mk_mem_modG (he₀ z))
  obtain ⟨δ, hδ⟩ := LinearMap.exists_extend δ₀
  replace hδ (z : D) (hz : z ∈ Z) : δ z = δ₀ ⟨z, hz⟩ := LinearMap.congr_fun hδ ⟨z, hz⟩
  obtain ⟨q, hq⟩ := LinearMap.exists_extend (LinearMap.id : ↥(Y₁ ⊔ Y₂) →ₗ[ℚ] ↥(Y₁ ⊔ Y₂))
  replace hq (y : D) (hy : y ∈ Y₁ ⊔ Y₂) : (q y : D) = y :=
    congrArg Subtype.val (LinearMap.congr_fun hq ⟨y, hy⟩)
  let e : D →+ D := e₀ + (δ.comp (LinearMap.id - (Y₁ ⊔ Y₂).subtype.comp q)).toAddMonoidHom
  have he (v : D) : e v = e₀ v + δ (v - q v) := rfl
  have heY (y : D) (hy : y ∈ Y₁ ⊔ Y₂) : e y = e₀ y := by
    rw [he, hq y hy, sub_self, map_zero, add_zero]
  refine ⟨e, fun y hy => (heY y (Submodule.mem_sup_left hy)).trans (he₁ y hy),
    fun y hy => (heY y (Submodule.mem_sup_right hy)).trans (he₂ y hy), fun z hz => ?_⟩
  have hz' : z - q z ∈ Z := sub_mem hz (sup_le h₁Z h₂Z (q z).2)
  rw [he, hδ _ hz']
  refine ⟨add_mem (he₀ z) (hδ₀ _).1, ?_⟩
  rw [QuotientAddGroup.mk_add, (hδ₀ _).2]
  change _ + χ' (z - q z) = _
  rw [map_sub, hY _ (q z).2, sub_zero, hχ', add_sub_cancel]

/-- **Extension of a pair of homomorphisms along a chain.** Let `⊤ = C 0 ≥ C 1 ≥ … ≥ C m` be tall
convex subspaces of `D`, and let `κ j` be automorphisms that preserve them. Let `f` be a
homomorphism on the subspace `F` of `D`, and `f'` a compatible homomorphism on the subgroup `F'` of
`D ⧸ G`. Suppose that `f` and `κ j` differ only by elements of `C (j + 1)` on `F ∩ C j`, and
similarly for `f'`. Let `h` and `h'` be compatible homomorphisms on the last member of the chain
that agree there with `f` and `f'`. Then there are compatible homomorphisms on `D` and `D ⧸ G` that
extend all given ones and are close to the automorphisms `κ j`. -/
theorem exists_extension_pair {m : ℕ} {C : ℕ → Submodule ℚ D} (hC₀ : C 0 = ⊤)
    (hC : ∀ j, IsTall G (C j)) (hanti : ∀ j, C (j + 1) ≤ C j) (κ : ℕ → autGroup G)
    (hκ : ∀ i j, κ i ∈ autGroup.stabilizer G (C j)) {F : Submodule ℚ D} (f : D →+ D)
    {F' : AddSubgroup (D ⧸ G)} (f' : D ⧸ G →+ D ⧸ G) (hF : ∀ v ∈ F, (v : D ⧸ G) ∈ F')
    (hf : ∀ v ∈ F, f' v = (f v : D)) (ha : ∀ j < m, ∀ v ∈ F, v ∈ C j → f v - κ j v ∈ C (j + 1))
    (hb : ∀ j < m, ∀ w ∈ F', w ∈ modG G (C j) →
      f' w - autGroup.quot (κ j) w ∈ modG G (C (j + 1)))
    (h : D →+ D) (h' : D ⧸ G →+ D ⧸ G) (hh : ∀ v ∈ C m, h v ∈ C m)
    (hhh' : ∀ v ∈ C m, h' v = (h v : D)) (hhf : ∀ v ∈ F, v ∈ C m → h v = f v)
    (hhf' : ∀ w ∈ F', w ∈ modG G (C m) → h' w = f' w) :
    ∃ (b : D →+ D) (g : D ⧸ G →+ D ⧸ G), (∀ v ∈ F, b v = f v) ∧ (∀ w ∈ F', g w = f' w) ∧
      (∀ v ∈ C m, b v = h v) ∧ (∀ w ∈ modG G (C m), g w = h' w) ∧ (∀ v : D, g v = (b v : D)) ∧
      (∀ j < m, ∀ v ∈ C j, b v - κ j v ∈ C (j + 1)) ∧
      ∀ j < m, ∀ w ∈ modG G (C j), g w - autGroup.quot (κ j) w ∈ modG G (C (j + 1)) := by
  -- extension of `f'` to a map `g` on `D ⧸ G`
  obtain ⟨g, hg₀, hg₁, hg₂, -⟩ := exists_extension_of_chain (⊤ : AddSubgroup ((D ⧸ G) × (D ⧸ G)))
    F' f' (fun j => modG G (C j)) (fun j => (autGroup.quot (κ j)).toAddMonoidHom) m
    (fun j _ => modG_mono (hanti j))
    (fun j _ w hw => (autGroup.quot_mem_modG_iff_of_mem _ (hκ j j)).2 hw)
    (fun j _ w hw => (autGroup.quot_mem_modG_iff_of_mem _ (hκ j (j + 1))).2 hw) hb (by simp)
    (fun j _ u₁ u₂ h h₁ h₂ => by
      obtain ⟨e, he, he₁, he₂⟩ := exists_common_extension (isDivisible_modG (G := G) (C (j + 1)))
        (X₁ := F' ⊓ modG G (C j)) (X₂ := modG G (C (j + 1))) u₁ u₂ (fun w hw => h w hw.1)
        (fun w hw => (h₁ w hw.1 hw.2).1) fun w hw => (h₂ w hw).1
      exact ⟨e, fun w hw hw' => he₁ w ⟨hw, hw'⟩, he₂, fun w _ => ⟨he w, trivial⟩⟩)
    h' (fun w hw => ⟨by
      obtain ⟨v, hv, rfl⟩ := mem_modG.1 hw
      rw [hhh' v hv]
      exact mk_mem_modG (hh v hv), trivial⟩) hhf'
  replace hg₁ (w : D ⧸ G) (hw : w ∈ F') : g w = f' w := hg₁ w hw (by simp [hC₀])
  -- extension of `f` to a map `b` on `D`
  obtain ⟨b, hb₀, hb₁, hb₂, hbg⟩ := exists_extension_of_chain
    { carrier := {p : D × D | ((p.2 : D) : D ⧸ G) = g (p.1 : D)}
      zero_mem' := by simp
      add_mem' := fun {p q} hp hq => by simp_all
      neg_mem' := fun {p} hp => by simp_all }
    F.toAddSubgroup f (fun j => (C j).toAddSubgroup)
    (fun j => ((κ j).1 : D →ₗ[ℚ] D).toAddMonoidHom) m (fun j _ => hanti j)
    (fun j _ v hv => (hκ j j v).2 hv) (fun j _ v hv => (hκ j (j + 1) v).2 hv) ha
    (fun v hv => by
      change ((f v : D) : D ⧸ G) = g (v : D)
      rw [hg₁ _ (hF v hv), hf v hv])
    (fun j hj u₁ u₂ h h₁ h₂ => by
      have key (v u : D) : ((κ j v + u : D) : D ⧸ G) = g (v : D) ↔
          ((u : D) : D ⧸ G) = g (v : D) - autGroup.quot (κ j) (v : D) := by
        rw [QuotientAddGroup.mk_add, autGroup.quot_mk, eq_sub_iff_add_eq, add_comm]
      obtain ⟨e, he₁, he₂, he⟩ := hG.exists_common_lift (hC (j + 1)) (Z := C j)
        ((g - (autGroup.quot (κ j)).toAddMonoidHom).comp (QuotientAddGroup.mk' G))
        (fun z hz => hg₂ j hj _ (mk_mem_modG hz)) (Y₁ := F ⊓ C j) (Y₂ := C (j + 1)) inf_le_right
        (hanti j) u₁ u₂ (fun y hy hy' => h y hy.1 hy')
        (fun y hy => ⟨(h₁ y hy.1 hy.2).1, (key y _).1 (h₁ y hy.1 hy.2).2⟩)
        fun y hy => ⟨(h₂ y hy).1, (key y _).1 (h₂ y hy).2⟩
      exact ⟨e, fun v hv hv' => he₁ v ⟨hv, hv'⟩, he₂, fun v hv =>
        ⟨(he v hv).1, (key v _).2 (he v hv).2⟩⟩)
    h (fun v hv => ⟨hh v hv, by
      change ((h v : D) : D ⧸ G) = g (v : D)
      rw [hg₀ _ (mk_mem_modG hv), hhh' v hv]⟩) hhf
  exact ⟨b, g, fun v hv => hb₁ v hv (by simp [hC₀]), hg₁, hb₀, hg₀,
    fun v => (hbg v (by simp [hC₀])).symm, hb₂, hg₂⟩

/-- **Gluing.** Let `⊤ = C 0 ≥ C 1 ≥ … ≥ C n = ⊥` be tall convex subspaces of `D`, and let `κ j` be
automorphisms that preserve them. Let `f` be a homomorphism on the subspace `F` of `D`, and `f'` a
compatible homomorphism on the subgroup `F'` of `D ⧸ G`. Suppose that `f` and `κ j` differ only by
elements of `C (j + 1)` on `F ∩ C j`, and similarly for `f'`. Then `f` and `f'` are induced by an
automorphism. -/
theorem exists_glue {n : ℕ} {C : ℕ → Submodule ℚ D} (hC₀ : C 0 = ⊤) (hCn : C n = ⊥)
    (hC : ∀ j, IsTall G (C j)) (hanti : ∀ j, C (j + 1) ≤ C j) (κ : ℕ → autGroup G)
    (hκ : ∀ i j, κ i ∈ autGroup.stabilizer G (C j)) {F : Submodule ℚ D} (f : D →+ D)
    {F' : AddSubgroup (D ⧸ G)} (f' : D ⧸ G →+ D ⧸ G) (hF : ∀ v ∈ F, (v : D ⧸ G) ∈ F')
    (hf : ∀ v ∈ F, f' v = (f v : D)) (ha : ∀ j < n, ∀ v ∈ F, v ∈ C j → f v - κ j v ∈ C (j + 1))
    (hb : ∀ j < n, ∀ w ∈ F', w ∈ modG G (C j) →
      f' w - autGroup.quot (κ j) w ∈ modG G (C (j + 1))) :
    ∃ β : autGroup G, (∀ v ∈ F, β v = f v) ∧ ∀ w ∈ F', autGroup.quot β w = f' w := by
  obtain ⟨b, g, hb₁, hg₁, -, -, hbg, hb₂, hg₂⟩ := hG.exists_extension_pair hC₀ hC hanti κ hκ f f' hF
    hf ha hb 0 0 (fun v _ => zero_mem _) (fun v _ => by simp) (by simp +contextual [hCn])
    (by simp +contextual [hCn])
  replace hbg (v : D) : ((b v : D) : D ⧸ G) = g (v : D) := (hbg v).symm
  -- the last member of the chain with a given property
  have hlast (p : ℕ → Prop) (h₀ : p 0) (hn : ¬ p n) : ∃ j < n, p j ∧ ¬ p (j + 1) := by
    by_contra! hcon
    exact hn (Nat.rec (motive := fun j => j ≤ n → p j) (fun _ => h₀)
      (fun j ih hj => hcon j hj (ih (Nat.le_of_lt hj))) n le_rfl)
  -- `b` is an automorphism
  have hpos (v : D) (hv : 0 < v) : 0 < b v := by
    obtain ⟨j, hj, hvj, hvj'⟩ := hlast (fun j => v ∈ C j) (by simp [hC₀])
      (by simpa [hCn] using hv.ne')
    have h₁ : 0 < κ j v := by simpa using autGroup.strictMono (κ j) hv
    have := (hC (j + 1)).isConvex.add_pos h₁ (fun h => hvj' ((hκ j (j + 1) v).1 h)) (hb₂ j hj v hvj)
    rwa [add_sub_cancel] at this
  have hmono : StrictMono b := fun u v huv => by
    have := hpos (v - u) (sub_pos.2 huv)
    rwa [map_sub, sub_pos] at this
  have hsurj (k : ℕ) (hk : k ≤ n) : ∀ v ∈ C (n - k), ∃ u, b u = v := by
    induction k with
    | zero => exact fun v hv => ⟨0, by simpa [hCn, eq_comm] using hv⟩
    | succ k ih =>
      intro v hv
      have hj : n - (k + 1) < n := by omega
      have hj' : n - (k + 1) + 1 = n - k := by omega
      have hu : (κ (n - (k + 1)))⁻¹ v ∈ C (n - (k + 1)) := (inv_mem (hκ _ _) v).2 hv
      have := hb₂ _ hj _ hu
      rw [autGroup.apply_inv_apply, hj'] at this
      obtain ⟨u, hu'⟩ := ih (by omega) _ this
      exact ⟨(κ (n - (k + 1)))⁻¹ v - u, by rw [map_sub, hu', sub_sub_cancel]⟩
  have hbij : Function.Bijective b.toRatLinearMap := ⟨hmono.injective, fun v =>
    hsurj n le_rfl v (by simp [hC₀])⟩
  let β : autGroup G := ⟨LinearEquiv.ofBijective b.toRatLinearMap hbij, hmono, fun v => by
    change b v ∈ G ↔ v ∈ G
    rw [← QuotientAddGroup.eq_zero_iff, ← QuotientAddGroup.eq_zero_iff, hbg]
    refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
    by_contra h0
    obtain ⟨j, hj, hvj, hvj'⟩ := hlast (fun j => (v : D ⧸ G) ∈ modG G (C j)) (by simp [hC₀])
      (by simpa [hCn] using h0)
    have h₁ : g (v : D) - autGroup.quot (κ j) (v : D) ∈ modG G (C (j + 1)) := hg₂ j hj _ hvj
    rw [h, zero_sub, neg_mem_iff, autGroup.quot_mem_modG_iff_of_mem _ (hκ j (j + 1))] at h₁
    exact hvj' h₁⟩
  refine ⟨β, hb₁, fun w hw => ?_⟩
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective w
  exact (hbg v).trans (hg₁ _ hw)

omit hG in
/-- If a prime multiple of `x` belongs to `Y`, but not `x` itself, then the multiples of `x` in `Y`
are the multiples of `l • x`. -/
theorem _root_.OAG.exists_eq_mul_of_zsmul_mem {W : Type*} [AddCommGroup W] {Y : AddSubgroup W}
    {x : W} {l : ℕ} (hl : l.Prime) (hx : l • x ∈ Y) (hxY : x ∉ Y) {k : ℤ} (hk : k • x ∈ Y) :
    ∃ m : ℤ, k = m * l := by
  by_contra! hcon
  have hndvd : ¬ (l : ℤ) ∣ k := by
    rintro ⟨m, hm⟩
    exact hcon m (by rw [hm, mul_comm])
  obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.1 hl).coprime_iff_not_dvd.2 hndvd
  refine hxY ?_
  have : x = a • l • x + b • k • x := by
    rw [← natCast_zsmul, ← mul_smul, ← mul_smul, ← add_smul, hab, one_smul]
  rw [this]
  exact add_mem (zsmul_mem hx a) (zsmul_mem hk b)

omit hG in
/-- If a prime multiple of `x` belongs to `Y`, but not `x` itself, then a homomorphism on `Y` can be
extended to `x` by every element `x'` with the correct prime multiple. -/
theorem _root_.OAG.exists_extension_add_zsmul {Y : AddSubgroup (D ⧸ G)} (g₀ : D ⧸ G →+ D ⧸ G)
    {x x' : D ⧸ G} {l : ℕ} (hl : l.Prime) (hlx : l • x ∈ Y) (hxY : x ∉ Y)
    (h : g₀ (l • x) = l • x') :
    ∃ g : D ⧸ G →+ D ⧸ G, ∀ y ∈ Y, ∀ k : ℤ, g (y + k • x) = g₀ y + k • x' := by
  obtain ⟨g, -, hg⟩ := exists_extension isDivisible_top
    (Y.subtype.coprod (zmultiplesHom (D ⧸ G) x))
    ((g₀.comp Y.subtype).coprod (zmultiplesHom (D ⧸ G) x')) (fun _ => trivial) (by
      rintro ⟨⟨y, hy⟩, k⟩ h'
      have h₁ : y + k • x = 0 := by simpa using h'
      obtain rfl : y = -(k • x) := eq_neg_of_add_eq_zero_left h₁
      obtain ⟨m, rfl⟩ := exists_eq_mul_of_zsmul_mem hl hlx hxY (neg_mem_iff.1 hy)
      have h₂ : g₀ ((m * l) • x) = (m * l) • x' := by
        rw [mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, map_zsmul, h]
      simp [h₂])
  exact ⟨g, fun y hy k => by simpa using hg (⟨y, hy⟩, k)⟩

/-- **Fixing a class.** Let `α` be an automorphism that preserves the tall convex subspaces
`C₁ ≤ C₂`. Let `A` be a subspace of `D` and `Y` a subgroup of `D ⧸ G` that contains the classes of
the elements of `A`, and suppose that `A` and `Y` have no elements between `C₁` and `C₂`. Let `x` be
a class such that `l • x` belongs to `Y` and is fixed by `α`, for a prime number `l`. If `x` is
between `C₁` and `C₂`, then there is an automorphism that agrees with `α` on `A` and on `Y`, and
that fixes `x`. The precise assumptions on `x` include the case `C₁ = C₂`. -/
theorem exists_fix_class {C₁ C₂ : Submodule ℚ D} (hC₁ : IsTall G C₁) (hC₂ : IsTall G C₂)
    (hle : C₁ ≤ C₂) {α : autGroup G} (hα₁ : α ∈ autGroup.stabilizer G C₁)
    (hα₂ : α ∈ autGroup.stabilizer G C₂) {A : Submodule ℚ D} {Y : AddSubgroup (D ⧸ G)}
    (hAY : ∀ a ∈ A, (a : D ⧸ G) ∈ Y) (hA : ∀ a ∈ A, a ∈ C₂ → a ∈ C₁)
    (hY : ∀ y ∈ Y, y ∈ modG G C₂ → y ∈ modG G C₁) {x : D ⧸ G} {l : ℕ} (hl : l.Prime)
    (hlx : l • x ∈ Y) (hαx : autGroup.quot α (l • x) = l • x) (hx₁ : x ∉ Y ⊔ modG G C₁)
    (hx₂ : autGroup.quot α x - x ∈ modG G C₂) (hx₂' : x ∈ Y ⊔ modG G C₂ → x ∈ modG G C₂) :
    ∃ β : autGroup G, (∀ a ∈ A, β a = α a) ∧ (∀ y ∈ Y, autGroup.quot β y = autGroup.quot α y) ∧
      autGroup.quot β x = x := by
  have hxY : x ∉ Y := fun h => hx₁ (AddSubgroup.mem_sup_left h)
  -- multiples of `x` that are fixed
  have hmul {E : AddSubgroup (D ⧸ G)} (hE : x ∉ Y ⊔ E) {k : ℤ} (hk : k • x ∈ Y ⊔ E) :
      k • x ∈ Y ∧ autGroup.quot α (k • x) = k • x := by
    obtain ⟨m, rfl⟩ := exists_eq_mul_of_zsmul_mem hl (AddSubgroup.mem_sup_left hlx) hE hk
    rw [mul_smul, natCast_zsmul]
    exact ⟨zsmul_mem hlx m, by rw [map_zsmul, hαx]⟩
  -- the homomorphism `y + k x ↦ α y + k x`
  obtain ⟨f', hf'⟩ := exists_extension_add_zsmul (autGroup.quot α).toAddMonoidHom hl hlx hxY hαx
  replace hf' (y : D ⧸ G) (hy : y ∈ Y) (k : ℤ) : f' (y + k • x) = autGroup.quot α y + k • x :=
    hf' y hy k
  have hY' (y : D ⧸ G) (hy : y ∈ Y) : f' y = autGroup.quot α y := by simpa using hf' y hy 0
  obtain ⟨β, hβ₁, hβ₂⟩ := hG.exists_glue (n := 3)
    (C := fun | 0 => ⊤ | 1 => C₂ | 2 => C₁ | _ => ⊥) rfl rfl
    (by
      rintro (_ | _ | _ | _)
      exacts [hG.isTall isBasic_top, hC₂, hC₁, hG.isTall isBasic_bot])
    (by rintro (_ | _ | _ | _) <;> simp [hle])
    (fun | 1 => 1 | _ => α)
    (by
      rintro (_ | _ | i) (_ | _ | _ | _)
      all_goals first
        | exact hα₁ | exact hα₂ | exact one_mem _
        | (intro v; simp [map_eq_zero_iff α (autGroup.injective α)]))
    (F := A) ((α.1 : D →ₗ[ℚ] D).toAddMonoidHom) (F' := Y ⊔ AddSubgroup.zmultiples x) f'
    (fun a ha => AddSubgroup.mem_sup_left (hAY a ha)) (fun a ha => hY' _ (hAY a ha))
    (by
      rintro (_ | _ | _ | j) hj v hv hvC
      · change α v - α v ∈ C₂
        simp
      · have hv₁ : v ∈ C₁ := hA v hv hvC
        exact sub_mem ((hα₁ v).2 hv₁) hv₁
      · change α v - α v ∈ (⊥ : Submodule ℚ D)
        simp
      · omega)
    (by
      rintro (_ | _ | _ | j) hj w hw hwC
      · obtain ⟨y, hy, _, ⟨k, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hw
        change f' (y + k • x) - autGroup.quot α (y + k • x) ∈ modG G C₂
        have : autGroup.quot α y + k • x - (autGroup.quot α y + k • autGroup.quot α x) =
            -(k • (autGroup.quot α x - x)) := by
          rw [smul_sub]
          abel
        rw [hf' y hy, map_add, map_zsmul, this]
        exact neg_mem (zsmul_mem hx₂ k)
      · obtain ⟨y, hy, _, ⟨k, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hw
        change y + k • x ∈ modG G C₂ at hwC
        change f' (y + k • x) - autGroup.quot 1 (y + k • x) ∈ modG G C₁
        rw [hf' y hy, autGroup.quot_one, add_sub_add_right_eq_sub]
        by_cases hx : x ∈ modG G C₂
        · have hy₂ : y ∈ modG G C₂ := by simpa using sub_mem hwC (zsmul_mem hx k)
          have hy₁ := hY y hy hy₂
          exact sub_mem ((autGroup.quot_mem_modG_iff_of_mem _ hα₁).2 hy₁) hy₁
        · obtain ⟨hk, hk'⟩ := hmul (E := modG G C₂) (fun h => hx (hx₂' h)) (k := k) (by
            have : k • x = -y + (y + k • x) := by abel
            rw [this]
            exact add_mem (AddSubgroup.mem_sup_left (neg_mem hy)) (AddSubgroup.mem_sup_right hwC))
          have hw₁ := hY _ (add_mem hy hk) hwC
          have : autGroup.quot α y - y = autGroup.quot α (y + k • x) - (y + k • x) := by
            rw [map_add, hk']
            abel
          rw [this]
          exact sub_mem ((autGroup.quot_mem_modG_iff_of_mem _ hα₁).2 hw₁) hw₁
      · obtain ⟨y, hy, _, ⟨k, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hw
        change y + k • x ∈ modG G C₁ at hwC
        change f' (y + k • x) - autGroup.quot α (y + k • x) ∈ modG G ⊥
        obtain ⟨-, hk'⟩ := hmul hx₁ (k := k) (by
          have : k • x = -y + (y + k • x) := by abel
          rw [this]
          exact add_mem (AddSubgroup.mem_sup_left (neg_mem hy)) (AddSubgroup.mem_sup_right hwC))
        rw [hf' y hy, map_add, hk', sub_self]
        exact zero_mem _
      · omega)
  refine ⟨β, hβ₁, fun y hy => (hβ₂ y (AddSubgroup.mem_sup_left hy)).trans (hY' y hy), ?_⟩
  rw [hβ₂ x (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples x))]
  simpa using hf' 0 (zero_mem _) 1

/-- **Fixing an element.** The assumptions on `α`, `C₁`, `C₂`, `A`, `Y` are the same as in
`exists_fix_class`. Let `γ` be an element of `D` such that the classes of the rational multiples of
`γ` belong to `Y` and are fixed by `α`. If `γ` is between `C₁` and `C₂`, then there is an
automorphism that agrees with `α` on `A` and on `Y`, and that fixes `γ`. The precise assumptions on
`γ` include the case `C₁ = C₂`. -/
theorem exists_fix_elem {C₁ C₂ : Submodule ℚ D} (hC₁ : IsTall G C₁) (hC₂ : IsTall G C₂)
    (hle : C₁ ≤ C₂) {α : autGroup G} (hα₁ : α ∈ autGroup.stabilizer G C₁)
    (hα₂ : α ∈ autGroup.stabilizer G C₂) {A : Submodule ℚ D} {Y : AddSubgroup (D ⧸ G)}
    (hAY : ∀ a ∈ A, (a : D ⧸ G) ∈ Y) (hA : ∀ a ∈ A, a ∈ C₂ → a ∈ C₁)
    (hY : ∀ y ∈ Y, y ∈ modG G C₂ → y ∈ modG G C₁) {γ : D}
    (hγY : ∀ q : ℚ, ((q • γ : D) : D ⧸ G) ∈ Y)
    (hγ : ∀ q : ℚ, autGroup.quot α ((q • γ : D) : D ⧸ G) = ((q • γ : D) : D ⧸ G))
    (hγ₁ : γ ∉ A ⊔ C₁) (hγ₂ : α γ - γ ∈ C₂) (hγ₂' : γ ∈ A ⊔ C₂ → γ ∈ C₂) :
    ∃ β : autGroup G, (∀ a ∈ A, β a = α a) ∧ (∀ y ∈ Y, autGroup.quot β y = autGroup.quot α y) ∧
      β γ = γ := by
  -- multiples of `γ` in `A + C`
  have hmul {C : Submodule ℚ D} (hC : γ ∉ A ⊔ C) {a : D} (ha : a ∈ A) {q : ℚ}
      (h : a + q • γ ∈ C) : q = 0 := by
    by_contra hq
    refine hC (((A ⊔ C).smul_mem_iff hq).1 ?_)
    have : q • γ = -a + (a + q • γ) := by abel
    rw [this]
    exact add_mem (Submodule.mem_sup_left (neg_mem ha)) (Submodule.mem_sup_right h)
  have hγA : γ ∉ A ⊔ ⊥ := fun h => hγ₁ (sup_le_sup_left bot_le A h)
  -- the homomorphism `a + q γ ↦ α a + q γ`
  obtain ⟨f, -, hf⟩ := exists_extension
    (isDivisible_toAddSubgroup (⊤ : Submodule ℚ D))
    (A.toAddSubgroup.subtype.coprod ((smulAddHom ℚ D).flip γ))
    ((((α.1 : D →ₗ[ℚ] D).toAddMonoidHom).comp A.toAddSubgroup.subtype).coprod
      ((smulAddHom ℚ D).flip γ)) (fun _ => trivial) (by
      rintro ⟨⟨a, ha⟩, q⟩ h
      have h' : a + q • γ = 0 := by simpa using h
      obtain rfl := hmul hγA ha (q := q) (by simp [h'])
      have ha0 : a = 0 := by simpa using h'
      simp [ha0])
  replace hf (a : D) (ha : a ∈ A) (q : ℚ) : f (a + q • γ) = α a + q • γ := by
    simpa using! hf (⟨a, ha⟩, q)
  have hmem {v : D} (hv : v ∈ A ⊔ Submodule.span ℚ {γ}) : ∃ a ∈ A, ∃ q : ℚ, a + q • γ = v := by
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hc
    exact ⟨a, ha, q, rfl⟩
  obtain ⟨β, hβ₁, hβ₂⟩ := hG.exists_glue (n := 3)
    (C := fun | 0 => ⊤ | 1 => C₂ | 2 => C₁ | _ => ⊥) rfl rfl
    (by
      rintro (_ | _ | _ | _)
      exacts [hG.isTall isBasic_top, hC₂, hC₁, hG.isTall isBasic_bot])
    (by rintro (_ | _ | _ | _) <;> simp [hle])
    (fun | 1 => 1 | _ => α)
    (by
      rintro (_ | _ | i) (_ | _ | _ | _)
      all_goals first
        | exact hα₁ | exact hα₂ | exact one_mem _
        | (intro v; simp [map_eq_zero_iff α (autGroup.injective α)]))
    (F := A ⊔ Submodule.span ℚ {γ}) f (F' := Y) (autGroup.quot α).toAddMonoidHom
    (fun v hv => by
      obtain ⟨a, ha, q, rfl⟩ := hmem hv
      rw [QuotientAddGroup.mk_add]
      exact add_mem (hAY a ha) (hγY q))
    (fun v hv => by
      obtain ⟨a, ha, q, rfl⟩ := hmem hv
      rw [hf a ha, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, map_add]
      exact congrArg _ (hγ q))
    (by
      rintro (_ | _ | _ | j) hj v hv hvC
      · obtain ⟨a, ha, q, rfl⟩ := hmem hv
        change f (a + q • γ) - α (a + q • γ) ∈ C₂
        have : α a + q • γ - (α a + q • α γ) = -(q • (α γ - γ)) := by
          rw [smul_sub]
          abel
        rw [hf a ha, map_add, map_smul, this]
        exact neg_mem (C₂.smul_mem q hγ₂)
      · obtain ⟨a, ha, q, rfl⟩ := hmem hv
        change a + q • γ ∈ C₂ at hvC
        change f (a + q • γ) - (a + q • γ) ∈ C₁
        have ha₂ : a ∈ C₂ := by
          by_cases hx : γ ∈ C₂
          · simpa using sub_mem hvC (C₂.smul_mem q hx)
          · obtain rfl := hmul (fun h => hx (hγ₂' h)) ha hvC
            simpa using hvC
        have ha₁ := hA a ha ha₂
        rw [hf a ha, add_sub_add_right_eq_sub]
        exact sub_mem ((hα₁ a).2 ha₁) ha₁
      · obtain ⟨a, ha, q, rfl⟩ := hmem hv
        change a + q • γ ∈ C₁ at hvC
        change f (a + q • γ) - α (a + q • γ) ∈ (⊥ : Submodule ℚ D)
        obtain rfl := hmul hγ₁ ha hvC
        rw [hf a ha]
        simp
      · omega)
    (by
      rintro (_ | _ | _ | j) hj w hw hwC
      · change autGroup.quot α w - autGroup.quot α w ∈ modG G C₂
        simp
      · have hw₁ := hY w hw hwC
        change autGroup.quot α w - autGroup.quot 1 w ∈ modG G C₁
        rw [autGroup.quot_one]
        exact sub_mem ((autGroup.quot_mem_modG_iff_of_mem _ hα₁).2 hw₁) hw₁
      · change autGroup.quot α w - autGroup.quot α w ∈ modG G ⊥
        simp
      · omega)
  refine ⟨β, fun a ha => ?_, hβ₂, ?_⟩
  · rw [hβ₁ a (Submodule.mem_sup_left ha)]
    simpa using hf a ha 0
  · rw [hβ₁ γ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self γ))]
    simpa using hf 0 (zero_mem _) 1

end IsMonster

end OAG
