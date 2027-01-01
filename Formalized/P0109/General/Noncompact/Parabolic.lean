module

public import Formalized.P0109.General.Noncompact.Exp
public import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Parabolic subalgebras and the big cell

Let `h` be a split element of the Lie algebra `𝔰` over the ordered field `F`. Then
`eig h (Ici 0)` is a parabolic subalgebra (the sum of the eigenspaces of `ad h` with eigenvalues
`≥ 0`), and `eig h (Iio 0)` is the nilpotent radical of the opposite one.

* `stab p`: the subgroup of all automorphisms of `𝔰` that map the subspace `p` to itself.
* `exists_prod_expAd_eq`: the products of exponentials of eigenvectors with negative eigenvalues act
  transitively on `h + eig h (Iio 0)`.
* `exists_prod_expAd_mul_mem_stab`: **the big cell.** If an automorphism `g` maps the parabolic
  subalgebra to a complement of `eig h (Iio 0)`, then `g` is the product of such exponentials and an
  element of the parabolic subgroup `stab (eig h (Ici 0))`.
-/

@[expose] public section

open Set Module

namespace P0109.Noncompact

variable {F 𝔰 : Type*} [Field F] [LieRing 𝔰] [LieAlgebra F 𝔰]

/-! ### Stabilizers of subspaces -/

/-- The automorphisms of the Lie algebra that map the subspace `p` to itself. -/
def stab (p : Submodule F 𝔰) : Subgroup (𝔰 ≃ₗ⁅F⁆ 𝔰) where
  carrier := {g | ∀ x, g x ∈ p ↔ x ∈ p}
  mul_mem' {g g'} hg hg' x := by rw [mul_apply_eq_comp, hg, hg']
  one_mem' x := by rw [one_apply_eq_self]
  inv_mem' {g} hg x := by
    rw [← hg, LieEquiv.coe_inv, g.apply_symm_apply]

theorem mem_stab {p : Submodule F 𝔰} {g : 𝔰 ≃ₗ⁅F⁆ 𝔰} : g ∈ stab p ↔ ∀ x, g x ∈ p ↔ x ∈ p := Iff.rfl

theorem mem_stab_of_forall_mem [Module.Finite F 𝔰] {p : Submodule F 𝔰} {g : 𝔰 ≃ₗ⁅F⁆ 𝔰}
    (h : ∀ x ∈ p, g x ∈ p) : g ∈ stab p := by
  have h₁ : p.map (g.toLinearEquiv : 𝔰 →ₗ[F] 𝔰) = p := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq _ _)
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  refine fun x => ⟨fun hx => ?_, h x⟩
  rw [← h₁] at hx
  obtain ⟨y, hy, hy'⟩ := hx
  have hy'' : g y = g x := hy'
  rwa [← g.injective hy'']

variable [CharZero F]

theorem expAd_mem_stab {p : Submodule F 𝔰} {x : 𝔰} (hx : ∀ y ∈ p, ⁅x, y⁆ ∈ p) :
    expAd F x ∈ stab p := by
  refine fun y => ⟨fun hy => ?_, expAd_mem hx⟩
  have h := expAd_mem (x := -x) (fun z hz => by rw [neg_lie]; exact neg_mem (hx z hz)) hy
  rwa [expAd_neg, LieEquiv.coe_inv, LieEquiv.symm_apply_apply] at h

omit [CharZero F] in
/-- The map `ad h` has finitely many eigenvalues. -/
theorem finite_eigenvalues [Module.Finite F 𝔰] (h : 𝔰) :
    {c : F | eig h {c} ≠ ⊥}.Finite := by
  refine ((LieAlgebra.ad F 𝔰 h).finite_hasEigenvalue).subset fun c hc => ?_
  have hc' : eig h {c} ≠ ⊥ := hc
  rw [eig, iSup_singleton] at hc'
  exact hc'

omit [CharZero F] in
theorem eig_le_of_forall {h : 𝔰} {I J : Set F} (hIJ : ∀ c ∈ I, eig h {c} ≠ ⊥ → c ∈ J) :
    eig h I ≤ eig h J := by
  intro x hx
  induction hx using eig_induction with
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | hom c hc x hx =>
    by_cases hx' : x = 0
    · rw [hx']
      exact zero_mem _
    · refine mem_eig_of_lie (hIJ c hc fun h₀ => hx' ?_) hx
      have h₁ := mem_eig_singleton.2 hx
      rwa [h₀, Submodule.mem_bot] at h₁

variable [LinearOrder F] [IsStrictOrderedRing F] [Module.Finite F 𝔰] {h : 𝔰}

/-- One step of the elimination. -/
theorem expAd_sub_mem_eig {c : F} (hc : c < 0) {u v : 𝔰} (hu : u ∈ eig h {c})
    (hv : v ∈ eig h (Iio c)) :
    expAd F (c⁻¹ • u) (h + (u + v)) - h ∈ eig h (Iio c) := by
  have hz : c⁻¹ • u ∈ eig h {c} := Submodule.smul_mem _ _ hu
  have hp : ∀ y ∈ eig h (Iio c), ⁅c⁻¹ • u, y⁆ ∈ eig h (Iio c) := fun y hy =>
    lie_mem_eig hz hy fun a ha b hb => by
      have hb' : b < c := hb
      rw [mem_singleton_iff.1 ha, mem_Iio]
      linarith
  have h₁ : ⁅c⁻¹ • u, h⁆ = -u := by
    rw [← lie_skew, lie_smul, mem_eig_singleton.1 hu, inv_smul_smul₀ hc.ne]
  have h₂ : ⁅c⁻¹ • u, u⁆ = 0 := by simp
  rw [map_add, map_add, expAd_apply_of_lie_lie_eq_zero (isNilpotent_ad_of_mem_eig hc.ne hz)
    (by rw [h₁, lie_neg, h₂, neg_zero]), h₁, expAd_apply_of_lie_eq_zero h₂]
  have h₃ : h + -u + (u + expAd F (c⁻¹ • u) v) - h = expAd F (c⁻¹ • u) v := by abel
  rw [h₃]
  exact expAd_mem hp hv

/-- **Elimination.** The products of exponentials of eigenvectors of `ad h` with negative
eigenvalues act transitively on `h + eig h (Iio 0)`. The number of factors is bounded. -/
theorem exists_prod_expAd_eq {n : ℕ} {c : F} (hc : c ≤ 0)
    (hn : {d | d < c ∧ eig h {d} ≠ ⊥}.ncard ≤ n) {y : 𝔰} (hy : y - h ∈ eig h (Iio c)) :
    ∃ l : List 𝔰, l.length ≤ n ∧ (∀ z ∈ l, ∃ d : F, d < 0 ∧ z ∈ eig h {d}) ∧
      (l.map (expAd F)).prod y = h := by
  have hfin : ∀ c : F, {d | d < c ∧ eig h {d} ≠ ⊥}.Finite := fun c =>
    (finite_eigenvalues (F := F) h).subset fun d hd => hd.2
  -- If there are no eigenvalues below `c`, then `y = h`.
  have h₀ : ∀ {c : F} {y : 𝔰}, {d | d < c ∧ eig h {d} ≠ ⊥} = ∅ → y - h ∈ eig h (Iio c) →
      y = h := fun {c y} hT hy => by
    have h₁ : y - h ∈ eig h (∅ : Set F) :=
      eig_le_of_forall (fun d hd hd' => (hT.subset ⟨hd, hd'⟩ : d ∈ (∅ : Set F))) hy
    rwa [eig_empty, Submodule.mem_bot, sub_eq_zero] at h₁
  induction n generalizing c y with
  | zero =>
    refine ⟨[], le_rfl, by simp, ?_⟩
    simpa using h₀ ((ncard_eq_zero (hfin c)).1 (Nat.le_zero.1 hn)) hy
  | succ n ih =>
    by_cases hT : {d | d < c ∧ eig h {d} ≠ ⊥} = ∅
    · exact ⟨[], by simp, by simp, by simpa using h₀ hT hy⟩
    obtain ⟨d, ⟨hdc, hd⟩, hmax⟩ := exists_max_image _ id (hfin c) (ne_empty_iff_nonempty.1 hT)
    have hd0 : d < 0 := hdc.trans_le hc
    have h₁ : y - h ∈ eig h ({d} ∪ Iio d) := eig_le_of_forall (fun e he he' => by
      rcases (hmax e ⟨he, he'⟩ : e ≤ d).lt_or_eq with h | h
      · exact .inr h
      · exact .inl h) hy
    rw [eig_union] at h₁
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 h₁
    have h₂ := expAd_sub_mem_eig hd0 hu hv
    rw [huv, add_sub_cancel] at h₂
    obtain ⟨l, hl, hl', hl''⟩ := ih hd0.le (Nat.le_of_lt_succ
      ((ncard_lt_ncard (s := {e | e < d ∧ eig h {e} ≠ ⊥}) (t := {d | d < c ∧ eig h {d} ≠ ⊥})
        ⟨fun e he => ⟨he.1.trans hdc, he.2⟩, fun h => lt_irrefl d (h ⟨hdc, hd⟩).1⟩
          (hfin c)).trans_le hn)) h₂
    refine ⟨l ++ [d⁻¹ • u], by simpa using hl, fun z hz => ?_, ?_⟩
    · rcases List.mem_append.1 hz with h | h
      · exact hl' z h
      · rw [List.mem_singleton.1 h]
        exact ⟨d, hd0, Submodule.smul_mem _ _ hu⟩
    · rw [List.map_append, List.prod_append, mul_apply_eq_comp]
      simpa using hl''

omit [CharZero F] [IsStrictOrderedRing F] in
/-- If `g` maps the parabolic subalgebra `eig h (Ici 0)` to a subspace that meets `eig h (Iio 0)`
trivially, then the image contains an element of `h + eig h (Iio 0)`. -/
theorem exists_apply_sub_mem_eig (hh : IsSplit F h) {g : 𝔰 ≃ₗ⁅F⁆ 𝔰}
    (hg : ∀ x ∈ eig h (Ici (0 : F)), g x ∈ eig h (Iio (0 : F)) → x = 0) :
    ∃ b ∈ eig h (Ici (0 : F)), g b - h ∈ eig h (Iio (0 : F)) := by
  -- The image `p` of the parabolic subalgebra is a complement of `eig h (Iio 0)`.
  let p := (eig h (Ici (0 : F))).map (g.toLinearEquiv : 𝔰 →ₗ[F] 𝔰)
  have hdisj : Disjoint p (eig h (Iio (0 : F))) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨x, hx, rfl⟩ hx'
    rw [hg x hx hx', map_zero]
  have hcompl : IsCompl (eig h (Ici (0 : F))) (eig h (Iio (0 : F))) := by
    refine hh.isCompl ?_
    rw [← compl_Iio]
    exact isCompl_compl.symm
  have htop : p ⊔ eig h (Iio (0 : F)) = ⊤ := by
    refine Submodule.eq_top_of_disjoint _ _ ?_ hdisj
    rw [show finrank F p = finrank F (eig h (Ici (0 : F))) from LinearEquiv.finrank_map_eq _ _,
      Submodule.finrank_add_eq_of_isCompl hcompl]
  obtain ⟨y, ⟨b, hb, hby⟩, v, hv, hyv⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top : h ∈ _)
  refine ⟨b, hb, ?_⟩
  have h₁ : g b - h = -v := by
    rw [← hyv, ← hby]
    change g b - (g b + v) = -v
    abel
  rw [h₁]
  exact neg_mem hv

omit [CharZero F] in
/-- If an automorphism `m` maps `eig h (Iio 0)` to itself and moves an element of the image of the
parabolic subalgebra under `g` to `h`, then `m * g` lies in the parabolic subgroup. -/
theorem mul_mem_stab_of_apply_eq (hh : IsSplit F h) {g m : 𝔰 ≃ₗ⁅F⁆ 𝔰}
    (hg : ∀ x ∈ eig h (Ici (0 : F)), g x ∈ eig h (Iio (0 : F)) → x = 0)
    (hm : m ∈ stab (eig h (Iio (0 : F)))) {b : 𝔰} (hb : b ∈ eig h (Ici (0 : F)))
    (hb' : m (g b) = h) : m * g ∈ stab (eig h (Ici (0 : F))) := by
  refine mem_stab_of_forall_mem ?_
  -- The new image is invariant under `ad h`, and has no eigenvectors with negative eigenvalues.
  have hle : (eig h (Ici (0 : F))).map ((m * g).toLinearEquiv : 𝔰 →ₗ[F] 𝔰) ≤
      eig h (Ici (0 : F)) := by
    refine hh.le_eig ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩
      refine ⟨⁅b, a⁆, lie_mem_eig hb ha fun c hc d hd => add_nonneg hc hd, ?_⟩
      change (m * g) ⁅b, a⁆ = ⁅h, (m * g) a⁆
      rw [LieEquiv.map_lie, mul_apply_eq_comp m g b, hb']
    · rintro c hc _ ⟨a, ha, rfl⟩ hx
      have h₁ : (m * g) a ∈ eig h (Iio (0 : F)) := mem_eig_of_lie (not_le.1 hc) hx
      rw [mul_apply_eq_comp, hm] at h₁
      change (m * g) a = 0
      rw [hg a ha h₁, map_zero]
  exact fun x hx => hle ⟨x, hx, rfl⟩

omit [Module.Finite F 𝔰] in
theorem expAd_mem_stab_Iio {d : F} (hd : d ≤ 0) {z : 𝔰} (hz : z ∈ eig h {d}) :
    expAd F z ∈ stab (eig h (Iio (0 : F))) :=
  expAd_mem_stab fun x hx => lie_mem_eig hz hx fun a ha b hb => by
    have hb' : b < 0 := hb
    rw [mem_singleton_iff.1 ha, mem_Iio]
    linarith

/-- **The big cell.** If `g` maps the parabolic subalgebra `eig h (Ici 0)` to a subspace that meets
`eig h (Iio 0)` trivially, then `g` is the product of exponentials of eigenvectors with negative
eigenvalues and an element of the parabolic subgroup. -/
theorem exists_prod_expAd_mul_mem_stab (hh : IsSplit F h) {g : 𝔰 ≃ₗ⁅F⁆ 𝔰}
    (hg : ∀ x ∈ eig h (Ici (0 : F)), g x ∈ eig h (Iio (0 : F)) → x = 0) :
    ∃ l : List 𝔰, l.length ≤ {d : F | d < 0 ∧ eig h {d} ≠ ⊥}.ncard ∧
      (∀ z ∈ l, ∃ d : F, d < 0 ∧ z ∈ eig h {d}) ∧
        (l.map (expAd F)).prod * g ∈ stab (eig h (Ici (0 : F))) := by
  obtain ⟨b, hb, hb'⟩ := exists_apply_sub_mem_eig hh hg
  obtain ⟨l, hl, hl', hl''⟩ := exists_prod_expAd_eq le_rfl le_rfl hb'
  refine ⟨l, hl, hl', mul_mem_stab_of_apply_eq hh hg ?_ hb hl''⟩
  refine Subgroup.list_prod_mem _ fun g hg => ?_
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hg
  obtain ⟨d, hd, hz'⟩ := hl' z hz
  exact expAd_mem_stab_Iio hd.le hz'

end P0109.Noncompact
