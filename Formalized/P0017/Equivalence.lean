module

public import Formalized.P0017.Space

/-!
# Quasi-isometry is an equivalence relation, and groups with finitely many letters

## Main definitions

* `P0017.quasiIsometry`: quasi-isometry as an equivalence relation on the space of the finitely
  generated marked groups.
* `P0017.MarkedGroup.ofFin N`: the marked group that belongs to a normal subgroup `N` of the free
  group on `n` letters. The letters `n, n + 1, …` are trivial in it.

## Main results

* `P0017.quasiIsometry_ofFin_iff`: `ofFin N` and `ofFin M` are quasi-isometric if and only if the
  quotients by `N` and `M` are.
* `P0017.biLipschitzEquivalent_ofFin_ofFin`: if there is a bi-Lipschitz bijection between the
  quotients by `N` and `M`, then there is one between the groups `ofFin N` and `ofFin M`.
-/

@[expose] public section

open Set

namespace P0017

variable {ι κ τ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]
variable {N : Subgroup (FreeGroup ι)} [N.Normal] {M : Subgroup (FreeGroup κ)} [M.Normal]
  {P : Subgroup (FreeGroup τ)} [P.Normal]

theorem QuasiIsometric.refl (N : Subgroup (FreeGroup ι)) [N.Normal] : QuasiIsometric N N :=
  quasiIsometric_iff.2 ⟨1, id, fun x y => by simp, fun x y => by simp, fun y => ⟨y, by simp⟩⟩

theorem QuasiIsometric.symm (h : QuasiIsometric N M) : QuasiIsometric M N := by
  obtain ⟨K, φ, h1, h2, h3⟩ := quasiIsometric_iff.1 h
  choose ψ hψ using h3
  have hψ' : ∀ y, wordLength M (y * (φ (ψ y))⁻¹) ≤ K := fun y => by
    rw [← wordLength_inv, mul_inv_rev, inv_inv]
    exact hψ y
  have e1 : ∀ y z, wordLength M (φ (ψ y) * (φ (ψ z))⁻¹) ≤ wordLength M (y * z⁻¹) + 2 * K := by
    intro y z
    have a := wordLength_mul_le M (φ (ψ y) * y⁻¹) (y * z⁻¹)
    have b := wordLength_mul_le M (φ (ψ y) * y⁻¹ * (y * z⁻¹)) (z * (φ (ψ z))⁻¹)
    rw [show φ (ψ y) * y⁻¹ * (y * z⁻¹) * (z * (φ (ψ z))⁻¹) = φ (ψ y) * (φ (ψ z))⁻¹ by group] at b
    have := hψ y
    have := hψ' z
    omega
  have e2 : ∀ y z, wordLength M (y * z⁻¹) ≤ wordLength M (φ (ψ y) * (φ (ψ z))⁻¹) + 2 * K := by
    intro y z
    have a := wordLength_mul_le M (y * (φ (ψ y))⁻¹) (φ (ψ y) * (φ (ψ z))⁻¹)
    have b := wordLength_mul_le M (y * (φ (ψ y))⁻¹ * (φ (ψ y) * (φ (ψ z))⁻¹)) (φ (ψ z) * z⁻¹)
    rw [show y * (φ (ψ y))⁻¹ * (φ (ψ y) * (φ (ψ z))⁻¹) * (φ (ψ z) * z⁻¹) = y * z⁻¹ by group] at b
    have := hψ' y
    have := hψ z
    omega
  refine quasiIsometric_iff.2 ⟨2 * K * K + 3 * K, ψ, fun y z => ?_, fun y z => ?_, fun x => ?_⟩
  · refine (h2 _ _).trans ((Nat.add_le_add_right (Nat.mul_le_mul_left K (e1 y z)) K).trans ?_)
    nlinarith [Nat.zero_le (K * K * wordLength M (y * z⁻¹)),
      Nat.zero_le (K * wordLength M (y * z⁻¹)), Nat.zero_le (K * K)]
  · refine (e2 y z).trans ((Nat.add_le_add_right (h1 _ _) _).trans ?_)
    nlinarith [Nat.zero_le (K * K * wordLength N (ψ y * (ψ z)⁻¹)),
      Nat.zero_le (K * wordLength N (ψ y * (ψ z)⁻¹)), Nat.zero_le (K * K)]
  · refine ⟨φ x, (h2 _ _).trans ?_⟩
    nlinarith [hψ (φ x), Nat.zero_le K]

theorem QuasiIsometric.trans (h : QuasiIsometric N M) (h' : QuasiIsometric M P) :
    QuasiIsometric N P := by
  obtain ⟨K, φ, h1, h2, h3⟩ := quasiIsometric_iff.1 h
  obtain ⟨L, ψ, k1, k2, k3⟩ := quasiIsometric_iff.1 h'
  refine quasiIsometric_iff.2 ⟨L * K + 2 * L + 2 * K, ψ ∘ φ, fun x y => ?_, fun x y => ?_,
    fun z => ?_⟩
  · refine (k1 _ _).trans ((Nat.add_le_add_right (Nat.mul_le_mul_left L (h1 x y)) L).trans ?_)
    nlinarith [Nat.zero_le (wordLength N (x * y⁻¹)), Nat.zero_le K, Nat.zero_le L]
  · refine (h2 x y).trans ((Nat.add_le_add_right (Nat.mul_le_mul_left K (k2 _ _)) K).trans ?_)
    change _ ≤ (L * K + 2 * L + 2 * K) * wordLength P (ψ (φ x) * (ψ (φ y))⁻¹) + _
    nlinarith [Nat.zero_le (wordLength P (ψ (φ x) * (ψ (φ y))⁻¹)), Nat.zero_le K, Nat.zero_le L]
  · obtain ⟨y, hy⟩ := k3 z
    obtain ⟨x, hx⟩ := h3 y
    refine ⟨x, ?_⟩
    have a := wordLength_mul_le P (ψ (φ x) * (ψ y)⁻¹) (ψ y * z⁻¹)
    rw [show ψ (φ x) * (ψ y)⁻¹ * (ψ y * z⁻¹) = ψ (φ x) * z⁻¹ by group] at a
    have b := (k1 (φ x) y).trans (Nat.add_le_add_right (Nat.mul_le_mul_left L hx) L)
    change wordLength P (ψ (φ x) * z⁻¹) ≤ _
    omega

/-- **Quasi-isometry** of finitely generated groups, as an equivalence relation on the space of the
marked groups. -/
def quasiIsometry : Setoid MarkedGroup where
  r G H := QuasiIsometric G.ker H.ker
  iseqv := ⟨fun G => .refl G.ker, .symm, .trans⟩

theorem quasiIsometry_iff {G H : MarkedGroup} :
    quasiIsometry G H ↔ QuasiIsometric G.ker H.ker := Iff.rfl

/-- An isomorphism that preserves the lengths is a bi-Lipschitz bijection. -/
theorem BiLipschitzEquivalent.of_mulEquiv (e : FreeGroup ι ⧸ N ≃* FreeGroup κ ⧸ M)
    (h : ∀ g, wordLength M (e g) = wordLength N g) : BiLipschitzEquivalent N M := by
  refine .of_le (K := 1) e.toEquiv (fun x y => ?_) fun x y => ?_
  all_goals
    change _ ≤ 1 * wordLength _ _
    simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, wordDist]
    rw [← map_inv, ← map_mul, h]
    omega

section OfFin

variable {n : ℕ}

/-- The free group on `0, 1, 2, …` maps onto the free group on the first `n` letters: the other
letters go to `1`. -/
def toFin (n : ℕ) : FreeGroup ℕ →* FreeGroup (Fin n) :=
  FreeGroup.lift fun k => if h : k < n then FreeGroup.of ⟨k, h⟩ else 1

theorem toFin_of_le {k : ℕ} (h : n ≤ k) : toFin n (FreeGroup.of k) = 1 := by
  simp [toFin, not_lt.2 h]

theorem toFin_map (w : FreeGroup (Fin n)) : toFin n (FreeGroup.map Fin.val w) = w := by
  have : (toFin n).comp (FreeGroup.map Fin.val) = MonoidHom.id _ := by
    ext i; simp [toFin]
  exact DFunLike.congr_fun this w

theorem norm_lift_le {s : ι → FreeGroup κ} (hs : ∀ i, (s i).norm ≤ 1) (w : FreeGroup ι) :
    (FreeGroup.lift s w).norm ≤ w.norm := by
  have key : ∀ L : List (ι × Bool), (FreeGroup.lift s (FreeGroup.mk L)).norm ≤ L.length := by
    intro L
    induction L with
    | nil => exact (FreeGroup.norm_one (α := κ)).le
    | cons p L ih =>
      have e : FreeGroup.mk (p :: L) = FreeGroup.mk [p] * FreeGroup.mk L := by
        rw [FreeGroup.mul_mk]; rfl
      rw [e, map_mul, List.length_cons, add_comm]
      refine (FreeGroup.norm_mul_le _ _).trans (add_le_add ?_ ih)
      obtain ⟨i, b⟩ := p
      cases b
      · have : FreeGroup.lift s (FreeGroup.mk [(i, false)]) = (s i)⁻¹ := by simp
        rw [this, FreeGroup.norm_inv_eq]
        exact hs i
      · have : FreeGroup.lift s (FreeGroup.mk [(i, true)]) = s i := by simp
        rw [this]
        exact hs i
  have := key w.toWord
  rwa [FreeGroup.mk_toWord] at this

theorem norm_toFin_le (w : FreeGroup ℕ) : (toFin n w).norm ≤ w.norm := by
  refine norm_lift_le (fun k => ?_) w
  split
  · exact (FreeGroup.norm_of _).le
  · simp

theorem norm_map_val_le (w : FreeGroup (Fin n)) : (FreeGroup.map Fin.val w).norm ≤ w.norm := by
  have : FreeGroup.map (Fin.val : Fin n → ℕ) =
      FreeGroup.lift fun i : Fin n => FreeGroup.of (i : ℕ) := by
    ext i; simp
  rw [this]
  exact norm_lift_le (fun i => (FreeGroup.norm_of _).le) w

/-- The marked group that belongs to a normal subgroup of the free group on `n` letters. -/
def MarkedGroup.ofFin (N : Subgroup (FreeGroup (Fin n))) [hN : N.Normal] : MarkedGroup where
  ker := N.comap (toFin n)
  normal := hN.comap _
  almost_all := ⟨n, fun k hk => by
    rw [Subgroup.mem_comap, toFin_of_le hk]
    exact N.one_mem⟩

variable (N : Subgroup (FreeGroup (Fin n))) [N.Normal]

theorem MarkedGroup.mem_ofFin {w : FreeGroup ℕ} : w ∈ (ofFin N).ker ↔ toFin n w ∈ N := Iff.rfl

theorem biLipschitzEquivalent_ofFin : BiLipschitzEquivalent (MarkedGroup.ofFin N).ker N := by
  let e₀ : FreeGroup ℕ ⧸ (MarkedGroup.ofFin N).ker →* FreeGroup (Fin n) ⧸ N :=
    QuotientGroup.map _ _ (toFin n) le_rfl
  have he : Function.Bijective e₀ := by
    constructor
    · refine (injective_iff_map_eq_one e₀).2 fun g hg => ?_
      obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective g
      rw [QuotientGroup.eq_one_iff]
      exact (QuotientGroup.eq_one_iff (N := N) (toFin n w)).1 hg
    · intro g
      obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective g
      refine ⟨(FreeGroup.map Fin.val w : FreeGroup ℕ), ?_⟩
      change ((toFin n (FreeGroup.map Fin.val w) : FreeGroup (Fin n)) : _ ⧸ N) = w
      rw [toFin_map]
  refine .of_mulEquiv (MulEquiv.ofBijective e₀ he) fun g => ?_
  change wordLength N (e₀ g) = _
  refine le_antisymm ?_ ?_
  · obtain ⟨w, rfl, hw⟩ := exists_word _ g
    rw [← hw]
    exact (wordLength_mk_le N (toFin n w)).trans (norm_toFin_le w)
  · obtain ⟨w, hw, hn⟩ := exists_word N (e₀ g)
    have : g = (FreeGroup.map Fin.val w : FreeGroup ℕ) := by
      refine he.1 (hw.symm.trans ?_)
      change _ = ((toFin n (FreeGroup.map Fin.val w) : FreeGroup (Fin n)) : _ ⧸ N)
      rw [toFin_map]
    rw [← hn, this]
    exact (wordLength_mk_le _ _).trans (norm_map_val_le w)

theorem quasiIsometric_ofFin : QuasiIsometric (MarkedGroup.ofFin N).ker N :=
  (biLipschitzEquivalent_ofFin N).quasiIsometric

theorem quasiIsometry_ofFin_iff {m : ℕ} (M : Subgroup (FreeGroup (Fin m))) [M.Normal] :
    quasiIsometry (.ofFin N) (.ofFin M) ↔ QuasiIsometric N M :=
  ⟨fun h => (quasiIsometric_ofFin N).symm.trans (QuasiIsometric.trans h (quasiIsometric_ofFin M)),
    fun h => (quasiIsometric_ofFin N).trans (h.trans (quasiIsometric_ofFin M).symm)⟩

theorem biLipschitzEquivalent_ofFin_ofFin {m : ℕ} {M : Subgroup (FreeGroup (Fin m))} [M.Normal]
    (h : BiLipschitzEquivalent N M) :
    BiLipschitzEquivalent (MarkedGroup.ofFin N).ker (MarkedGroup.ofFin M).ker :=
  (biLipschitzEquivalent_ofFin N).trans (h.trans (biLipschitzEquivalent_ofFin M).symm)

end OfFin

end P0017
