module

public import Formalized.P0096.FunctionField
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.PrimitiveElement

@[expose] public section

/-!
# Counting conjugates on a symmetric fibre power

If a symmetric rational map on an m-fold fibre power has degree at most m
on the generic fibre, any one point and the value of the map recover the
whole tuple rationally. No Galois or automorphism-group hypothesis on the
map is needed.
-/

namespace P0096.SmallDegree

open IntermediateField

/-- Among the coordinate subsets fixed by at most m embeddings, if all
transpositions act on the collection and the identity fixes every coordinate,
then any embedding fixing one coordinate fixes all. -/
theorem all_fixed {m : ℕ} {B : Type} [Fintype B] (hc : Fintype.card B ≤ m)
    (P : B → Fin m → Prop) (id : B) (hid : ∀ i, P id i)
    (hswap : ∀ b i j, ∃ c, ∀ l, P c l ↔ P b (Equiv.swap i j l))
    (b : B) (p : Fin m) (hp : P b p) : ∀ q, P b q := by
  classical
  intro q
  by_contra hq
  let d (i : Fin m) : Fin m := if P b i then q else if i = q then q else p
  choose f hf using fun i ↦ hswap b i (d i)
  have atq (i : Fin m) : P (f i) q ↔ P b i := by
    rw [hf, Equiv.swap_apply_def]
    unfold d
    split_ifs <;> grind
  have inj : Function.Injective f := by
    intro i j he
    have e : P b i ↔ P b j := by rw [← atq, ← atq, he]
    have ii := (hf i i).symm.trans ((congrArg (fun a ↦ P a i) he).to_iff.trans (hf j i))
    have jj := (hf i j).symm.trans ((congrArg (fun a ↦ P a j) he).to_iff.trans (hf j j))
    simp only [d, Equiv.swap_apply_def] at ii jj
    grind
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨inj,
      (Fintype.card_le_of_injective f inj).antisymm (by simpa using hc)⟩
  obtain ⟨i, hi⟩ := bij.2 id
  have h := (hf i (Equiv.swap i (d i) q)).1 (hi.symm ▸ hid _)
  exact hq (by simpa using h)

variable {F E L : Type} [Field F] [Field E] [Field L] [Algebra F E] [Algebra F L]
  {m : ℕ}

/-- The base of the finite cover is preserved setwise under permutations
of the points. It is enough to lift transpositions. -/
def Symmetric (σ : Fin m → E →ₐ[F] L) (K : IntermediateField F L) : Prop :=
  ∀ i j, ∃ e : L ≃ₐ[F] L, (∀ x ∈ K, e x ∈ K) ∧
    ∀ l x, e (σ l x) = σ (Equiv.swap i j l) x

theorem conj (K : IntermediateField F L) (τ : L →ₐ[K] AlgebraicClosure L)
    (e : L ≃ₐ[F] L) (he : ∀ x ∈ K, e x ∈ K) :
    ∃ τ' : L →ₐ[K] AlgebraicClosure L, ∀ x,
      τ' x = algebraMap L (AlgebraicClosure L) x ↔
      τ (e x) = algebraMap L (AlgebraicClosure L) (e x) := by
  let ι := IsScalarTower.toAlgHom F L (AlgebraicClosure L)
  obtain ⟨g, hg⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (E := AlgebraicClosure L) (ι.comp e.symm.toAlgHom)
  have ge (x : L) : g (algebraMap L (AlgebraicClosure L) (e x)) =
      algebraMap L (AlgebraicClosure L) x := by
    change g.domRestrict L (e x) = ι x
    change g.domRestrict L = _ at hg
    rw [hg, AlgHom.comp_apply]
    exact congrArg ι (e.symm_apply_apply x)
  refine ⟨{ toRingHom := g.toRingHom.comp (τ.toRingHom.comp e.toRingHom)
            commutes' := ?_ }, ?_⟩
  · intro x
    have h : τ (e x) = algebraMap L (AlgebraicClosure L) (e x) := τ.commutes ⟨_, he x x.2⟩
    change g (τ (e x)) = algebraMap L (AlgebraicClosure L) x
    rw [h, ge]
  · intro x
    exact (iff_of_eq (congrArg (fun y ↦ g (τ (e x)) = y) (ge x).symm)).trans
      g.injective.eq_iff

theorem recovery [CharZero L] (σ : Fin m → E →ₐ[F] L) (hs : ⨆ i, (σ i).fieldRange = ⊤)
    (K : IntermediateField F L) [FiniteDimensional K L] (hdeg : Module.finrank K L ≤ m)
    (hsym : Symmetric σ K) (H : IntermediateField F L) (hKH : K ≤ H) (p : Fin m)
    (hp : (σ p).fieldRange ≤ H) : H = ⊤ := by
  classical
  have hc : Fintype.card (L →ₐ[K] AlgebraicClosure L) ≤ m := by
    rw [AlgHom.card_of_splits K L _ (fun _ ↦ IsAlgClosed.splits _)]
    exact hdeg
  let ι := IsScalarTower.toAlgHom K L (AlgebraicClosure L)
  let P : (L →ₐ[K] AlgebraicClosure L) → Fin m → Prop :=
    fun τ i ↦ ∀ x, τ (σ i x) = ι (σ i x)
  have swap : ∀ b i j, ∃ c, ∀ l, P c l ↔ P b (Equiv.swap i j l) := by
    intro τ i j
    obtain ⟨e, he, hσ⟩ := hsym i j
    obtain ⟨τ', hτ'⟩ := conj K τ e he
    refine ⟨τ', fun l ↦ forall_congr' fun x ↦ ?_⟩
    rw [← hσ l x]
    exact hτ' _
  let := (inclusion hKH).toAlgebra
  have : IsScalarTower K H L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional H L := Module.Finite.of_restrictScalars_finite K H L
  apply finrank_eq_one_iff_eq_top.mp
  rw [← AlgHom.card_of_splits H L (AlgebraicClosure L) (fun _ ↦ IsAlgClosed.splits _),
    Fintype.card_eq_one_iff]
  refine ⟨IsScalarTower.toAlgHom H L (AlgebraicClosure L), fun ψ ↦ ?_⟩
  let τ : L →ₐ[K] AlgebraicClosure L :=
    { ψ.toRingHom with commutes' := fun x ↦ ψ.commutes ⟨x, hKH x.2⟩ }
  have h := all_fixed hc P ι (fun _ _ ↦ rfl) swap τ p
    (fun x ↦ ψ.commutes ⟨σ p x, hp ⟨x, rfl⟩⟩)
  have htop : (⊤ : IntermediateField F L) ≤
      (τ.restrictScalars F).fieldEqualizer (ι.restrictScalars F) := by
    rw [← hs]
    refine iSup_le fun i ↦ ?_
    rintro _ ⟨x, rfl⟩
    exact h i x
  exact AlgHom.ext fun x ↦ htop (show x ∈ (⊤ : IntermediateField F L) from trivial)

end P0096.SmallDegree

namespace P0096.SmallDegree

/-- Existence of a general-type image with symmetric composite field
and degree at most the number of points on the generic fibre. -/
def SmallDegreePowers : Prop :=
  ∀ (k F E : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Field E] [Algebra k F]
    [Algebra F E], (⊤ : IntermediateField k F).FG → GeneralType F E →
    ∃ m : ℕ, 2 ≤ m ∧ ∀ (L : Type) [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
      (σ : Fin m → E →ₐ[F] L), ⨆ i, (σ i).fieldRange = ⊤ →
      (∀ i, (σ i).fieldRange.LinearDisjoint ↥(⨆ l : Fin m, ⨆ _ : l < i, (σ l).fieldRange)) →
      ∃ W : IntermediateField k L, GeneralType k W ∧
        let K := IntermediateField.adjoin F (W : Set L)
        FiniteDimensional K L ∧ Module.finrank K L ≤ m ∧ Symmetric σ K

theorem fiberedPowers_of_smallDegree (h : SmallDegreePowers) : FiberedPowers := by
  intro k F E _ _ _ _ _ _ _ hfg hG
  obtain ⟨m, hm, h'⟩ := h k F E hfg hG
  refine ⟨m, hm, ?_⟩
  intro L _ _ _ _ σ hσ hdis
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨W, hg, hfin, hd, hsym⟩ := h' L σ hσ hdis
  refine ⟨W, hg, fun i l ↦ ?_⟩
  rw [recovery σ hσ (IntermediateField.adjoin F (W : Set L)) hd hsym _
    (IntermediateField.adjoin.mono _ _ _ Set.subset_union_left) l
    (fun _ hx ↦ IntermediateField.subset_adjoin _ _ (Or.inr hx))]
  exact fun _ _ ↦ trivial

end P0096.SmallDegree
