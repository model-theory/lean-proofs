module

public import Formalized.P0111.FiniteOrbits
public import Formalized.P0111.Ample
public import Formalized.Common.Hyperimaginary.CanonicalBaseOver
import Formalized.Common.Hyperimaginary.Small

/-!
# P0111: canonical bases

Let `𝕄` be a graph with a geometry `Ω`. This file shows that every element `a` of `𝕄` has a
canonical base over every small set `B` of hyperimaginaries
(`P0111.Geometry.exists_isCanonicalBaseOver`).

Let `D` be the least base of `a` over the set of all points and lines with few conjugates over `B`.
The canonical base consists of all hyperimaginaries that are fixed by the group `stab a D` of the
automorphisms `σ` that map `D` onto itself and for which `σ a` and `a` are conjugate over `D`. The
elements of `D` have only finitely many images under this group
(`P0111.Geometry.finite_orbit_minBase`), and so `stab a D` is determined by the hyperimaginaries
that it fixes.

* `P0111.Geometry.sameLascarTypeOver`: elements that are conjugate over a strong set `D` have the
  same Lascar type over every set of hyperimaginaries that is fixed by the automorphisms over `D`.
-/

@[expose] public section

namespace P0111

open Finset Str FirstOrder FirstOrder.Language MulAction

open scoped FirstOrder.Language.AutGroup Pointwise

namespace Geometry

variable {𝕄 Ω : Type 1} [Language.graph.Structure 𝕄] [Geometry 𝕄 Ω]

local notation "𝓢" => Geometry.str (𝕄 := 𝕄) (Ω := Ω)

local notation "G" => 𝕄 ≃[Language.graph] 𝕄

variable {X Y S C B : Set (Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄)} {D F : Set Ω} {z : Ω}

/-! ### Lascar types -/

theorem smul_pt_eq_iff {σ τ : G} {x y : 𝕄} :
    σ • (pt x : Ω) = τ • pt y ↔ σ x = τ y := by
  rw [smul_pt, smul_pt, pt_injective.eq_iff]

/-- **Lascar types.** Let `D` be a small strong set such that the automorphisms over `D` fix `C`. If
`a` and `a'` are conjugate over `D`, then they have the same Lascar type over `C`. -/
theorem sameLascarTypeOver [Small.{0} D] (hD : (𝓢).StrongIn Set.univ D)
    (hDC : fix 𝕄 D ≤ fixGroup C) {a a' : 𝕄} {ρ₀ : G} (hρ₀ : ρ₀ ∈ fix 𝕄 D) (h : ρ₀ a' = a) :
    SameLascarTypeOver C (fun _ : Fin 1 => a) fun _ => a' := by
  have hS : (𝓢).Good Set.univ := good
  intro E hE hsmall
  have hE' : ∀ σ ∈ fix 𝕄 D, ∀ x y : 𝕄, E (fun _ => x) (fun _ => y) →
      E (fun _ => σ x) fun _ => σ y := fun σ hσ x y h => hE σ (hDC hσ) _ _ h
  set z : Ω := pt a with hz
  set A := (𝓢).cl (insert z D) with hA
  have hzA : z ∈ A := subset_cl _ _ (Set.mem_insert z D)
  have hDA : D ⊆ A := (Set.subset_insert z D).trans (subset_cl _ _)
  have hAst : (𝓢).StrongIn Set.univ A := strongIn_cl _ _
  -- representatives of all classes
  let Q : Set Ω := Set.range fun q : Quotient E => pt (q.out 0)
  set B₁ := (𝓢).cl (D ∪ {z, pt a'} ∪ Q) with hB₁
  have hB₁st : (𝓢).StrongIn Set.univ B₁ := strongIn_cl _ _
  have hDB₁ : D ⊆ B₁ := (Set.subset_union_left.trans Set.subset_union_left).trans (subset_cl _ _)
  obtain ⟨σ₁, hσ₁, hfree₁⟩ := exists_free (𝕄 := 𝕄) hAst hB₁st hD hDA hDB₁
  obtain ⟨σ₂, hσ₂, hfree₂⟩ := exists_free (𝕄 := 𝕄) hAst (strongIn_cl (𝓢) (B₁ ∪ σ₁ • A)) hD hDA
    (hDB₁.trans (Set.subset_union_left.trans (subset_cl _ _)))
  have hsA : Small.{0} A := inferInstance
  -- two free copies are equivalent
  have h₁ : E (fun _ => σ₁ a) fun _ => σ₂ a := by
    have h₂ := hfree₂.mono_right hS hB₁st hDB₁ (Set.subset_union_left.trans (subset_cl _ _))
    obtain ⟨ρ, hρ, h₃, h₄⟩ := exists_smul_eq_of_free hfree₁.symm (one_mem _)
      (mul_mem hσ₂ (inv_mem hσ₁)) (by
        rw [one_smul, mul_smul, inv_smul_smul]
        exact h₂.symm)
    have hq : E (fun _ => σ₁ a) (Quotient.mk E fun _ => σ₁ a).out :=
      E.symm (Quotient.mk_out (s := E) _)
    have hq' : (Quotient.mk E fun _ => σ₁ a).out =
        fun _ => (Quotient.mk E fun _ => σ₁ a).out 0 := funext fun i => congrArg _ (Fin.eq_zero i)
    rw [hq'] at hq
    have h₅ := hE' ρ hρ _ _ hq
    have h₆ : ρ ((Quotient.mk E fun _ => σ₁ a).out 0) = (Quotient.mk E fun _ => σ₁ a).out 0 := by
      have := h₃ (pt ((Quotient.mk E fun _ => σ₁ a).out 0)) (subset_cl _ _ (.inr ⟨_, rfl⟩))
      exact smul_pt_eq_iff.1 this
    have h₇ : ρ (σ₁ a) = σ₂ a := by
      have := h₄ _ (Set.smul_mem_smul_set hzA)
      rw [mul_smul, inv_smul_smul, smul_pt, smul_pt, smul_pt, pt_injective.eq_iff] at this
      exact this
    rw [h₆, h₇] at h₅
    exact E.trans hq (E.symm h₅)
  -- every conjugate of `a` in `B₁` is equivalent to a free copy
  have key : ∀ x : 𝕄, pt x ∈ B₁ → ∀ ρ ∈ fix 𝕄 D, ρ x = a → E (fun _ => x) fun _ => σ₁ a := by
    intro x hx ρ hρ hxa
    have hA' : ρ⁻¹ • A = (𝓢).cl (insert (pt x) D) := by
      rw [hA, smul_cl, Set.smul_set_insert, smul_eq_of_mem_fix (inv_mem hρ) subset_rfl, hz, ← hxa,
        smul_pt, aut_inv_apply_self]
    have hxA : pt x ∈ ρ⁻¹ • A := hA' ▸ subset_cl _ _ (Set.mem_insert _ D)
    have h₂ : (𝓢).Free D (ρ⁻¹ • A) (σ₁ • A) := by
      refine hfree₁.symm.mono_left hS (strongIn_smul.2 hAst) ?_ ?_
      · rw [hA']
        exact (Set.subset_insert _ D).trans (subset_cl _ _)
      · rw [hA']
        exact cl_subset hB₁st (Set.insert_subset hx hDB₁)
    have h₃ : (𝓢).Free D (σ₁ • A) (σ₂ • A) := by
      refine (hfree₂.mono_right hS (strongIn_smul.2 hAst) hfree₁.subset_left
        (Set.subset_union_right.trans (subset_cl _ _))).symm
    obtain ⟨g, hg, h₄, h₅⟩ := exists_smul_eq_of_free h₂ (mul_mem hσ₁ hρ)
      (mul_mem hσ₂ (inv_mem hσ₁)) (by
        rw [mul_smul, smul_inv_smul, mul_smul, inv_smul_smul]
        exact h₃)
    have h₆ : g x = σ₁ a := by
      have := smul_pt_eq_iff.1 (h₄ _ hxA)
      rw [this, aut_mul_apply, hxa]
    have h₇ : g (σ₁ a) = σ₂ a := by
      have := h₅ _ (Set.smul_mem_smul_set hzA)
      rw [mul_smul, inv_smul_smul, smul_pt, smul_pt, smul_pt, pt_injective.eq_iff] at this
      exact this
    have h₈ := hE' g⁻¹ (inv_mem hg) _ _ h₁
    have h₉ : g⁻¹ (σ₁ a) = x := by rw [← h₆, aut_inv_apply_self]
    have h₁₀ : g⁻¹ (σ₂ a) = σ₁ a := by rw [← h₇, aut_inv_apply_self]
    rwa [h₉, h₁₀] at h₈
  refine E.trans (key a ?_ 1 (one_mem _) rfl) (E.symm (key a' ?_ ρ₀ hρ₀ h))
  · exact subset_cl _ _ (.inl (.inr (.inl rfl)))
  · exact subset_cl _ _ (.inl (.inr (.inr rfl)))

/-! ### The stabilizer of a base -/

/-- The automorphisms `σ` that map `D` onto itself and for which `σ • z` is conjugate to `z` over
the set `D`. -/
def stab (z : Ω) (D : Set Ω) : Subgroup (𝕄 ≃[Language.graph] 𝕄) where
  carrier := {σ | σ • D = D ∧ ∃ ρ ∈ fix 𝕄 D, (ρ * σ) • z = z}
  one_mem' := ⟨one_smul _ D, 1, one_mem _, by rw [mul_one, one_smul]⟩
  mul_mem' := by
    rintro σ τ ⟨hσ, ρ, hρ, h⟩ ⟨hτ, ρ', hρ', h'⟩
    refine ⟨by rw [mul_smul, hτ, hσ], ρ * (σ * ρ' * σ⁻¹), mul_mem hρ (mem_fix.2 fun x hx => ?_), ?_⟩
    · have h₁ : σ⁻¹ • x ∈ D := by rwa [← Set.mem_smul_set_iff_inv_smul_mem, hσ]
      rw [mul_smul, mul_smul, mem_fix.1 hρ' _ h₁, smul_inv_smul]
    · have h₁ : ρ * (σ * ρ' * σ⁻¹) * (σ * τ) = ρ * σ * (ρ' * τ) := by
        simp only [mul_assoc, inv_mul_cancel_left]
      rw [h₁, mul_smul, h', h]
  inv_mem' := by
    rintro σ ⟨hσ, ρ, hρ, h⟩
    refine ⟨by rw [inv_smul_eq_iff, hσ], σ⁻¹ * ρ⁻¹ * σ, mem_fix.2 fun x hx => ?_, ?_⟩
    · have h₁ : σ • x ∈ D := hσ ▸ Set.smul_mem_smul_set hx
      rw [mul_smul, mul_smul, mem_fix.1 (inv_mem hρ) _ h₁, inv_smul_smul]
    · rw [mul_assoc, mul_inv_cancel, mul_one, ← mul_inv_rev, inv_smul_eq_iff, h]

theorem fix_le_stab (z : Ω) (D : Set Ω) : fix 𝕄 D ≤ stab z D := fun σ hσ =>
  ⟨smul_eq_of_mem_fix hσ subset_rfl, σ⁻¹, inv_mem hσ, by rw [inv_mul_cancel, one_smul]⟩

/-- The elements of a least base have finitely many images under its stabilizer. -/
theorem finite_orbit_stab [Small.{0} D] (hD : (𝓢).StrongIn Set.univ D)
    (hmin : (𝓢).minBase z D = D) {d : Ω} (hd : d ∈ D) : (orbit (stab (𝕄 := 𝕄) z D) d).Finite := by
  rw [← hmin] at hd
  refine (finite_orbit_minBase (𝕄 := 𝕄) hD hd).subset ?_
  rintro _ ⟨⟨σ, hσ, ρ, hρ, h⟩, rfl⟩
  refine ⟨ρ * σ, h, ?_, ?_⟩
  · rw [mul_smul, hσ, smul_eq_of_mem_fix hρ subset_rfl]
  · rw [hmin] at hd
    rw [mul_smul]
    exact mem_fix.1 hρ _ (hσ ▸ Set.smul_mem_smul_set hd)

/-- The automorphisms that act on the finite set `F` like an element of `K` and for which `σ • z`
is conjugate to `z` over `F`. Here `F` is invariant under `K`. -/
def approx (z : Ω) (K : Subgroup (𝕄 ≃[Language.graph] 𝕄)) (F : Set Ω)
    (hF : ∀ κ ∈ K, κ • F = F) : Subgroup (𝕄 ≃[Language.graph] 𝕄) where
  carrier := {σ | (∃ κ ∈ K, ∀ x ∈ F, σ • x = κ • x) ∧ σ ∈ stab z F}
  one_mem' := ⟨⟨1, one_mem _, fun _ _ => rfl⟩, one_mem _⟩
  mul_mem' := by
    rintro σ τ ⟨⟨κ, hκ, h⟩, hσ⟩ ⟨⟨κ', hκ', h'⟩, hτ⟩
    refine ⟨⟨κ * κ', mul_mem hκ hκ', fun x hx => ?_⟩, mul_mem hσ hτ⟩
    rw [mul_smul, mul_smul, h' x hx]
    exact h _ (hF κ' hκ' ▸ Set.smul_mem_smul_set hx)
  inv_mem' := by
    rintro σ ⟨⟨κ, hκ, h⟩, hσ⟩
    refine ⟨⟨κ⁻¹, inv_mem hκ, fun x hx => ?_⟩, inv_mem hσ⟩
    have hx' : κ⁻¹ • x ∈ F := hF κ⁻¹ (inv_mem hκ) ▸ Set.smul_mem_smul_set hx
    rw [inv_smul_eq_iff, h _ hx', smul_inv_smul]

/-- The set of all hyperimaginaries that are fixed by the group `K`. -/
def fixedBy (K : Subgroup (𝕄 ≃[Language.graph] 𝕄)) :
    Set (Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄) := {e | ∀ σ ∈ K, σ • e = e}

/-- **The stabilizer of a least base is closed**: it consists of all automorphisms that fix all
hyperimaginaries that it fixes. -/
theorem fixGroup_fixedBy_stab [Small.{0} D] (hD : (𝓢).StrongIn Set.univ D)
    (hmin : (𝓢).minBase z D = D) :
    fixGroup (fixedBy (stab (𝕄 := 𝕄) z D)) = stab z D := by
  classical
  set K := stab (𝕄 := 𝕄) z D with hK
  refine le_antisymm (fun σ hσ => ?_) fun σ hσ e he => he σ hσ
  -- finite invariant sets
  have hfin : ∀ T : Finset Ω, (T : Set Ω) ⊆ D → ∃ F : Set Ω, F.Finite ∧ (T : Set Ω) ⊆ F ∧ F ⊆ D ∧
      ∀ κ ∈ K, κ • F = F := fun T hT => by
    refine ⟨⋃ x ∈ T, orbit K x, T.finite_toSet.biUnion fun x hx =>
      finite_orbit_stab hD hmin (hT hx), fun x hx => Set.mem_biUnion hx (mem_orbit_self x),
      Set.iUnion₂_subset fun x hx => ?_, fun κ hκ => ?_⟩
    · rintro _ ⟨κ, rfl⟩
      exact κ.2.1 ▸ Set.smul_mem_smul_set (hT hx)
    · rw [Set.smul_set_iUnion₂]
      refine Set.iUnion₂_congr fun x _ => ?_
      exact smul_orbit (⟨κ, hκ⟩ : K) x
  -- the automorphism `σ` belongs to the finite approximations of the group
  have happ : ∀ (F : Set Ω) (hF : ∀ κ ∈ K, κ • F = F), F.Finite → F ⊆ D →
      σ ∈ approx z K F hF := fun F hF hFfin hFD => by
    obtain ⟨e, -, he⟩ := exists_isImaginary (F := insert z F) (hFfin.insert z)
      (K := approx z K F hF) fun τ hτ => by
        have hτF : τ ∈ fix 𝕄 F := fix_anti (Set.subset_insert z F) hτ
        exact ⟨⟨1, one_mem _, fun x hx => (mem_fix.1 hτF x hx).trans (one_smul _ x).symm⟩,
          fix_le_stab z F hτF⟩
    refine (he σ).1 (hσ e fun κ hκ => (he κ).2 ⟨⟨κ, hκ, fun _ _ => rfl⟩, hF κ hκ, ?_⟩)
    obtain ⟨-, ρ, hρ, h⟩ := hκ
    exact ⟨ρ, fix_anti hFD hρ, h⟩
  have hmem : ∀ τ ∈ fixGroup (fixedBy K), (∀ (F : Set Ω) (hF : ∀ κ ∈ K, κ • F = F), F.Finite →
      F ⊆ D → τ ∈ approx z K F hF) → ∀ x ∈ D, τ • x ∈ D := fun τ _ h x hx => by
    obtain ⟨F, hF₁, hF₂, hF₃, hF₄⟩ := hfin {x} (by simpa using hx)
    obtain ⟨⟨κ, hκ, h'⟩, -⟩ := h F hF₄ hF₁ hF₃
    have hxF : x ∈ F := hF₂ (by simp)
    rw [h' x hxF]
    exact hF₃ (hF₄ κ hκ ▸ Set.smul_mem_smul_set hxF)
  refine ⟨Set.Subset.antisymm ?_ fun x hx => ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hmem σ hσ happ x hx
  · rw [Set.mem_smul_set_iff_inv_smul_mem]
    exact hmem σ⁻¹ (inv_mem hσ) (fun F hF h₁ h₂ => inv_mem (happ F hF h₁ h₂)) x hx
  · -- conjugation over `D` by compactness
    obtain ⟨ρ, -, hρ⟩ := exists_mem_fixGroup_smul_eq (𝕄 := 𝕄) ∅ (A := insert (σ • z) D)
      (h := fun x => if x = σ • z then z else x) fun T hT => by
        obtain ⟨F, hF₁, hF₂, hF₃, hF₄⟩ := hfin (T.erase (σ • z)) fun x hx => by
          obtain ⟨hne, hx⟩ := mem_erase.1 (mem_coe.1 hx)
          exact (hT (mem_coe.2 hx)).resolve_left hne
        obtain ⟨-, -, ρ, hρ, h⟩ := happ F hF₄ hF₁ hF₃
        refine ⟨ρ, fun e he => absurd he (Set.notMem_empty e), fun x hx => ?_⟩
        split_ifs with hxz
        · rw [hxz, ← mul_smul, h]
        · exact mem_fix.1 hρ x (hF₂ (mem_coe.2 (mem_erase.2 ⟨hxz, hx⟩)))
    have hρz : (ρ * σ) • z = z := by
      rw [mul_smul, hρ _ (Set.mem_insert _ D), ite_eq_left rfl]
    refine ⟨ρ, mem_fix.2 fun x hx => ?_, hρz⟩
    rw [hρ x (Set.mem_insert_of_mem _ hx)]
    split_ifs with hxz
    · -- in this case `x = σ • z` belongs to `D`, and then `z` is fixed by `σ`
      obtain ⟨F, hF₁, hF₂, hF₃, hF₄⟩ := hfin {x} (by simpa using hx)
      obtain ⟨-, -, τ, hτ, h⟩ := happ F hF₄ hF₁ hF₃
      rw [mul_smul, ← hxz, mem_fix.1 hτ x (hF₂ (by simp))] at h
      exact h.symm
    · rfl

/-! ### Sets of hyperimaginaries with few conjugates -/

theorem bddElems_congr (h : fixGroup X = fixGroup Y) : bddElems Ω X = bddElems Ω Y :=
  (bddElems_mono h.ge).antisymm (bddElems_mono h.le)

section Bdd

variable [Small.{0} B]

theorem exists_small_eq (Ω : Type 1) [Geometry 𝕄 Ω] (hX : X ⊆ bdd B) :
    ∃ X₀ ⊆ bdd B, Small.{0} X₀ ∧ fixGroup X₀ = fixGroup X := by
  have := nonempty (𝕄 := 𝕄) (Ω := Ω)
  obtain ⟨X₀, h₁, h₂, h₃⟩ := exists_small_fixesAll_iff (isMonster (𝕄 := 𝕄) (Ω := Ω)) hX
  exact ⟨X₀, h₁, h₂, Subgroup.ext fun σ => (h₃ σ).symm⟩

theorem bddElems_subset_of_subset_bdd (hX : X ⊆ bdd B) : bddElems Ω X ⊆ bddElems Ω B := by
  obtain ⟨X₀, h₁, h₂, h₃⟩ := exists_small_eq Ω hX
  rw [← bddElems_congr h₃]
  exact fun z hz => small_orbit_of_small (K := fixGroup X₀) (y := fun e : X₀ => e.1)
    (fun e => mem_bdd_iff.1 (h₁ e.2)) (fun σ _ h e he => h ⟨e, he⟩) hz

/-- The theorem `P0111.Geometry.fix_bddElems_le` for subsets of `bdd B`. -/
theorem fix_bddElems_le_of_subset_bdd (hX : X ⊆ bdd B) : fix 𝕄 (bddElems Ω X) ≤ fixGroup X := by
  obtain ⟨X₀, h₁, h₂, h₃⟩ := exists_small_eq Ω hX
  rw [← h₃, ← bddElems_congr h₃]
  exact fix_bddElems_le X₀

/-- An element `a` is independent from `B` over a subset `C` of `bdd B` if and only if
`bddElems C` is a base of `a` over `bddElems B`. -/
theorem independent_iff_isBase (hC : C ⊆ bdd B) (a : 𝕄) :
    Independent (Hyperimaginary.ofElem '' Set.range fun _ : Fin 1 => a) C B ↔
      (𝓢).IsBase (pt a) (bddElems Ω B) (bddElems Ω C) := by
  obtain ⟨C₀, h₁, h₂, h₃⟩ := exists_small_eq Ω hC
  have hBs : Small.{0} (bddElems Ω B) := small_bddElems_of_small Ω B
  set D := bddElems Ω C with hD
  have hDC₀ : bddElems Ω C₀ = D := bddElems_congr h₃
  have hDB : D ⊆ bddElems Ω B := bddElems_subset_of_subset_bdd hC
  have hDs : Small.{0} D := small_subset hDB
  have hfixD : fix 𝕄 D ≤ fixGroup C₀ := hDC₀ ▸ fix_bddElems_le C₀
  have hX : fixGroup (Hyperimaginary.ofElem '' Set.range fun _ : Fin 1 => a) =
      fix 𝕄 ({pt a} : Set Ω) := by
    rw [Set.range_const]
    exact (fixGroup_ofSet {a}).trans (by rw [Set.image_singleton])
  have e₁ : bddElems Ω ((Hyperimaginary.ofElem '' Set.range fun _ : Fin 1 => a) ∪ C₀) =
      (𝓢).cl (insert (pt a) D) := by
    refine Set.Subset.antisymm (bddElems_subset_cl ?_) (cl_subset (strongIn_bddElems _)
      (Set.insert_subset ?_ ?_))
    · rw [fixGroup_union, hX]
      exact le_inf (fix_anti (by simp)) ((fix_anti (Set.subset_insert _ D)).trans hfixD)
    · refine subset_bddElems (P := {pt a}) ?_ rfl
      rw [← hX]
      exact fixGroup_anti Set.subset_union_left
    · rw [← hDC₀]
      exact bddElems_mono (fixGroup_anti Set.subset_union_right)
  have e₂ : bddElems Ω (B ∪ C₀) = bddElems Ω B := by
    refine Set.Subset.antisymm ?_ (bddElems_mono (fixGroup_anti Set.subset_union_left))
    have h₄ := bddElems_subset_cl (Ω := Ω) (X := B ∪ C₀) (P := bddElems Ω B) (by
      rw [fixGroup_union]
      exact le_inf (fix_bddElems_le B) ((fix_anti hDB).trans hfixD))
    rwa [cl_eq_self (strongIn_bddElems B)] at h₄
  have h₄ : Independent (Hyperimaginary.ofElem '' Set.range fun _ : Fin 1 => a) C B ↔
      Independent (Hyperimaginary.ofElem '' Set.range fun _ : Fin 1 => a) C₀ B :=
    ⟨fun h => h.congr fun σ => by rw [← mem_fixGroup, ← mem_fixGroup, h₃],
      fun h => h.congr fun σ => by rw [← mem_fixGroup, ← mem_fixGroup, h₃]⟩
  rw [h₄, independent_iff_ind (Ω := Ω), e₁, e₂, hDC₀]
  rfl

end Bdd

/-! ### Existence of canonical bases -/

/-- There is only a small number of orbits of elements over a small set. -/
theorem small_quotient [Small.{0} D] {E : Setoid (Fin 1 → 𝕄)}
    (hE : ∀ x y : Fin 1 → 𝕄, (∃ ρ ∈ fix 𝕄 D, ρ ∘ x = y) → E x y) : Small.{0} (Quotient E) := by
  obtain ⟨W, hW, hWD⟩ := exists_small_support (𝕄 := 𝕄) D
  have := small_setOf_definable (L := Language.graph) W (Fin 1)
  refine small_of_injective (β := Set {Y : Set (Fin 1 → 𝕄) | W.Definable Language.graph Y})
    (f := fun q => {Y | q.out ∈ Y.1}) fun q q' h => ?_
  have h₁ : Language.graph.SameTypeOver W q.out q'.out := sameTypeOver_iff_forall_definable.2
    fun Y hY => Set.ext_iff.1 h ⟨Y, hY⟩
  obtain ⟨ρ, hρ, h₂⟩ := ((isMonster (𝕄 := 𝕄) (Ω := Ω)).sameTypeOver_iff_of_finite
    Cardinal.aleph0_lt_univ.le (Cardinal.mk_lt_univ _)).1 h₁
  have h₃ := hE _ _ ⟨ρ, hWD ρ hρ, funext h₂⟩
  rw [← q.out_eq, ← q'.out_eq]
  exact Quotient.sound h₃

/-- **Canonical bases exist.** -/
theorem exists_isCanonicalBaseOver (Ω : Type 1) [Geometry 𝕄 Ω] (a : 𝕄)
    (B : Set (Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄)) [Small.{0} B] :
    ∃ C, IsCanonicalBaseOver C (fun _ : Fin 1 => a) B := by
  have hS : (str 𝕄 : Str Ω).Good Set.univ := good
  set z : Ω := pt a with hz
  have hBst := strongIn_bddElems (Ω := Ω) B
  have hBs : Small.{0} (bddElems Ω B) := small_bddElems_of_small Ω B
  set D := (str 𝕄 : Str Ω).minBase z (bddElems Ω B) with hD
  have hbase : (str 𝕄 : Str Ω).IsBase z (bddElems Ω B) D := isBase_minBase hS hBst
  have hDst := hbase.strongIn
  have hDB := hbase.subset
  have hDs : Small.{0} D := small_subset hDB
  have hmin : (str 𝕄 : Str Ω).minBase z D = D := (minBase_eq_of_isBase hS hbase).symm
  set C := fixedBy (stab (𝕄 := 𝕄) z D) with hC
  have hCK : fixGroup C = stab z D := fixGroup_fixedBy_stab hDst hmin
  have hDC : fix 𝕄 D ≤ fixGroup C := (fix_le_stab z D).trans hCK.ge
  have hCB : C ⊆ bdd B := fun e he => by
    refine mem_bdd_of_small (Y := code 𝕄 '' bddElems Ω B) ?_ fun σ _ hσ => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact code_mem_bdd_iff.2 hx
    · rw [fixGroup_code] at hσ
      exact he σ (fix_le_stab z D (fix_anti hDB hσ))
  have hbddC : bddElems Ω C = D := by
    refine Set.Subset.antisymm ?_ fun d hd => ?_
    · have h := bddElems_subset_cl (Ω := Ω) hDC
      rwa [cl_eq_self hDst] at h
    · rw [mem_bddElems, hCK]
      have := (finite_orbit_stab (𝕄 := 𝕄) hDst hmin hd).countable.to_subtype
      infer_instance
  refine ⟨C, ⟨⟨hCB, fun e he σ hσ => he σ (hCK.ge hσ), ?_, fun σ hσ => ?_⟩, fun C' hC' e he => ?_⟩⟩
  · rw [independent_iff_isBase (Ω := Ω) hCB, hbddC]
    exact hbase
  · obtain ⟨-, ρ, hρ, h⟩ := hCK.le hσ
    rw [mul_smul, hz, smul_pt, smul_pt, pt_injective.eq_iff] at h
    exact sameLascarTypeOver hDst hDC hρ h
  · -- the least base is contained in every other base
    refine hC'.isDefinablyClosed e fun σ hσ => he σ ?_
    have hσ : σ ∈ fixGroup C' := hσ
    have hbase' := (independent_iff_isBase (Ω := Ω) hC'.subset_bdd a).1 hC'.independent
    set D' := bddElems Ω C' with hD'
    have hDD' : D ⊆ D' := minBase_subset hbase'
    have hσD' : σ • D' = D' := smul_bddElems_of_mem hσ
    have hD's : Small.{0} D' := small_subset hbase'.subset
    -- `σ a` and `a` are conjugate over `D'`
    obtain ⟨ρ, hρ, hρa⟩ : ∃ ρ ∈ fix 𝕄 D', ρ (σ a) = a := by
      let E : Setoid (Fin 1 → 𝕄) :=
        { r := fun x y => ∃ ρ ∈ fix 𝕄 D', ρ ∘ x = y
          iseqv := by
            refine ⟨fun x => ⟨1, one_mem _, rfl⟩, ?_, ?_⟩
            · rintro x _ ⟨ρ, hρ, rfl⟩
              exact ⟨ρ⁻¹, inv_mem hρ, funext fun i => aut_inv_apply_self ρ (x i)⟩
            · rintro x _ _ ⟨ρ, hρ, rfl⟩ ⟨ρ', hρ', rfl⟩
              exact ⟨ρ' * ρ, mul_mem hρ' hρ, rfl⟩ }
      have h := hC'.sameLascarTypeOver σ hσ E (by
        rintro τ hτ x _ ⟨ρ, hρ, rfl⟩
        have hτD' : τ • D' = D' := smul_bddElems_of_mem hτ
        refine ⟨τ * ρ * τ⁻¹, mem_fix.2 fun x hx => ?_, funext fun i => ?_⟩
        · have h₁ : τ⁻¹ • x ∈ D' := by rwa [← Set.mem_smul_set_iff_inv_smul_mem, hτD']
          rw [mul_smul, mul_smul, mem_fix.1 hρ _ h₁, smul_inv_smul]
        · change (τ * ρ * τ⁻¹) (τ (x i)) = τ (ρ (x i))
          rw [aut_mul_apply, aut_mul_apply, aut_inv_apply_self])
        (small_quotient (D := D') fun _ _ h => h)
      obtain ⟨ρ, hρ, h⟩ := E.symm h
      exact ⟨ρ, hρ, congrFun h 0⟩
    have hρz : (ρ * σ) • z = z := by rw [mul_smul, hz, smul_pt, smul_pt, hρa]
    refine ⟨?_, ρ, fix_anti hDD' hρ, hρz⟩
    have h₁ := smul_minBase (ρ * σ) z D'
    rw [hρz, mul_smul, mul_smul, hσD', smul_eq_of_mem_fix hρ subset_rfl,
      ← minBase_eq_of_isBase hS hbase', ← hD] at h₁
    rwa [smul_eq_of_mem_fix hρ (hσD' ▸ Set.smul_set_mono hDD')] at h₁

end Geometry

end P0111
