module

public import Formalized.P0111.Gluing
public import Formalized.Common.Hyperimaginary.Simple
import Formalized.Common.Hyperimaginary.Small
import Formalized.Vendor.PaperLib.GroupTheory.NeumannSeparation

/-!
# P0111: points and lines with few conjugates

Let `𝕄` be a graph with a geometry `Ω`, and let `X` be a set of hyperimaginaries of `𝕄`.

* `P0111.Geometry.bddElems X`: the set of all points and lines that have only a small number of
  conjugates over `X`. It is strong (`P0111.Geometry.strongIn_bddElems`).
* `P0111.Geometry.bddElems_subset_cl`: if the automorphisms that fix the small set `P` of points and
  lines also fix `X`, then `bddElems X` is contained in the closure of `P`.
* `P0111.Geometry.exists_mem_fixGroup_finite_orbit`: a version of Neumann's lemma. In particular
  the elements of `bddElems X` have only finitely many conjugates over `X`, if `X` is small
  (`P0111.Geometry.finite_orbit`).
* `P0111.Geometry.code z`: an imaginary that is fixed by the same automorphisms as `z`.
-/

@[expose] public section

namespace P0111

open Finset Str FirstOrder FirstOrder.Language MulAction

open scoped FirstOrder.Language.AutGroup Pointwise

/-- A set of points and lines is small if its closure is small. -/
instance Str.small_cl {Ω : Type 1} {S : Str Ω} {P : Set Ω} [hS : Fact (S.Good Set.univ)]
    [Small.{0} P] : Small.{0} (S.cl P) := by
  have h₁ : S.cl P ⊆ ⋃ F : {F : Finset Ω // (F : Set Ω) ⊆ P}, (S.hull Set.univ F.1 : Set Ω) :=
    fun z hz => by
      obtain ⟨F, hF, hz⟩ := hS.out.mem_cl_iff.1 hz
      exact Set.mem_iUnion.2 ⟨⟨F, hF⟩, hz⟩
  have h₂ : Small.{0} {F : Finset Ω // (F : Set Ω) ⊆ P} := by
    refine small_of_injective (f := fun F => ({z | z.1 ∈ F.1} : Set P)) fun F F' h => ?_
    refine Subtype.ext (Finset.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
    · exact (Set.ext_iff.1 h ⟨z, F.2 (mem_coe.2 hz)⟩).1 hz
    · exact (Set.ext_iff.1 h ⟨z, F'.2 (mem_coe.2 hz)⟩).2 hz
  exact small_subset h₁

namespace Geometry

variable {𝕄 Ω : Type 1} [Language.graph.Structure 𝕄] [Geometry 𝕄 Ω]

local notation "𝓢" => Geometry.str (𝕄 := 𝕄) (Ω := Ω)

local notation "G" => 𝕄 ≃[Language.graph] 𝕄

instance : Fact ((𝓢).Good Set.univ) := ⟨good⟩

variable {X Y : Set (Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄)} {P Q : Set Ω} {z : Ω}

/-- The set of all points and lines that have only a small number of conjugates over `X`. -/
def bddElems (Ω : Type 1) [Geometry 𝕄 Ω]
    (X : Set (Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄)) : Set Ω :=
  {z | Small.{0} (orbit (fixGroup X) z)}

theorem mem_bddElems : z ∈ bddElems Ω X ↔ Small.{0} (orbit (fixGroup X) z) := Iff.rfl

theorem bddElems_mono (h : fixGroup Y ≤ fixGroup X) : bddElems Ω X ⊆ bddElems Ω Y := fun z hz => by
  rw [mem_bddElems] at hz ⊢
  refine small_subset (t := orbit (fixGroup Y) z) (s := orbit (fixGroup X) z) ?_
  rintro _ ⟨σ, rfl⟩
  exact ⟨⟨σ, h σ.2⟩, rfl⟩

theorem small_orbit_of_forall {K : Subgroup G} (h : ∀ σ ∈ K, σ • z = z) :
    Small.{0} (orbit K z) := by
  have : orbit K z ⊆ {z} := by
    rintro _ ⟨σ, rfl⟩
    exact h σ σ.2
  exact small_subset this

theorem subset_bddElems (h : fixGroup X ≤ fix 𝕄 P) : P ⊆ bddElems Ω X := fun _ hz =>
  small_orbit_of_forall fun _ hσ => mem_fix.1 (h hσ) _ hz

/-- The set `bddElems X` is strong. -/
theorem strongIn_bddElems (X : Set (Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄)) :
    (𝓢).StrongIn Set.univ (bddElems Ω X) := by
  classical
  have hS : (𝓢).Good Set.univ := good
  refine strongIn_of_forall_finset (Set.subset_univ _) fun F hF =>
    ⟨(𝓢).hull Set.univ F, fun z hz => ?_, coe_subset.2 (hS.subset_hull (Set.subset_univ _)),
      hS.strongIn_hull (Set.subset_univ _)⟩
  refine small_orbit_of_small (K := fixGroup X ⊓ fix 𝕄 (F : Set Ω)) (I := (F : Set Ω))
    (y := fun w => w.1) (fun w => hF w.2)
    (fun σ hσ h => ⟨hσ, mem_fix.2 fun w hw => h ⟨w, hw⟩⟩) ?_
  have h₁ : orbit (fixGroup X ⊓ fix 𝕄 (F : Set Ω) : Subgroup G) z ⊆ (𝓢).hull Set.univ F := by
    rintro _ ⟨σ, rfl⟩
    have h₂ : (σ : G) • F = F := by
      rw [← coe_inj, coe_smul_finset]
      exact smul_eq_of_mem_fix σ.2.2 subset_rfl
    have h₃ := hull_smul (σ : G) F
    have h₄ : (σ : G) • z ∈ (σ : G) • (𝓢).hull Set.univ F := smul_mem_smul_finset (mem_coe.1 hz)
    rw [← h₃, h₂] at h₄
    exact mem_coe.2 h₄
  exact small_subset h₁

theorem cl_subset_bddElems (h : fixGroup X ≤ fix 𝕄 P) : (𝓢).cl P ⊆ bddElems Ω X :=
  cl_subset (strongIn_bddElems X) (subset_bddElems h)

/-- If the automorphisms that fix the small set `P` also fix `X`, then `bddElems X` is contained in
the closure of `P`. -/
theorem bddElems_subset_cl [Small.{0} P] (h : fix 𝕄 P ≤ fixGroup X) :
    bddElems Ω X ⊆ (𝓢).cl P := by
  intro z hz
  by_contra hzP
  have hQ : Small.{0} (orbit (fixGroup X) z) := hz
  -- a copy of `z` over the closure of `P` outside the orbit
  have hsub : (𝓢).cl P ⊆ (𝓢).cl (insert z P) := cl_mono (Set.subset_insert z P)
  obtain ⟨σ, hσ, hfree⟩ := exists_free (𝕄 := 𝕄) (strongIn_cl (𝓢) (insert z P))
    (strongIn_cl (𝓢) (P ∪ orbit (fixGroup X) z)) (strongIn_cl (𝓢) P) hsub
    (cl_mono Set.subset_union_left)
  have h₁ : σ • z ∈ σ • (𝓢).cl (insert z P) :=
    Set.smul_mem_smul_set (subset_cl _ _ (Set.mem_insert z P))
  have h₂ : σ • z ∈ (𝓢).cl (P ∪ orbit (fixGroup X) z) := by
    refine subset_cl _ _ (.inr ⟨⟨σ, h (fix_anti (subset_cl (𝓢) P) hσ)⟩, rfl⟩)
  have h₃ : σ • z ∈ (𝓢).cl P := hfree.inter ▸ ⟨h₁, h₂⟩
  have h₄ := mem_fix.1 hσ _ h₃
  rw [smul_left_cancel_iff] at h₄
  exact hzP (h₄ ▸ h₃)

theorem small_bddElems [Small.{0} P] (h : fix 𝕄 P ≤ fixGroup X) : Small.{0} (bddElems Ω X) :=
  small_subset (bddElems_subset_cl h)

theorem bddElems_eq_cl [Small.{0} P] (h : fixGroup X = fix 𝕄 P) : bddElems Ω X = (𝓢).cl P :=
  (bddElems_subset_cl h.ge).antisymm (cl_subset_bddElems h.le)

/-- The set `bddElems X` for conjugates of `X`. -/
theorem smul_bddElems (σ : G) : σ • bddElems Ω X = bddElems Ω (σ • X) := by
  have key : ∀ (σ : G) (X : Set (Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄)),
      σ • bddElems Ω X ⊆ bddElems Ω (σ • X) := by
    rintro σ X _ ⟨z, hz, rfl⟩
    have hz : Small.{0} (orbit (fixGroup X) z) := hz
    have h₁ : orbit (fixGroup (σ • X)) (σ • z) ⊆ (fun w => σ • w) '' orbit (fixGroup X) z := by
      rintro _ ⟨τ, rfl⟩
      refine ⟨(σ⁻¹ * (τ : G) * σ) • z, ⟨⟨σ⁻¹ * τ * σ, fun e he => ?_⟩, rfl⟩, ?_⟩
      · have h₂ : (τ : G) • σ • e = σ • e := τ.2 _ (Set.smul_mem_smul_set he)
        change (σ⁻¹ * (τ : G) * σ) • e = e
        rw [mul_smul, mul_smul, h₂, inv_smul_smul]
      · change σ • (σ⁻¹ * (τ : G) * σ) • z = (τ : G) • σ • z
        rw [mul_smul, mul_smul, smul_inv_smul]
    exact small_subset h₁
  refine (key σ X).antisymm ?_
  have h := key σ⁻¹ (σ • X)
  rwa [inv_smul_smul, Set.smul_set_subset_iff_subset_inv_smul_set, inv_inv] at h

theorem smul_bddElems_of_mem {σ : G} (hσ : σ ∈ fixGroup X) :
    σ • bddElems Ω X = bddElems Ω X := by
  have h : σ • X = X := by
    ext e
    constructor
    · rintro ⟨e, he, rfl⟩
      change σ • e ∈ X
      rwa [show σ • e = e from hσ e he]
    · exact fun he => ⟨e, he, hσ e he⟩
  rw [smul_bddElems, h]

/-! ### Neumann's lemma -/

/-- **Neumann's lemma.** Let `X`, `P` and `Q` be small. Some automorphism over `X` moves all
elements of `P` that have infinitely many conjugates over `X` out of `Q`. -/
theorem exists_mem_fixGroup_finite_orbit
    (X : Set (Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄)) [Small.{0} X] (P Q : Set Ω)
    [Small.{0} P] [Small.{0} Q] :
    ∃ σ ∈ fixGroup X, ∀ p ∈ P, σ • p ∈ Q → (orbit (fixGroup X) p).Finite := by
  classical
  let P' : Set Ω := {p ∈ P | (orbit (fixGroup X) p).Infinite}
  have hP' : Small.{0} P' := small_subset (Set.sep_subset P _)
  obtain ⟨σ, hσ, h⟩ := exists_mem_fixGroup_of_finite (𝕄 := 𝕄) X (I := P' × Q)
    (fun p σ => σ • p.1.1 ≠ p.2.1) (U := fun p => {p.1.1}) (V := fun p => {p.2.1})
    (fun _ => Set.finite_singleton _) (fun _ => Set.finite_singleton _)
    (fun p σ τ h h' => by rwa [h' _ rfl]) (fun p σ ρ h h' h'' => h (by
      rw [mul_smul, ← h' _ rfl] at h''
      exact (smul_left_cancel_iff ρ).1 (h''.trans (by rw [h' _ rfl])))) fun s => by
      obtain ⟨σ, hdisj⟩ := @PaperLib.MulAction.exists_disjoint_smul_of_infinite_orbit_on
        (fixGroup X) Ω _ _ ((fun p : P' × Q => (p.1 : Ω)) '' s)
        ((fun p : P' × Q => (p.2 : Ω)) '' s) (by
          rintro _ ⟨p, -, rfl⟩
          exact p.1.2.2) (s.finite_toSet.image _) (s.finite_toSet.image _)
      refine ⟨σ, σ.2, fun p hp hpq => ?_⟩
      exact Set.disjoint_left.1 hdisj ⟨p.1, ⟨p, hp, rfl⟩, hpq⟩ ⟨p, hp, rfl⟩
  refine ⟨σ, hσ, fun p hp hpQ => ?_⟩
  by_contra hinf
  exact h (⟨p, hp, hinf⟩, ⟨σ • p, hpQ⟩) rfl

/-- The elements of `bddElems X` have only finitely many conjugates over `X`, if `X` is small. -/
theorem finite_orbit [Small.{0} X] (hz : z ∈ bddElems Ω X) : (orbit (fixGroup X) z).Finite := by
  have hz : Small.{0} (orbit (fixGroup X) z) := hz
  obtain ⟨σ, hσ, h⟩ := exists_mem_fixGroup_finite_orbit X {z} (orbit (fixGroup X) z)
  exact h z rfl ⟨⟨σ, hσ⟩, rfl⟩

/-- Every finite subset of `bddElems X` is contained in a finite subset that is invariant under all
automorphisms over `X`, if `X` is small. -/
theorem exists_finset_invariant [Small.{0} X] [DecidableEq Ω] {F : Finset Ω}
    (hF : (F : Set Ω) ⊆ bddElems Ω X) : ∃ F' : Finset Ω, F ⊆ F' ∧ (F' : Set Ω) ⊆ bddElems Ω X ∧
      ∀ σ ∈ fixGroup X, σ • F' = F' := by
  have hfin : (⋃ z ∈ F, orbit (fixGroup X) z).Finite :=
    F.finite_toSet.biUnion fun z hz => finite_orbit (hF hz)
  have hinv : ∀ σ ∈ fixGroup X, ∀ z ∈ hfin.toFinset, σ • z ∈ hfin.toFinset := fun σ hσ z hz => by
    rw [Set.Finite.mem_toFinset, Set.mem_iUnion₂] at hz ⊢
    obtain ⟨w, hw, τ, rfl⟩ := hz
    exact ⟨w, hw, ⟨σ, hσ⟩ * τ, mul_smul σ (τ : G) w⟩
  refine ⟨hfin.toFinset, fun z hz => ?_, fun z hz => ?_, fun σ hσ => ?_⟩
  · exact hfin.mem_toFinset.2 (Set.mem_biUnion hz (mem_orbit_self z))
  · rw [Set.Finite.coe_toFinset, Set.mem_iUnion₂] at hz
    obtain ⟨w, hw, τ, rfl⟩ := hz
    rw [← smul_bddElems_of_mem τ.2]
    exact Set.smul_mem_smul_set (hF hw)
  · refine eq_of_subset_of_card_le (fun z hz => ?_) (card_smul_finset σ _).ge
    obtain ⟨w, hw, rfl⟩ := mem_smul_finset.1 hz
    exact hinv σ hσ w hw

/-! ### Codes -/

/-- If a group `K` of automorphisms contains all automorphisms that fix the elements of a finite set
`F` of points and lines, then `K` is the stabilizer of an imaginary. -/
theorem exists_isImaginary {F : Set Ω} (hF : F.Finite) {K : Subgroup G} (h : fix 𝕄 F ≤ K) :
    ∃ e : Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄, e.IsImaginary ∧
      ∀ σ : G, σ • e = e ↔ σ ∈ K := by
  classical
  have := nonempty (𝕄 := 𝕄) (Ω := Ω)
  choose T hT using exists_support (𝕄 := 𝕄) (Ω := Ω)
  have hfin : (⋃ z ∈ F, (T z : Set 𝕄)).Finite := hF.biUnion fun z _ => (T z).finite_toSet
  have hhom : ∀ (k : ℕ) (a b : Fin k → 𝕄), Language.graph.SameType a b →
      ∃ σ : 𝕄 ≃[Language.graph] 𝕄, ∀ i, σ (a i) = b i := fun k a b hab =>
    (isMonster (𝕄 := 𝕄) (Ω := Ω)).exists_equiv_of_sameType (Cardinal.lift_mk_lt_lift_univ _) hab
  obtain ⟨n, t, ht⟩ := hfin.fin_param
  refine exists_isImaginary_smul_eq_iff (finite_completeType (Ω := Ω)) hhom (J := Fin n) t K
    fun σ hσ => h (mem_fix.2 fun z hz => hT z σ fun x hx => ?_)
  have hx' : x ∈ Set.range t := ht.2 ▸ Set.mem_biUnion hz hx
  obtain ⟨j, rfl⟩ := hx'
  exact hσ j

theorem exists_code (z : Ω) : ∃ e : Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄,
    e.IsImaginary ∧ ∀ σ : G, σ • e = e ↔ σ • z = z :=
  exists_isImaginary (Set.finite_singleton z) (K := stabilizer G z) fun _ hσ =>
    mem_fix.1 hσ z rfl

/-- An imaginary that is fixed by the same automorphisms as `z`. -/
noncomputable def code (𝕄 : Type 1) {Ω : Type 1} [Language.graph.Structure 𝕄] [Geometry 𝕄 Ω]
    (z : Ω) : Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄 := (exists_code (𝕄 := 𝕄) z).choose

theorem isImaginary_code (z : Ω) : (code 𝕄 z).IsImaginary := (exists_code z).choose_spec.1

theorem smul_code_eq_iff {σ : G} : σ • code 𝕄 z = code 𝕄 z ↔ σ • z = z :=
  (exists_code z).choose_spec.2 σ

theorem fixGroup_code (P : Set Ω) : fixGroup (code 𝕄 '' P) = fix 𝕄 P := by
  ext σ
  rw [mem_fix, mem_fixGroup_iff]
  exact Set.forall_mem_image.trans (forall₂_congr fun z _ => smul_code_eq_iff)

/-- An element `z` belongs to `bddElems X` if and only if its code belongs to `bdd X`. -/
theorem code_mem_bdd_iff : code 𝕄 z ∈ bdd X ↔ z ∈ bddElems Ω X := by
  rw [mem_bdd_iff]
  constructor <;> intro h
  · refine small_orbit_of_small (I := Unit) (y := fun _ => code 𝕄 z) (K := stabilizer G z)
      (fun _ => h) (fun σ _ hσ => smul_code_eq_iff.1 (hσ ())) (small_orbit_of_forall fun _ h => h)
  · refine small_orbit_of_small (I := Unit) (y := fun _ => z) (K := stabilizer G (code 𝕄 z))
      (fun _ => h) (fun σ _ hσ => smul_code_eq_iff.2 (hσ ())) ?_
    have : orbit (stabilizer G (code 𝕄 z)) (code 𝕄 z) ⊆ {code 𝕄 z} := by
      rintro _ ⟨σ, rfl⟩
      exact σ.2
    exact small_subset this

/-! ### Sets of elements of `𝕄` -/

theorem fixGroup_ofSet (W : Set 𝕄) :
    fixGroup (Hyperimaginary.ofSet Language.graph W) = fix 𝕄 (pt '' W : Set Ω) := by
  ext σ
  rw [mem_fix]
  refine fixesAll_ofSet_iff.trans ?_
  refine Iff.trans ?_ Set.forall_mem_image.symm
  exact forall₂_congr fun x _ => by rw [smul_pt, pt_injective.eq_iff]

/-- Every small set of hyperimaginaries is fixed by the automorphisms that fix a small set of points
and lines. -/
theorem exists_fix_le (X : Set (Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄)) [Small.{0} X] :
    ∃ W : Set 𝕄, Small.{0} W ∧ fix 𝕄 (pt '' W : Set Ω) ≤ fixGroup X := by
  refine ⟨⋃ e : X, Set.range e.1.rep, inferInstance, fun σ hσ e he => ?_⟩
  rw [← fixGroup_ofSet] at hσ
  have hσ := fixesAll_ofSet_iff.1 hσ
  refine (Hyperimaginary.map_congr (τ := .refl _ 𝕄) fun i => ?_).trans e.map_refl
  exact hσ _ (Set.mem_iUnion.2 ⟨⟨e, he⟩, i, rfl⟩)

end Geometry

end P0111
