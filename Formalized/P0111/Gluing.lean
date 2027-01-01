module

public import Formalized.P0111.Action

/-!
# P0111: gluing over small strong sets

Let `𝕄` be a graph with a geometry `Ω`, and let `A`, `B` and `C ⊆ A ∩ B` be small strong sets of
points and lines. One can move `A` over `C` such that it becomes independent from `B` over `C`, and
the edges between the two sets can be prescribed, as long as they are fully supported by `C`
(`P0111.Geometry.exists_glue`). In particular there are copies of `A` over `C` that are free from
`B` (`P0111.Geometry.exists_free`).
-/

@[expose] public section

namespace P0111

open Finset Str FirstOrder FirstOrder.Language

open scoped FirstOrder.Language.AutGroup Pointwise

/-! ### The abstract amalgam -/

namespace Str

variable {Ω : Type*} (S : Str Ω) (C : Set Ω) (E : Ω → Ω → Prop)

/-- Two copies of the structure `S` with the relations of a glued structure. The elements of the
first copy should be outside `C`; the set `C` is contained in the second copy. There is an edge
between the element `x` of the first copy and the element `y ∉ C` of the second copy if `E x y`
holds. -/
def amalgam : Str (Ω ⊕ Ω) where
  lev := Sum.elim S.lev S.lev
  I x l := match x, l with
    | .inl x, .inl l => S.I x l
    | .inr x, .inr l => S.I x l
    | .inl x, .inr l => S.I x l ∧ l ∈ C
    | .inr x, .inl l => S.I x l ∧ x ∈ C
  R x y := match x, y with
    | .inl x, .inl y => S.R x y
    | .inr x, .inr y => S.R x y
    | .inl x, .inr y => (y ∈ C ∧ S.R x y) ∨ (y ∉ C ∧ E x y ∧ S.lev x = 0 ∧ S.lev y = 0)
    | .inr y, .inl x => (y ∈ C ∧ S.R x y) ∨ (y ∉ C ∧ E x y ∧ S.lev x = 0 ∧ S.lev y = 0)
  I_left := by
    rintro (x | x) (l | l) h
    exacts [S.I_left h, S.I_left h.1, S.I_left h.1, S.I_left h]
  I_right := by
    rintro (x | x) (l | l) h
    exacts [S.I_right h, S.I_right h.1, S.I_right h.1, S.I_right h]
  R_left := by
    rintro (x | x) (y | y) h
    · exact S.R_left h
    · exact h.elim (fun h => S.R_left h.2) fun h => h.2.2.1
    · exact h.elim (fun h => S.R_left (S.R_symm h.2)) fun h => h.2.2.2
    · exact S.R_left h
  R_symm := by
    rintro (x | x) (y | y) h
    exacts [S.R_symm h, h, h, S.R_symm h]
  R_irrefl := by
    rintro (x | x) h
    exacts [S.R_irrefl x h, S.R_irrefl x h]

open scoped Classical in
/-- The embedding of the first set into the amalgam. -/
noncomputable def toLeft (z : Ω) : Ω ⊕ Ω := if z ∈ C then .inr z else .inl z

variable {S C E} {A B : Set Ω}

theorem toLeft_of_mem {z : Ω} (hz : z ∈ C) : toLeft C z = .inr z := ite_eq_left hz

theorem toLeft_of_notMem {z : Ω} (hz : z ∉ C) : toLeft C z = .inl z := ite_eq_right hz

theorem toLeft_injective (C : Set Ω) : Function.Injective (toLeft C) := fun x y h => by
  by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
  · rw [toLeft_of_mem hx, toLeft_of_mem hy] at h
    exact Sum.inr_injective h
  · rw [toLeft_of_mem hx, toLeft_of_notMem hy] at h
    exact absurd h Sum.inr_ne_inl
  · rw [toLeft_of_notMem hx, toLeft_of_mem hy] at h
    exact absurd h Sum.inl_ne_inr
  · rw [toLeft_of_notMem hx, toLeft_of_notMem hy] at h
    exact Sum.inl_injective h

theorem isoOn_toLeft (U : Set Ω) : IsoOn S (S.amalgam C E) (toLeft C) U := by
  refine ⟨(toLeft_injective C).injOn, fun x _ => ?_, fun x _ l _ => ?_, fun x _ y _ => ?_⟩
  · by_cases hx : x ∈ C
    · rw [toLeft_of_mem hx]
      rfl
    · rw [toLeft_of_notMem hx]
      rfl
  · by_cases hx : x ∈ C <;> by_cases hl : l ∈ C
    · rw [toLeft_of_mem hx, toLeft_of_mem hl]
      rfl
    · rw [toLeft_of_mem hx, toLeft_of_notMem hl]
      exact and_iff_left hx
    · rw [toLeft_of_notMem hx, toLeft_of_mem hl]
      exact and_iff_left hl
    · rw [toLeft_of_notMem hx, toLeft_of_notMem hl]
      rfl
  · by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
    · rw [toLeft_of_mem hx, toLeft_of_mem hy]
      rfl
    · rw [toLeft_of_mem hx, toLeft_of_notMem hy, adj_comm (S := S)]
      exact ⟨fun h => h.elim And.right fun h => absurd hx h.1, fun h => .inl ⟨hx, h⟩⟩
    · rw [toLeft_of_notMem hx, toLeft_of_mem hy]
      exact ⟨fun h => h.elim And.right fun h => absurd hy h.1, fun h => .inl ⟨hy, h⟩⟩
    · rw [toLeft_of_notMem hx, toLeft_of_notMem hy]
      rfl

theorem isoOn_inr (U : Set Ω) : IsoOn S (S.amalgam C E) Sum.inr U :=
  ⟨Sum.inr_injective.injOn, fun _ _ => rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩

theorem toLeft_image_inter (hA : C ⊆ A) (hB : C ⊆ B) :
    toLeft C '' A ∩ Sum.inr '' B = Sum.inr '' C := by
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, y, hy, h⟩
    by_cases hxC : x ∈ C
    · exact ⟨x, hxC, (toLeft_of_mem hxC).symm⟩
    · rw [toLeft_of_notMem hxC] at h
      exact absurd h Sum.inr_ne_inl
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hA hx, toLeft_of_mem hx⟩, x, hB hx, rfl⟩

/-- **The amalgam is glued** from its two parts. -/
theorem glued_amalgam (hA : S.Good A) (hB : S.Good B) (hCA : S.StrongIn A C)
    (hCB : S.StrongIn B C)
    (hE : ∀ x ∈ A, x ∉ C → ∀ y ∈ B, y ∉ C → E x y → S.FullySupported C x y) :
    (S.amalgam C E).Glued (toLeft C '' A) (Sum.inr '' B) := by
  have h₁ := toLeft_image_inter hCA.subset hCB.subset
  have h₂ : toLeft C '' C = Sum.inr '' C := Set.image_congr fun z hz => toLeft_of_mem hz
  refine ⟨((isoOn_toLeft A).good_image subset_rfl).2 hA, ((isoOn_inr B).good_image subset_rfl).2 hB,
    ?_, ?_, ?_, ?_⟩
  · rw [h₁, ← h₂]
    exact ((isoOn_toLeft A).strongIn_image subset_rfl hCA.subset).2 hCA
  · rw [h₁]
    exact ((isoOn_inr B).strongIn_image subset_rfl hCB.subset).2 hCB
  · rintro (x | x) hx (l | l) hl hxl
    · refine .inl ⟨hx.resolve_right ?_, hl.resolve_right ?_⟩ <;> rintro ⟨_, _, h⟩ <;>
        exact absurd h Sum.inr_ne_inl
    · refine .inl ⟨hx.resolve_right ?_, l, hCA.subset hxl.2, toLeft_of_mem hxl.2⟩
      rintro ⟨_, _, h⟩
      exact absurd h Sum.inr_ne_inl
    · refine .inl ⟨⟨x, hCA.subset hxl.2, toLeft_of_mem hxl.2⟩, hl.resolve_right ?_⟩
      rintro ⟨_, _, h⟩
      exact absurd h Sum.inr_ne_inl
    · have key : ∀ z, .inr z ∈ toLeft C '' A ∪ Sum.inr '' B → (.inr z : Ω ⊕ Ω) ∈ Sum.inr '' B := by
        rintro z (⟨y, hy, h⟩ | h)
        · by_cases hyC : y ∈ C
          · rw [toLeft_of_mem hyC] at h
            exact ⟨y, hCB.subset hyC, h⟩
          · rw [toLeft_of_notMem hyC] at h
            exact absurd h Sum.inl_ne_inr
        · exact h
      exact .inr ⟨key x hx, key l hl⟩
  · rw [h₁]
    rintro _ ⟨x, hx, rfl⟩ hx' _ ⟨y, hy, rfl⟩ hy' hxy i hi
    have hxC : x ∉ C := fun h => hx' ⟨x, hCB.subset h, (toLeft_of_mem h).symm⟩
    have hyC : y ∉ C := fun h => hy' ⟨y, hCA.subset h, toLeft_of_mem h⟩
    rw [toLeft_of_notMem hxC] at hxy ⊢
    have hExy : E x y := hxy.elim (fun h => absurd h.1 hyC) fun h => h.2.1
    obtain ⟨l, hl, hli, hxl, hyl⟩ := hE x hx hxC y hy hyC hExy i hi
    exact ⟨.inr l, ⟨l, hl, rfl⟩, hli, ⟨hxl, hl⟩, hyl⟩

end Str

/-! ### Gluing in the geometry -/

namespace Geometry

variable {𝕄 Ω : Type 1} [Language.graph.Structure 𝕄] [Geometry 𝕄 Ω]

local notation "𝓢" => Geometry.str (𝕄 := 𝕄) (Ω := Ω)

local notation "G" => 𝕄 ≃[Language.graph] 𝕄

variable {A B C : Set Ω}

/-- **Gluing.** Let `A`, `B` and `C ⊆ A ∩ B` be small strong sets. Let `E` be a relation between the
elements of `A \ C` and of `B \ C` such that related elements are fully supported by `C`. Then some
automorphism `σ` over `C` moves `A` to a set that is independent from `B` over `C` such that, for
`x ∈ A \ C` and `y ∈ B \ C`, the points `σ • x` and `y` are adjacent if and only if `E x y`
holds. -/
theorem exists_glue [Small.{0} A] [Small.{0} B] (hA : (𝓢).StrongIn Set.univ A)
    (hB : (𝓢).StrongIn Set.univ B) (hC : (𝓢).StrongIn Set.univ C) (hCA : C ⊆ A) (hCB : C ⊆ B)
    (E : Ω → Ω → Prop)
    (hE : ∀ x ∈ A, x ∉ C → ∀ y ∈ B, y ∉ C → E x y → (𝓢).FullySupported C x y) :
    ∃ σ ∈ fix 𝕄 C, (𝓢).Ind C (σ • A) B ∧
      ∀ x ∈ A, x ∉ C → ∀ y ∈ B, y ∉ C → ((𝓢).R (σ • x) y ↔ E x y) := by
  classical
  have hS : (𝓢).Good Set.univ := good
  set T := (𝓢).amalgam C E with hT
  set V : Set (Ω ⊕ Ω) := toLeft C '' A ∪ Sum.inr '' B with hVdef
  have hglued : T.Glued (toLeft C '' A) (Sum.inr '' B) := glued_amalgam (hS.mono hA.closed)
    (hS.mono hB.closed) (hC.mono hA.closed hCA) (hC.mono hB.closed hCB) hE
  have hV : T.Good V := hglued.good
  have hinl : ∀ z, .inl z ∈ V → z ∈ A ∧ z ∉ C := by
    rintro z (⟨y, hy, h⟩ | ⟨_, _, h⟩)
    · by_cases hyC : y ∈ C
      · rw [toLeft_of_mem hyC] at h
        exact absurd h Sum.inr_ne_inl
      · rw [toLeft_of_notMem hyC] at h
        exact Sum.inl_injective h ▸ ⟨hy, hyC⟩
    · exact absurd h Sum.inr_ne_inl
  have hinr : ∀ z, .inr z ∈ V → z ∈ B := by
    rintro z (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
    · by_cases hyC : y ∈ C
      · rw [toLeft_of_mem hyC] at h
        exact Sum.inr_injective h ▸ hCB hyC
      · rw [toLeft_of_notMem hyC] at h
        exact absurd h Sum.inl_ne_inr
    · exact Sum.inr_injective h ▸ hy
  -- the map of the amalgam that belongs to an automorphism
  let k : G → Ω ⊕ Ω → Ω := fun σ => Sum.elim (σ • ·) id
  let I : Type 1 := {Z : Finset (Ω ⊕ Ω) // (Z : Set (Ω ⊕ Ω)) ⊆ V ∧ T.StrongIn V Z}
  have hI : Small.{0} I := by
    have hVs : Small.{0} V := inferInstance
    refine small_of_injective (f := fun Z : I => ({v | v.1 ∈ Z.1} : Set V)) fun Z Z' h => ?_
    refine Subtype.ext (Finset.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
    · exact (Set.ext_iff.1 h ⟨z, Z.2.1 (mem_coe.2 hz)⟩).1 hz
    · exact (Set.ext_iff.1 h ⟨z, Z'.2.1 (mem_coe.2 hz)⟩).2 hz
  let P : I → G → Prop := fun Z σ => IsoOn T 𝓢 (k σ) Z.1 ∧
    (𝓢).StrongIn Set.univ (k σ '' (Z.1 : Set (Ω ⊕ Ω))) ∧ ∀ z ∈ C, .inr z ∈ Z.1 → σ • z = z
  have hfinr : ∀ Z : I, {z | .inr z ∈ Z.1}.Finite := fun Z =>
    Z.1.finite_toSet.preimage Sum.inr_injective.injOn
  have hfinl : ∀ Z : I, {z | .inl z ∈ Z.1}.Finite := fun Z =>
    Z.1.finite_toSet.preimage Sum.inl_injective.injOn
  obtain ⟨σ, -, hσ⟩ := exists_mem_fixGroup_of_finite (𝕄 := 𝕄) (Ω := Ω) ∅ P
    (U := fun Z => {z | .inl z ∈ Z.1} ∪ {z | .inr z ∈ Z.1}) (V := fun Z => {z | .inr z ∈ Z.1})
    (fun Z => (hfinl Z).union (hfinr Z)) hfinr (fun Z σ τ h h' => by
      have hk : ∀ z ∈ (Z.1 : Set (Ω ⊕ Ω)), k τ z = k σ z := by
        rintro (z | z) hz
        exacts [h' z (.inl hz), rfl]
      refine ⟨h.1.congr hk, ?_, fun z hz hz' => (h' z (.inr hz')).trans (h.2.2 z hz hz')⟩
      rw [Set.image_congr hk]
      exact h.2.1) (fun Z σ ρ h h' => by
      have hk : ∀ z ∈ (Z.1 : Set (Ω ⊕ Ω)), k (ρ * σ) z = ρ • k σ z := by
        rintro (z | z) hz
        exacts [mul_smul ρ σ z, (h' z hz).symm]
      refine ⟨IsoOn.congr (((isoOn_smul ρ).mono (Set.subset_univ _)).comp h.1
        (Set.mapsTo_univ _ _)) hk, ?_, fun z hz hz' => ?_⟩
      · have h₁ : (fun z => ρ • k σ z) '' (Z.1 : Set (Ω ⊕ Ω)) = ρ • (k σ '' Z.1) :=
          Set.image_comp (ρ • ·) (k σ) _
        rw [Set.image_congr hk, h₁]
        exact strongIn_smul.2 h.2.1
      · rw [mul_smul, h.2.2 z hz hz']
        exact h' z hz') fun s => by
    -- a finite strong set that contains finitely many given ones
    obtain ⟨Z, hsZ, hZ⟩ : ∃ Z : Finset (Ω ⊕ Ω), (∀ Z' ∈ s, Z'.1 ⊆ Z) ∧ T.StrongIn V Z := by
      have hsub : ((s.biUnion fun Z => Z.1 : Finset (Ω ⊕ Ω)) : Set (Ω ⊕ Ω)) ⊆ V := by
        rw [coe_biUnion]
        exact Set.iUnion₂_subset fun Z _ => Z.2.1
      exact ⟨T.hull V (s.biUnion fun Z => Z.1), fun Z' hZ' =>
        (subset_biUnion_of_mem (fun Z : I => Z.1) hZ').trans (hV.subset_hull hsub),
        hV.strongIn_hull hsub⟩
    have hZgood : T.Good (Z : Set (Ω ⊕ Ω)) := hV.mono hZ.closed
    -- its part in `B` is embedded already
    have hR : T.StrongIn Z (Z ∩ Sum.inr '' B) :=
      (hZ.inter hglued.strongIn_right).mono hZ.closed Set.inter_subset_left
    have hf : IsoOn T 𝓢 (Sum.elim id id) (Sum.inr '' B) :=
      (isoOn_inr B).of_comp (IsoOn.refl 𝓢 B)
    have hfB : (Sum.elim id id : Ω ⊕ Ω → Ω) '' (Sum.inr '' B) = B := by
      rw [← Set.image_comp]
      exact Set.image_id B
    have hR' : (𝓢).StrongIn Set.univ
        ((Sum.elim id id : Ω ⊕ Ω → Ω) '' (Z ∩ Sum.inr '' B)) := by
      refine hB.trans ?_
      have h₁ := (hf.strongIn_image subset_rfl Set.inter_subset_right).2
        ((hZ.inter hglued.strongIn_right).mono hglued.strongIn_right.closed Set.inter_subset_right)
      rwa [hfB] at h₁
    obtain ⟨h, h₁, h₂, h₃⟩ := exists_extend (𝕄 := 𝕄) hZgood hR (hf.mono Set.inter_subset_right) hR'
    -- its part in `A` is moved by an automorphism
    have hLfin : {z | z ∈ A ∧ toLeft C z ∈ Z}.Finite :=
      (Z.finite_toSet.preimage (toLeft_injective C).injOn).subset fun z hz => hz.2
    have hL₀ : toLeft C '' {z | z ∈ A ∧ toLeft C z ∈ Z} = ↑Z ∩ toLeft C '' A := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx.2, x, hx.1, rfl⟩
      · rintro ⟨hz, x, hx, rfl⟩
        exact ⟨x, ⟨hx, hz⟩, rfl⟩
    have hL₁ : T.StrongIn V (↑Z ∩ toLeft C '' A) := hZ.inter hglued.strongIn_left
    have hL₂ : (𝓢).StrongIn Set.univ {z | z ∈ A ∧ toLeft C z ∈ Z} := by
      refine hA.trans (((isoOn_toLeft (C := C) (E := E) A).strongIn_image subset_rfl
        (A := {z | z ∈ A ∧ toLeft C z ∈ Z}) fun z hz => hz.1).1 ?_)
      rw [hL₀]
      exact hL₁.mono hglued.strongIn_left.closed Set.inter_subset_right
    have hL₃ : IsoOn 𝓢 𝓢 (h ∘ toLeft C) {z | z ∈ A ∧ toLeft C z ∈ Z} :=
      h₁.comp (isoOn_toLeft (C := C) (E := E) _) fun z hz => hz.2
    have hL₄ : (𝓢).StrongIn Set.univ ((h ∘ toLeft C) '' {z | z ∈ A ∧ toLeft C z ∈ Z}) := by
      rw [Set.image_comp, hL₀]
      exact h₃.trans ((h₁.strongIn_image subset_rfl Set.inter_subset_left).2
        (hL₁.mono hZ.closed Set.inter_subset_left))
    obtain ⟨σ, hσ⟩ := exists_smul_eq (𝕄 := 𝕄) hLfin.toFinset (h ∘ toLeft C)
      (by rwa [Set.Finite.coe_toFinset]) (by rwa [Set.Finite.coe_toFinset])
      (by rwa [Set.Finite.coe_toFinset])
    have hσ : ∀ z ∈ A, toLeft C z ∈ Z → σ • z = h (toLeft C z) := fun z hz hz' =>
      hσ z (hLfin.mem_toFinset.2 ⟨hz, hz'⟩)
    have hk : ∀ z ∈ Z, k σ z = h z := by
      rintro (z | z) hz
      · obtain ⟨hzA, hzC⟩ := hinl z (hZ.subset (mem_coe.2 hz))
        have := hσ z hzA (by rwa [toLeft_of_notMem hzC])
        rwa [toLeft_of_notMem hzC] at this
      · exact (h₂ _ ⟨hz, z, hinr z (hZ.subset (mem_coe.2 hz)), rfl⟩).symm
    refine ⟨σ, fun e he => absurd he (Set.notMem_empty e), fun Z' hZ' => ?_⟩
    have hk' : ∀ z ∈ (Z'.1 : Set (Ω ⊕ Ω)), k σ z = h z := fun z hz => hk z (hsZ Z' hZ' hz)
    have hsub : (Z'.1 : Set (Ω ⊕ Ω)) ⊆ Z := coe_subset.2 (hsZ Z' hZ')
    refine ⟨(h₁.mono hsub).congr hk', ?_, fun z hz hz' => ?_⟩
    · rw [Set.image_congr hk']
      exact h₃.trans ((h₁.strongIn_image subset_rfl hsub).2 (Z'.2.2.mono hZ.closed hsub))
    · have h₄ := hσ z (hCA hz) (by rw [toLeft_of_mem hz]; exact hsZ Z' hZ' hz')
      rw [h₄, toLeft_of_mem hz]
      exact (hk' _ hz').symm
  -- every finite part is contained in one of the sets
  have hpart : ∀ F : Finset (Ω ⊕ Ω), (F : Set (Ω ⊕ Ω)) ⊆ V → ∃ Z : I, F ⊆ Z.1 := fun F hF =>
    ⟨⟨T.hull V F, (hV.strongIn_hull hF).subset, hV.strongIn_hull hF⟩, hV.subset_hull hF⟩
  have hpair : ∀ x ∈ V, ∀ y ∈ V, ∃ Z : I, x ∈ Z.1 ∧ y ∈ Z.1 := fun x hx y hy => by
    obtain ⟨Z, hZ⟩ := hpart {x, y} (by
      rw [coe_pair]
      exact Set.insert_subset hx (Set.singleton_subset_iff.2 hy))
    exact ⟨Z, hZ (by simp), hZ (by simp)⟩
  have hiso : IsoOn T 𝓢 (k σ) V := by
    refine ⟨fun x hx y hy hxy => ?_, fun x hx => ?_, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
    · obtain ⟨Z, h₁, h₂⟩ := hpair x hx y hy
      exact (hσ Z).1.injOn h₁ h₂ hxy
    · obtain ⟨Z, h₁, -⟩ := hpair x hx x hx
      exact (hσ Z).1.lev x h₁
    · obtain ⟨Z, h₁, h₂⟩ := hpair x hx y hy
      exact (hσ Z).1.inc x h₁ y h₂
    · obtain ⟨Z, h₁, h₂⟩ := hpair x hx y hy
      exact (hσ Z).1.adj x h₁ y h₂
  have hσC : ∀ z ∈ C, σ • z = z := fun z hz => by
    obtain ⟨Z, h₁, -⟩ := hpair (.inr z) (.inr ⟨z, hCB hz, rfl⟩) (.inr z) (.inr ⟨z, hCB hz, rfl⟩)
    exact (hσ Z).2.2 z hz h₁
  have hkA : ∀ z ∈ A, k σ (toLeft C z) = σ • z := fun z _ => by
    by_cases hz : z ∈ C
    · rw [toLeft_of_mem hz]
      exact (hσC z hz).symm
    · rw [toLeft_of_notMem hz]
      rfl
  have himage : k σ '' V = σ • A ∪ B := by
    have h₁ : (k σ ∘ toLeft C) '' A = σ • A := Set.image_congr hkA
    rw [hVdef, Set.image_union, ← Set.image_comp, ← Set.image_comp, h₁]
    exact congrArg (σ • A ∪ ·) (Set.image_id B)
  have hmemA : ∀ z ∈ A, toLeft C z ∈ V := fun z hz => .inl ⟨z, hz, rfl⟩
  have hmemB : ∀ z ∈ B, .inr z ∈ V := fun z hz => .inr ⟨z, hz, rfl⟩
  have hinter : ∀ x ∈ A, ∀ y ∈ B, σ • x = y → x ∈ C := fun x hx y hy hxy => by
    have h₁ : toLeft C x = .inr y := hiso.injOn (hmemA x hx) (hmemB y hy)
      ((hkA x hx).trans hxy)
    by_contra hxC
    rw [toLeft_of_notMem hxC] at h₁
    exact Sum.inl_ne_inr h₁
  refine ⟨σ, mem_fix.2 hσC, ⟨strongIn_smul.2 hA, hB, ?_, ?_, ?_, ?_⟩, fun x hx hxC y hy hyC => ?_⟩
  · refine Set.Subset.antisymm ?_ fun z hz => ⟨⟨z, hCA hz, hσC z hz⟩, hCB hz⟩
    rintro _ ⟨⟨x, hx, rfl⟩, hy⟩
    have hxC := hinter x hx _ hy rfl
    change σ • x ∈ C
    rwa [hσC x hxC]
  · refine strongIn_of_forall_finset (Set.subset_univ _) fun F hF => ?_
    rw [← himage] at hF ⊢
    obtain ⟨F₀, hF₀, rfl⟩ := Finset.subset_set_image_iff.1 hF
    obtain ⟨Z, hZ⟩ := hpart F₀ hF₀
    refine ⟨k σ '' Z.1, Set.image_mono Z.2.1, ?_, (hσ Z).2.1⟩
    rw [coe_image]
    exact Set.image_mono (coe_subset.2 hZ)
  · rw [← himage]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨l, hl, rfl⟩ hxl
    refine (hglued.inc x hx l hl ((hiso.inc x hx l hl).1 hxl)).imp ?_ ?_
    · rintro ⟨⟨x', hx', rfl⟩, l', hl', rfl⟩
      rw [hkA x' hx', hkA l' hl']
      exact ⟨Set.smul_mem_smul_set hx', Set.smul_mem_smul_set hl'⟩
    · rintro ⟨⟨x', hx', rfl⟩, l', hl', rfl⟩
      exact ⟨hx', hl'⟩
  · rintro _ ⟨x, hx, rfl⟩ hxB y hy hyA hxy
    have hxC : x ∉ C := fun h => hxB (by
      change σ • x ∈ B
      rw [hσC x h]
      exact hCB h)
    have hyC : y ∉ C := fun h => hyA ⟨y, hCA h, hσC y h⟩
    have h₁ : T.R (toLeft C x) (.inr y) := by
      refine (hiso.adj _ (hmemA x hx) _ (hmemB y hy)).1 ?_
      rw [hkA x hx]
      exact hxy
    rw [toLeft_of_notMem hxC] at h₁
    have h₂ := hE x hx hxC y hy hyC (h₁.elim (fun h => absurd h.1 hyC) fun h => h.2.1)
    intro i hi
    obtain ⟨l, hl, hli, hxl, hyl⟩ := h₂ i hi
    refine ⟨l, hl, hli, ?_, hyl⟩
    have h₃ := (inc_smul (σ := σ)).2 hxl
    rwa [hσC l hl] at h₃
  · have h₁ := hiso.adj _ (hmemA x hx) _ (hmemB y hy)
    rw [hkA x hx] at h₁
    refine h₁.trans ?_
    rw [toLeft_of_notMem hxC]
    refine ⟨fun h => h.elim (fun h => absurd h.1 hyC) fun h => h.2.1, fun h => .inr ⟨hyC, h, ?_⟩⟩
    obtain ⟨l, -, -, hxl, hyl⟩ := hE x hx hxC y hy hyC h 1 one_ne_zero
    exact ⟨(𝓢).I_left hxl, (𝓢).I_left hyl⟩

/-- **Free copies.** Let `A`, `B` and `C ⊆ A ∩ B` be small strong sets. Then some automorphism over
`C` moves `A` to a set that is free from `B` over `C`. -/
theorem exists_free [Small.{0} A] [Small.{0} B] (hA : (𝓢).StrongIn Set.univ A)
    (hB : (𝓢).StrongIn Set.univ B) (hC : (𝓢).StrongIn Set.univ C) (hCA : C ⊆ A) (hCB : C ⊆ B) :
    ∃ σ ∈ fix 𝕄 C, (𝓢).Free C (σ • A) B := by
  obtain ⟨σ, hσ, h, h'⟩ := exists_glue (𝕄 := 𝕄) hA hB hC hCA hCB (fun _ _ => False)
    fun _ _ _ _ _ _ h => h.elim
  refine ⟨σ, hσ, h, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ hxB y hy hyA
  have hxC : x ∉ C := fun hxC => hxB (by
    change σ • x ∈ B
    rw [mem_fix.1 hσ x hxC]
    exact hCB hxC)
  exact fun hxy => (h' x hx hxC y hy fun hyC => hyA (h.subset_left hyC)).1 hxy

end Geometry

end P0111
