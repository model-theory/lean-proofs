module

public import Formalized.P0110.Faces
public import Formalized.P0110.Model

/-!
# P0110: independence in the generic structure

Let `S` be a rich structure on the natural numbers. The rank of a finite set `X` over a finite set
`Y` is `rkOver S X Y = rk (Y ∪ X) - rk Y`. If `D` is strong and `rkOver S X (D ∪ Y) = rkOver S X D`,
then one can think of `X` and `Y` as independent over `D`.

* `P0110.Rich.exists_free`, `P0110.Rich.exists_free_rk`: every finite set has a conjugate over `D`
  that is independent from a given finite set.
* `P0110.isFace_of_rkOver_eq`: if `X` and `Y` are independent over `D`, then the closure of
  `D ∪ X ∪ Y` is a face with the vertices `cl (D ∪ X)` and `cl (D ∪ Y)`.
* `P0110.Rich.independence`: the independence theorem. It follows from the amalgam of three faces.
* `P0110.Rich.exists_common`: if `A` and `B` are independent over `D`, and `τ 0, τ 1, …` are
  automorphisms over `D`, then for arbitrarily many indices `i` there are automorphisms `σ i` over
  `D` such that `σ i` agrees with `τ i` on `B`, and all `σ i` agree with each other on `A`.
-/

@[expose] public section

namespace P0110

open Finset PLS

variable {S : PLS ℕ}

/-- The rank of `X` over `Y` in the structure `S`. -/
noncomputable def rkOver (S : PLS ℕ) (X Y : Finset ℕ) : ℤ :=
  S.rk Set.univ (Y ∪ X) - S.rk Set.univ Y

/-! ### Elementary properties of the rank -/

section Rank

variable (hS : S.Good Set.univ) {D X Y Y' : Finset ℕ} {σ : Equiv.Perm ℕ} {E : Set ℕ}

include hS

theorem rkOver_nonneg : 0 ≤ rkOver S X Y :=
  sub_nonneg.2 (hS.rk_mono (Set.subset_univ _) subset_union_left)

/-- The rank is invariant under automorphisms. -/
theorem rkOver_image (hσ : σ ∈ S.autFix E) (X Y : Finset ℕ) :
    rkOver S (X.image σ) (Y.image σ) = rkOver S X Y := by
  rw [rkOver, ← image_union, rk_image_perm hS hσ, rk_image_perm hS hσ, rkOver]

/-- The rank over a larger set is not larger. -/
theorem rkOver_anti (h : Y ⊆ Y') : rkOver S X Y' ≤ rkOver S X Y := by
  have h₁ := hS.rk_submodular (X := Y') (Y := Y ∪ X) (Set.subset_univ _) (Set.subset_univ _)
  have h₂ := hS.rk_mono (X := Y) (Y := Y' ∩ (Y ∪ X)) (Set.subset_univ _)
    (subset_inter h subset_union_left)
  rw [← union_assoc, union_eq_left.2 h] at h₁
  rw [rkOver, rkOver]
  linarith

/-- The rank over a set is the rank over its closure. -/
theorem rkOver_cl (X Y : Finset ℕ) : rkOver S X (S.cl Set.univ Y) = rkOver S X Y := by
  have h := hS.rk_cl_union (X := Y) (Y := ∅) (Set.subset_univ _) (Set.subset_univ _)
  rw [union_empty, union_empty] at h
  rw [rkOver, rkOver, hS.rk_cl_union (Set.subset_univ _) (Set.subset_univ _), h]

omit hS in
/-- Independence is symmetric. -/
theorem rkOver_comm (h : rkOver S X (D ∪ Y) = rkOver S X D) :
    rkOver S Y (D ∪ X) = rkOver S Y D := by
  rw [rkOver, rkOver] at *
  rw [union_right_comm]
  linarith

/-- If `X` and `Y` are independent over the strong set `D`, then the closures of `D ∪ X` and `D ∪ Y`
meet in `D`, and the closure of `D ∪ Y ∪ X` is a face with these two closures as vertices. -/
theorem isFace_of_rkOver_eq (hD : S.StrongIn Set.univ D)
    (h : rkOver S X (D ∪ Y) = rkOver S X D) :
    S.cl Set.univ (D ∪ X) ∩ S.cl Set.univ (D ∪ Y) = D ∧
      S.IsFace (S.cl Set.univ (D ∪ Y ∪ X)) (S.cl Set.univ (D ∪ X)) (S.cl Set.univ (D ∪ Y)) := by
  have hu (Z : Finset ℕ) := Set.subset_univ (Z : Set ℕ)
  have hX := hS.strongIn_cl (hu (D ∪ X))
  have hY := hS.strongIn_cl (hu (D ∪ Y))
  have hZ := hS.strongIn_cl (hu (D ∪ Y ∪ X))
  have hXs := hS.subset_cl (hu (D ∪ X))
  have hYs := hS.subset_cl (hu (D ∪ Y))
  have hDs : D ⊆ S.cl Set.univ (D ∪ X) ∩ S.cl Set.univ (D ∪ Y) :=
    subset_inter (subset_union_left.trans hXs) (subset_union_left.trans hYs)
  have hsub : D ∪ Y ∪ X ⊆ S.cl Set.univ (D ∪ X) ∪ S.cl Set.univ (D ∪ Y) :=
    union_subset (hYs.trans subset_union_right)
      ((subset_union_right.trans hXs).trans subset_union_left)
  rw [rkOver, rkOver, hS.rk_eq hD, rk, rk, rk] at h
  -- the two closures meet in `D`
  have hinter : S.cl Set.univ (D ∪ X) ∩ S.cl Set.univ (D ∪ Y) = D := by
    obtain ⟨W, hW, hWc, hle, -⟩ := hS.submodular hX.1 hY.1
    have h₁ := hS.rk_le hWc (hsub.trans hW)
    rw [rk] at h₁
    by_contra hne
    have := hD.2 _ (hX.1.inter hY.1) (Finset.ssubset_iff_subset_ne.2 ⟨hDs, Ne.symm hne⟩)
    omega
  refine ⟨hinter, hS.inK_cl (hu _), ?_, ?_, fun W hW hWs => ?_, ?_⟩
  · exact (hS.strongIn_iff hZ (hS.cl_mono (hu _)
      (union_subset_union_left subset_union_left))).2 hX
  · exact (hS.strongIn_iff hZ (hS.cl_mono (hu _) subset_union_left)).2 hY
  · exact hS.rk_le (hW.trans hZ.1) (hsub.trans hWs)
  · rw [hinter]
    linarith

end Rank

/-! ### Extension -/

/-- Let `f` be an isomorphism from a strong set `G` onto a strong subset of `W`, and let `h` be an
isomorphism from `W` onto a strong set. Then the map `h ∘ f` on `G` extends to an automorphism. -/
theorem Rich.exists_aut_comp (hS : Rich S) {Y : Type*} [DecidableEq Y] {T : PLS Y} {G : Finset ℕ}
    {W : Finset Y} {f : ℕ → Y} {h : Y → ℕ} (hG : S.StrongIn Set.univ G) (hf : IsoOn S T f G)
    (hh : IsoOn T S h W) (hW : S.StrongIn Set.univ (W.image h))
    (hfW : T.StrongIn W (G.image f)) :
    ∃ σ ∈ S.autFix ∅, (∀ x ∈ G, σ x = h (f x)) ∧ G.image σ = (G.image f).image h := by
  have hstr : S.StrongIn Set.univ (G.image (h ∘ f)) := by
    rw [← image_image]
    refine hS.good.strongIn_trans hW ?_
    rw [coe_image]
    exact (hh.strongIn_image subset_rfl hfW.subset).2 hfW
  obtain ⟨σ, hσ, hσG⟩ := hS.exists_aut hG
    (hh.comp hf fun x hx => hfW.subset (mem_coe.2 (mem_image_of_mem f hx))) hstr
  refine ⟨σ, hσ, hσG, ?_⟩
  rw [image_image]
  exact image_congr fun x hx => hσG x hx

/-- **Free extension.** Let `D` be a strong subset of the strong sets `A` and `B`. Then `A` has a
conjugate over `D` that forms a free amalgam with `B`. -/
theorem Rich.exists_free (hS : Rich S) {D A B : Finset ℕ} (hD : S.StrongIn Set.univ D)
    (hA : S.StrongIn Set.univ A) (hB : S.StrongIn Set.univ B) (hDA : D ⊆ A) (hDB : D ⊆ B) :
    ∃ σ ∈ S.autFix D, A.image σ ∩ B = D ∧ S.StrongIn Set.univ (A.image σ ∪ B) ∧
      S.δ (A.image σ ∪ B) + S.δ D = S.δ A + S.δ B ∧
      ∀ x ∈ A.image σ \ D, ∀ y ∈ B \ D, ¬ S.Rel x y := by
  have hG := hS.good
  -- the copies of `A` and `B`
  set f₁ : ℕ → ℕ × Bool := fun x => (x, decide (x ∉ D)) with hf₁
  set f₂ : ℕ → ℕ × Bool := fun x => (x, false) with hf₂
  have i₁ : Function.Injective f₁ := fun x y h => congrArg Prod.fst h
  have i₂ : Function.Injective f₂ := fun x y h => congrArg Prod.fst h
  have e₁ : ∀ x ∈ D, f₁ x = f₂ x := fun x hx => by simp [hf₁, hf₂, hx]
  have e₂ : ∀ x y, f₁ x = f₂ y → x ∈ D := fun x y h => by simpa [hf₁, hf₂] using congrArg Prod.snd h
  obtain ⟨T, h₁, h₂, hK, s₁, s₂, hδ, hrel⟩ := exists_amalgam (g := id) (hG.inK A hA.1)
    (hG.inK B hB.1) ((hG.strongIn_iff hA hDA).2 hD) (IsoOn.refl S D)
    (by rw [image_id]; exact (hG.strongIn_iff hB hDB).2 hD) i₁.injOn i₂.injOn e₁
    fun x _ y _ => e₂ x y
  set W := A.image f₁ ∪ B.image f₂ with hW
  -- the amalgam is embedded over `B`
  have hfst : (B.image f₂).image Prod.fst = B := by
    rw [image_image]
    exact image_id
  obtain ⟨h, k₁, k₂, k₃⟩ := hS.extend' (f := Prod.fst) hK s₂
    (by rw [coe_image]; exact h₂.of_comp (IsoOn.refl S B)) (hfst.symm ▸ hB)
  have hhB : ∀ x ∈ B, h (f₂ x) = x := fun x hx => k₂ _ (mem_image_of_mem f₂ hx)
  have hhD : ∀ x ∈ D, h (f₁ x) = x := fun x hx => by rw [e₁ x hx, hhB x (hDB hx)]
  have hAW : ∀ x ∈ A, f₁ x ∈ W := fun x hx => mem_union_left _ (mem_image_of_mem f₁ hx)
  have hBW : ∀ x ∈ B, f₂ x ∈ W := fun x hx => mem_union_right _ (mem_image_of_mem f₂ hx)
  obtain ⟨σ, hσ, hσA, himage⟩ := hS.exists_aut_comp hA h₁ k₁ k₃ s₁
  have hunion : A.image σ ∪ B = W.image h := by
    rw [hW, image_union, himage]
    congr 1
    rw [image_image]
    exact ((image_congr fun x hx => hhB x hx).trans image_id).symm
  have hcommon : ∀ x ∈ A, ∀ y ∈ B, σ x = y → x ∈ D := fun x hx y hy e => by
    rw [hσA x hx, ← hhB y hy] at e
    exact e₂ x y (k₁.injOn (hAW x hx) (hBW y hy) e)
  refine ⟨σ, mem_autFix_iff.2 ⟨hσ, fun x hx => (hσA x (hDA hx)).trans (hhD x hx)⟩, ?_, hunion ▸ k₃,
    ?_, ?_⟩
  · ext y
    simp only [mem_inter, mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      have := hcommon x hx _ hy rfl
      rwa [hσA x hx, hhD x this]
    · intro hy
      exact ⟨⟨y, hDA hy, (hσA y (hDA hy)).trans (hhD y hy)⟩, hDB hy⟩
  · rw [hunion, k₁.δ_image subset_rfl, hδ]
  · intro _ hσx y hy hr
    obtain ⟨hx', hxD⟩ := mem_sdiff.1 hσx
    obtain ⟨hy, hyD⟩ := mem_sdiff.1 hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    rw [hσA x hx, ← hhB y hy, k₁.rel_iff (hAW x hx) (hBW y hy)] at hr
    rcases hrel _ _ hr with ⟨-, h'⟩ | ⟨h', -⟩
    · obtain ⟨z, -, hz⟩ := mem_image.1 h'
      obtain rfl : z = y := congrArg Prod.fst hz
      exact hyD (e₂ z z hz)
    · obtain ⟨z, -, hz⟩ := mem_image.1 h'
      have hxD' := e₂ x z hz.symm
      exact hxD (by rwa [hσA x hx, hhD x hxD'])

/-- Every finite set `A` has a conjugate over the strong set `D` that is independent from a given
finite set `B` over `D`. -/
theorem Rich.exists_free_rk (hS : Rich S) {D : Finset ℕ} (hD : S.StrongIn Set.univ D)
    (A B : Finset ℕ) :
    ∃ σ ∈ S.autFix D, rkOver S (A.image σ) (D ∪ B) = rkOver S A D := by
  have hG := hS.good
  have hu (Z : Finset ℕ) := Set.subset_univ (Z : Set ℕ)
  have hA := hG.subset_cl (hu (D ∪ A))
  have hB := hG.subset_cl (hu (D ∪ B))
  obtain ⟨σ, hσ, -, h₂, h₃, -⟩ := hS.exists_free hD (hG.strongIn_cl (hu (D ∪ A)))
    (hG.strongIn_cl (hu (D ∪ B))) (subset_union_left.trans hA) (subset_union_left.trans hB)
  refine ⟨σ, hσ, ?_⟩
  -- the closure of the union
  have key : S.cl Set.univ (D ∪ B ∪ A.image σ) =
      (S.cl Set.univ (D ∪ A)).image σ ∪ S.cl Set.univ (D ∪ B) := by
    refine (hG.cl_subset h₂ (union_subset (hB.trans subset_union_right) ?_)).antisymm
      (union_subset ?_ (hG.cl_mono (hu _) subset_union_left))
    · exact (image_subset_image (subset_union_right.trans hA)).trans subset_union_left
    · rw [← cl_image_perm hG hσ, image_union, image_eq_of_mem_autFix hσ subset_rfl]
      exact hG.cl_mono (hu _) (union_subset_union_left subset_union_left)
  rw [rkOver, rkOver, rk, key, rk, rk, hG.rk_eq hD]
  linarith

/-! ### The independence theorem -/

/-- Gluing of three subsets of one structure. The first and the second one overlap along the
identity, and so do the first and the third one. The second and the third one overlap along the
automorphism `ρ`. -/
theorem exists_glue_three {Ω Y : Type*} (S : PLS Ω) {V₀ V₁ V₂ : Set Ω} {f₀ f₁ f₂ : Ω → Y}
    (i₀ : Set.InjOn f₀ V₀) (i₁ : Set.InjOn f₁ V₁) (i₂ : Set.InjOn f₂ V₂) {ρ : Equiv.Perm Ω}
    {D : Set Ω} (hρ : ρ ∈ S.autFix D) (h₀₁ : ∀ x ∈ V₀, ∀ y ∈ V₁, f₀ x = f₁ y → x = y)
    (h₀₂ : ∀ x ∈ V₀, ∀ y ∈ V₂, f₀ x = f₂ y → x = y)
    (h₁₂ : ∀ x ∈ V₁, ∀ y ∈ V₂, f₁ x = f₂ y → x = ρ y) :
    ∃ T : PLS Y, IsoOn S T f₀ V₀ ∧ IsoOn S T f₁ V₁ ∧ IsoOn S T f₂ V₂ ∧
      ∀ x y, T.Rel x y → (x ∈ f₀ '' V₀ ∧ y ∈ f₀ '' V₀) ∨ (x ∈ f₁ '' V₁ ∧ y ∈ f₁ '' V₁) ∨
        (x ∈ f₂ '' V₂ ∧ y ∈ f₂ '' V₂) := by
  let V : Option Bool → Set Ω := fun r => match r with
    | none => V₀
    | some false => V₁
    | some true => V₂
  let f : Option Bool → Ω → Y := fun r => match r with
    | none => f₀
    | some false => f₁
    | some true => f₂
  have hinj : ∀ r, Set.InjOn (f r) (V r) := by
    rintro (_ | _ | _)
    exacts [i₀, i₁, i₂]
  -- the pieces overlap along automorphisms
  have key : ∀ r t, ∃ τ ∈ S.autFix ∅, ∀ x ∈ V r, ∀ y ∈ V t, f r x = f t y → x = τ y := by
    have hρ' : ρ ∈ S.autFix ∅ := autFix_anti (Set.empty_subset D) hρ
    rintro (_ | _ | _) (_ | _ | _)
    · exact ⟨1, one_mem _, fun x hx y hy h => i₀ hx hy h⟩
    · exact ⟨1, one_mem _, h₀₁⟩
    · exact ⟨1, one_mem _, h₀₂⟩
    · exact ⟨1, one_mem _, fun x hx y hy h => (h₀₁ y hy x hx h.symm).symm⟩
    · exact ⟨1, one_mem _, fun x hx y hy h => i₁ hx hy h⟩
    · exact ⟨ρ, hρ', h₁₂⟩
    · exact ⟨1, one_mem _, fun x hx y hy h => (h₀₂ y hy x hx h.symm).symm⟩
    · exact ⟨ρ⁻¹, inv_mem hρ', fun x hx y hy h => by simp [h₁₂ y hy x hx h.symm]⟩
    · exact ⟨1, one_mem _, fun x hx y hy h => i₂ hx hy h⟩
  obtain ⟨T, hT, hrel⟩ := exists_glue (fun _ => S) V f hinj
    (fun r t x hx y hy h => by
      obtain ⟨τ, hτ, hrt⟩ := key r t
      rw [hrt x hx y hy h, hτ.1])
    (fun r t x hx x' hx' y hy y' hy' h h' => by
      obtain ⟨τ, hτ, hrt⟩ := key r t
      rw [hrt x hx y hy h, hrt x' hx' y' hy' h', hτ.2.1]
      exact id)
    (fun r t x hx x' hx' y hy y' hy' h h' => by
      obtain ⟨τ, hτ, hrt⟩ := key r t
      rw [hrt x hx y hy h, hrt x' hx' y' hy' h', hτ.2.2.1]
      exact id)
  refine ⟨T, hT none, hT (some false), hT (some true), fun x y h => ?_⟩
  obtain ⟨_ | _ | _, h⟩ := hrel x y h
  exacts [.inl h, .inr (.inl h), .inr (.inr h)]

theorem image_inter_image {Ω Ω' Y : Type*} [DecidableEq Y] {F C : Finset Ω} {G : Finset Ω'}
    {f : Ω → Y} {g : Ω' → Y} (hCF : C ⊆ F) (h : ∀ x ∈ C, ∃ y ∈ G, g y = f x)
    (h' : ∀ x ∈ F, ∀ y ∈ G, f x = g y → x ∈ C) : F.image f ∩ G.image g = C.image f := by
  ext z
  simp only [mem_inter, mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, y, hy, e⟩
    exact ⟨x, h' x hx y hy e.symm, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hCF hx, rfl⟩, h x hx⟩

/-- Copies of three sets `G₀`, `G₁`, `G₂` in the set `ℕ × ℕ`. The first copy is `x ↦ (x, 0)`. The
copies overlap exactly on `V₁`, on `V₂`, and on the sets `P₁` and `P₂`, which are identified by the
permutation `ρ`. -/
theorem exists_copies {D V₁ V₂ P₁ P₂ : Finset ℕ} {ρ : Equiv.Perm ℕ} (hρ : ∀ x ∈ D, ρ x = x)
    (hP : P₂.image ρ = P₁) (m₀ : V₁ ∩ V₂ = D) (m₁ : P₁ ∩ V₁ = D) (m₂ : P₂ ∩ V₂ = D) :
    ∃ f₁ f₂ : ℕ → ℕ × ℕ, f₁.Injective ∧ f₂.Injective ∧ (∀ x ∈ V₁, f₁ x = (x, 0)) ∧
      (∀ x ∈ V₂, f₂ x = (x, 0)) ∧ (∀ x ∈ P₂, f₂ x = f₁ (ρ x)) ∧
      (∀ x y, (x, 0) = f₁ y → x = y ∧ y ∈ V₁) ∧ (∀ x y, (x, 0) = f₂ y → x = y ∧ y ∈ V₂) ∧
      ∀ x y, f₁ x = f₂ y → x = ρ y ∧ x ∈ P₁ ∧ y ∈ P₂ := by
  have h₀ : ∀ x, x ∈ V₁ → x ∈ V₂ → x ∈ D := fun x h h' => m₀ ▸ mem_inter.2 ⟨h, h'⟩
  have h₁ : ∀ x ∈ D, x ∈ P₁ ∧ x ∈ V₁ := fun x h => mem_inter.1 (m₁ ▸ h)
  have h₂ : ∀ x ∈ D, x ∈ P₂ ∧ x ∈ V₂ := fun x h => mem_inter.1 (m₂ ▸ h)
  have h₃ : ∀ x ∈ P₂, ρ x ∈ P₁ := fun x hx => hP ▸ mem_image_of_mem ρ hx
  have h₄ : ∀ x, ρ x ∈ P₁ → x ∈ P₂ := fun x hx => by
    obtain ⟨y, hy, e⟩ := mem_image.1 (hP ▸ hx : ρ x ∈ P₂.image ρ)
    rwa [← ρ.injective e]
  have h₅ : ∀ x ∈ P₂, ρ x ∈ V₁ → x ∈ D := fun x hx h => by
    have : ρ x ∈ D := m₁ ▸ mem_inter.2 ⟨h₃ x hx, h⟩
    rwa [← ρ.injective (hρ _ this)]
  have h₆ : ∀ x ∈ P₂, x ∈ V₂ → x ∈ D := fun x h h' => m₂ ▸ mem_inter.2 ⟨h, h'⟩
  clear m₀ m₁ m₂ hP
  refine ⟨fun x => (x, if x ∈ V₁ then 0 else if x ∈ P₁ then 1 else 2),
    fun x => if x ∈ V₂ then (x, 0) else (ρ x, if x ∈ P₂ then 1 else 3),
    fun x y h => congrArg Prod.fst h, fun x y h => ?_, fun x hx => by simp [hx],
    fun x hx => by simp [hx], fun x hx => ?_, fun x y h => ?_, fun x y h => ?_, fun x y h => ?_⟩
  · have := ρ.injective (a₁ := x) (a₂ := y)
    dsimp only at h
    split_ifs at h <;> grind
  · by_cases hxD : x ∈ D
    · simp [hρ x hxD, (h₁ x hxD).2, (h₂ x hxD).2]
    · have a₁ : x ∉ V₂ := fun h => hxD (h₆ x hx h)
      have a₂ : ρ x ∉ V₁ := fun h => hxD (h₅ x hx h)
      simp [a₁, a₂, hx, h₃ x hx]
  · dsimp only at h
    split_ifs at h <;> grind
  · dsimp only at h
    split_ifs at h <;> grind
  · dsimp only at h
    split_ifs at h <;> grind

/-- The amalgam of three faces that are given as subsets of one structure. -/
theorem exists_faces {D V₁ V₂ P₁ P₂ G₀ G₁ G₂ : Finset ℕ} {ρ : Equiv.Perm ℕ} (hρ : ρ ∈ S.autFix D)
    (hP : P₂.image ρ = P₁) (m₀ : V₁ ∩ V₂ = D) (m₁ : P₁ ∩ V₁ = D) (m₂ : P₂ ∩ V₂ = D)
    (F₀ : S.IsFace G₀ V₁ V₂) (F₁ : S.IsFace G₁ P₁ V₁) (F₂ : S.IsFace G₂ P₂ V₂) :
    ∃ (T : PLS (ℕ × ℕ)) (f₁ f₂ : ℕ → ℕ × ℕ) (W : Finset (ℕ × ℕ)),
      (∀ x ∈ V₁, f₁ x = (x, 0)) ∧ (∀ x ∈ V₂, f₂ x = (x, 0)) ∧ (∀ x ∈ P₂, f₂ x = f₁ (ρ x)) ∧
      IsoOn S T (fun x => (x, 0)) G₀ ∧ IsoOn S T f₁ G₁ ∧ IsoOn S T f₂ G₂ ∧
      W = G₀.image (fun x => (x, 0)) ∪ G₁.image f₁ ∪ G₂.image f₂ ∧ T.InK W ∧
      T.StrongIn W (G₀.image fun x => (x, 0)) ∧ T.StrongIn W (G₁.image f₁) ∧
      T.StrongIn W (G₂.image f₂) ∧ T.δ W + 2 * S.δ D = S.δ V₁ + S.δ V₂ + S.δ P₂ := by
  obtain ⟨f₁, f₂, i₁, i₂, e₁, e₂, e₃, o₁, o₂, o₃⟩ := exists_copies hρ.2.2.2 hP m₀ m₁ m₂
  have i₀ : Function.Injective fun x : ℕ => (x, 0) := fun x y h => congrArg Prod.fst h
  obtain ⟨T, k₀, k₁, k₂, hrel⟩ := exists_glue_three (V₀ := G₀) (V₁ := G₁) (V₂ := G₂) S i₀.injOn
    i₁.injOn i₂.injOn hρ (fun x _ y _ h => (o₁ x y h).1) (fun x _ y _ h => (o₂ x y h).1)
    fun x _ y _ h => (o₃ x y h).1
  have a₀ : V₁ ⊆ G₀ := coe_subset.1 F₀.left.subset
  have a₀' : V₂ ⊆ G₀ := coe_subset.1 F₀.right.subset
  have a₁ : P₁ ⊆ G₁ := coe_subset.1 F₁.left.subset
  have a₁' : V₁ ⊆ G₁ := coe_subset.1 F₁.right.subset
  have a₂ : P₂ ⊆ G₂ := coe_subset.1 F₂.left.subset
  have a₂' : V₂ ⊆ G₂ := coe_subset.1 F₂.right.subset
  -- the intersections of the faces
  have j₁ : G₀.image (fun x => (x, 0)) ∩ G₁.image f₁ = V₁.image fun x => (x, 0) :=
    image_inter_image a₀ (fun x hx => ⟨x, a₁' hx, e₁ x hx⟩) fun x _ y _ h => by
      obtain ⟨rfl, h⟩ := o₁ x y h
      exact h
  have j₁' : V₁.image (fun x => (x, 0)) = V₁.image f₁ := image_congr fun x hx => (e₁ x hx).symm
  have j₂ : G₂.image f₂ ∩ G₀.image (fun x => (x, 0)) = V₂.image f₂ :=
    image_inter_image a₂' (fun x hx => ⟨x, a₀' hx, (e₂ x hx).symm⟩) fun x _ y _ h =>
      (o₂ y x h.symm).2
  have j₂' : V₂.image f₂ = V₂.image fun x => (x, 0) := image_congr fun x hx => e₂ x hx
  have j₃ : G₁.image f₁ ∩ G₂.image f₂ = P₁.image f₁ :=
    image_inter_image a₁ (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 (hP ▸ hx)
      exact ⟨y, a₂ hy, e₃ y hy⟩) fun x _ y _ h => (o₃ x y h).2.1
  have j₃' : P₁.image f₁ = P₂.image f₂ := by
    rw [← hP, image_image]
    exact image_congr fun x hx => (e₃ x hx).symm
  have hF : T.IsFaces (G₀.image fun x => (x, 0)) (G₁.image f₁) (G₂.image f₂) := by
    refine ⟨?_, ?_, ?_, fun x _ y _ h => ?_⟩
    · rw [j₁, j₂, j₂']
      exact F₀.image k₀
    · rw [j₃, j₁, j₁']
      exact F₁.image k₁
    · rw [j₂, j₃, j₃']
      exact F₂.symm.image k₂
    · simpa only [← coe_image, mem_coe] using hrel x y h
  obtain ⟨n₁, n₂, n₃, n₄⟩ := hF.inK_and_strongIn
  have hδ := hF.δ_union
  have jD : G₀.image (fun x => (x, 0)) ∩ G₁.image f₁ ∩ G₂.image f₂ = D.image fun x => (x, 0) := by
    rw [← m₀, image_inter _ _ i₀, ← j₁, ← j₂', ← j₂]
    grind
  have hDG : D ⊆ G₀ := (m₀ ▸ inter_subset_left).trans a₀
  rw [jD, j₁, j₂, j₂', j₃, j₃', k₀.δ_image (coe_subset.2 hDG), k₀.δ_image (coe_subset.2 a₀),
    k₀.δ_image (coe_subset.2 a₀'), k₂.δ_image (coe_subset.2 a₂)] at hδ
  exact ⟨T, f₁, f₂, _, e₁, e₂, e₃, k₀, k₁, k₂, rfl, n₁, n₂, n₃, n₄, by linarith⟩

/-- **The independence theorem.** Let `D` be strong, let `A` and `ρ A` be conjugate over `D`, and
suppose that `ρ A` and `B₁`, `A` and `B₂`, and `B₁` and `B₂` are independent over `D`. Then `ρ A`
over `D ∪ B₁` and `A` over `D ∪ B₂` have a common conjugate that is independent from `B₁ ∪ B₂` over
`D`. -/
theorem Rich.independence (hS : Rich S) {D A B₁ B₂ : Finset ℕ} (hD : S.StrongIn Set.univ D)
    {ρ : Equiv.Perm ℕ} (hρ : ρ ∈ S.autFix D)
    (h₁ : rkOver S (A.image ρ) (D ∪ B₁) = rkOver S (A.image ρ) D)
    (h₂ : rkOver S A (D ∪ B₂) = rkOver S A D) (h₃ : rkOver S B₁ (D ∪ B₂) = rkOver S B₁ D) :
    ∃ σ₁ ∈ S.autFix ↑(D ∪ B₁), ∃ σ₂ ∈ S.autFix ↑(D ∪ B₂), (∀ a ∈ A, σ₂ a = σ₁ (ρ a)) ∧
      rkOver S (A.image σ₂) (D ∪ (B₁ ∪ B₂)) = rkOver S A D := by
  have hG := hS.good
  have hu (Z : Finset ℕ) := Set.subset_univ (Z : Set ℕ)
  have hcl (Z : Finset ℕ) := hG.subset_cl (hu Z)
  -- the vertices and the faces
  obtain ⟨m₀, F₀⟩ := isFace_of_rkOver_eq hG hD h₃
  obtain ⟨m₁, F₁⟩ := isFace_of_rkOver_eq hG hD h₁
  obtain ⟨m₂, F₂⟩ := isFace_of_rkOver_eq hG hD h₂
  have hP : (S.cl Set.univ (D ∪ A)).image ρ = S.cl Set.univ (D ∪ A.image ρ) := by
    rw [← cl_image_perm hG hρ, image_union, image_eq_of_mem_autFix hρ subset_rfl]
  obtain ⟨T, f₁, f₂, W, e₁, e₂, e₃, k₀, k₁, k₂, hW, hK, s₀, s₁, s₂, hδ⟩ :=
    exists_faces hρ hP m₀ m₁ m₂ F₀ F₁ F₂
  -- the amalgam is embedded over the first face
  have hfst (Z : Finset ℕ) : (Z.image fun x => (x, 0)).image Prod.fst = Z := by
    rw [image_image]
    exact image_id
  obtain ⟨h, q₁, q₂, q₃⟩ := hS.extend' (f := Prod.fst) hK s₀
    (by rw [coe_image]; exact k₀.of_comp (IsoOn.refl S _))
    (by rw [hfst]; exact hG.strongIn_cl (hu _))
  have hh : ∀ x ∈ S.cl Set.univ (D ∪ B₂ ∪ B₁), h (x, 0) = x := fun x hx =>
    q₂ _ (mem_image_of_mem _ hx)
  obtain ⟨σ₁, hσ₁, u₁, v₁⟩ := hS.exists_aut_comp (hG.strongIn_cl (hu _)) k₁ q₁ q₃ s₁
  obtain ⟨σ₂, hσ₂, u₂, v₂⟩ := hS.exists_aut_comp (hG.strongIn_cl (hu _)) k₂ q₁ q₃ s₂
  have hσ₁' : σ₁ ∈ S.autFix ↑(D ∪ B₁) := mem_autFix_iff.2 ⟨hσ₁, fun x hx => by
    have hx := hcl _ (mem_coe.1 hx)
    rw [u₁ x (F₁.right.subset hx), e₁ x hx, hh x (F₀.left.subset hx)]⟩
  have hσ₂' : σ₂ ∈ S.autFix ↑(D ∪ B₂) := mem_autFix_iff.2 ⟨hσ₂, fun x hx => by
    have hx := hcl _ (mem_coe.1 hx)
    rw [u₂ x (F₂.right.subset hx), e₂ x hx, hh x (F₀.right.subset hx)]⟩
  have hA : ∀ a ∈ A, σ₂ a = σ₁ (ρ a) := fun a ha => by
    have ha := hcl (D ∪ A) (mem_union_right D ha)
    rw [u₂ a (F₂.left.subset ha), e₃ a ha,
      u₁ (ρ a) (F₁.left.subset (mem_coe.2 (hP ▸ mem_image_of_mem ρ ha)))]
  refine ⟨σ₁, hσ₁', σ₂, hσ₂', hA, ?_⟩
  -- the closure of the union is the image of the amalgam
  have hWh : W.image h = S.cl Set.univ (D ∪ B₂ ∪ B₁) ∪
      (S.cl Set.univ (D ∪ B₁ ∪ A.image ρ)).image σ₁ ∪
        (S.cl Set.univ (D ∪ B₂ ∪ A)).image σ₂ := by
    rw [hW, image_union, image_union, v₁, v₂]
    congr 2
    rw [image_image]
    exact (image_congr fun x hx => hh x hx).trans image_id
  have hA' : (A.image ρ).image σ₁ = A.image σ₂ := by
    rw [image_image]
    exact image_congr fun a ha => (hA a ha).symm
  have key : S.cl Set.univ (D ∪ (B₁ ∪ B₂) ∪ A.image σ₂) = W.image h := by
    refine (hG.cl_subset q₃ ?_).antisymm ?_
    · rw [hWh]
      refine union_subset ?_ ?_
      · refine Subset.trans ?_ ((hcl _).trans (subset_union_left.trans subset_union_left))
        rw [union_comm B₁, ← union_assoc]
      · exact (image_subset_image (subset_union_right.trans (hcl _))).trans subset_union_right
    · rw [hWh, ← cl_image_perm hG hσ₁, ← cl_image_perm hG hσ₂, image_union _ _ (f := σ₁),
        image_union _ _ (f := σ₂), image_eq_of_mem_autFix hσ₁' subset_rfl,
        image_eq_of_mem_autFix hσ₂' subset_rfl, hA']
      refine union_subset (union_subset ?_ ?_) ?_ <;> refine hG.cl_mono (hu _) ?_ <;> grind
  have hδ₀ := F₀.δ_eq
  rw [m₀] at hδ₀
  rw [rkOver, rkOver, rk, key, q₁.δ_image subset_rfl, hG.rk_eq hD,
    show D ∪ (B₁ ∪ B₂) = D ∪ B₂ ∪ B₁ by rw [union_comm B₁, union_assoc], rk, rk]
  linarith

/-! ### Common conjugates -/

/-- Families that are conjugate over `E` have the same rank over `E`. -/
theorem rkOver_image_congr (hS : S.Good Set.univ) {B E : Finset ℕ} {ρ : Equiv.Perm ℕ}
    (hρ : ρ ∈ S.autFix E) {f g : ℕ → ℕ} (h : ∀ b ∈ B, ρ (f b) = g b) :
    rkOver S (B.image g) E = rkOver S (B.image f) E := by
  have h₁ : (B.image f).image ρ = B.image g := by
    rw [image_image]
    exact image_congr fun b hb => h b hb
  rw [← h₁, ← rkOver_image hS hρ (B.image f) E, image_eq_of_mem_autFix hρ subset_rfl]

/-- Given infinitely many conjugates of a set `B`, we find a finite strong set `E` and infinitely
many of the conjugates such that they are pairwise conjugate over `E` and have a rank over `E` that
does not decrease any more if `E` is enlarged. -/
theorem Rich.exists_minimal (hS : Rich S) {D B : Finset ℕ} (hD : S.StrongIn Set.univ D)
    (τ : ℕ → Equiv.Perm ℕ) (hτ : ∀ i, τ i ∈ S.autFix D) :
    ∃ (E : Finset ℕ) (I : Set ℕ) (n : ℤ), D ⊆ E ∧ S.StrongIn Set.univ E ∧ I.Infinite ∧
      (∀ i ∈ I, ∀ j ∈ I, ∃ ρ ∈ S.autFix E, ∀ b ∈ B, ρ (τ i b) = τ j b) ∧
      (∀ i ∈ I, rkOver S (B.image (τ i)) E = n) ∧
      ∀ E', E ⊆ E' → S.StrongIn Set.univ E' →
        ∃ I' ⊆ I, I'.Infinite ∧ ∀ i ∈ I', rkOver S (B.image (τ i)) E' = n := by
  classical
  have hG := hS.good
  let P : ℕ → Prop := fun n => ∃ (E : Finset ℕ) (I : Set ℕ), D ⊆ E ∧ S.StrongIn Set.univ E ∧
    I.Infinite ∧ (∀ i ∈ I, ∀ j ∈ I, ∃ ρ ∈ S.autFix E, ∀ b ∈ B, ρ (τ i b) = τ j b) ∧
    ∀ i ∈ I, rkOver S (B.image (τ i)) E = n
  -- all conjugates have the same rank
  have key : ∀ (E : Finset ℕ) (I : Set ℕ), D ⊆ E → S.StrongIn Set.univ E → I.Infinite →
      (∀ i ∈ I, ∀ j ∈ I, ∃ ρ ∈ S.autFix E, ∀ b ∈ B, ρ (τ i b) = τ j b) →
      ∃ n, P n ∧ ∀ i ∈ I, rkOver S (B.image (τ i)) E = n := by
    intro E I hDE hE hI hconj
    obtain ⟨i₀, hi₀⟩ := hI.nonempty
    have h : ∀ i ∈ I, rkOver S (B.image (τ i)) E = (rkOver S (B.image (τ i₀)) E).toNat := by
      intro i hi
      obtain ⟨ρ, hρ, h⟩ := hconj i₀ hi₀ i hi
      rw [rkOver_image_congr hG hρ h, Int.toNat_of_nonneg (rkOver_nonneg hG)]
    exact ⟨_, ⟨E, I, hDE, hE, hI, hconj, h⟩, h⟩
  have hP : ∃ n, P n := by
    obtain ⟨n, hn, -⟩ := key D Set.univ subset_rfl hD Set.infinite_univ fun i _ j _ =>
      ⟨τ j * (τ i)⁻¹, mul_mem (hτ j) (inv_mem (hτ i)), fun b _ => by simp⟩
    exact ⟨n, hn⟩
  obtain ⟨E, I, hDE, hE, hI, hconj, hn⟩ := Nat.find_spec hP
  refine ⟨E, I, _, hDE, hE, hI, hconj, hn, fun E' hEE' hE' => ?_⟩
  obtain ⟨J, hJI, hJ, hJconj⟩ := hS.exists_infinite_conj E' hI fun i (x : B) => τ i x
  obtain ⟨n', hn', hJn⟩ := key E' J (hDE.trans hEE') hE' hJ fun i hi j hj => by
    obtain ⟨ρ, hρ, h⟩ := hJconj i hi j hj
    exact ⟨ρ, hρ, fun b hb => h ⟨b, hb⟩⟩
  refine ⟨J, hJI, hJ, fun i hi => ?_⟩
  have h₁ := Nat.find_min' hP hn'
  have h₂ := rkOver_anti hG (X := B.image (τ i)) hEE'
  rw [hJn i hi, hn i (hJI hi)] at h₂
  rw [hJn i hi, le_antisymm (by exact_mod_cast h₂) h₁]

/-- **Common conjugates.** Let `D` be strong, let `A` and `B` be independent over `D`, and let
`τ 0, τ 1, …` be automorphisms over `D`. For every `k` there are `k` indices `i` and automorphisms
`σ i` over `D` that agree with `τ i` on `B` and that all have the same restriction to `A`. -/
theorem Rich.exists_common (hS : Rich S) {D A B : Finset ℕ} (hD : S.StrongIn Set.univ D)
    (hAB : rkOver S A (D ∪ B) = rkOver S A D) (τ : ℕ → Equiv.Perm ℕ)
    (hτ : ∀ i, τ i ∈ S.autFix D) (k : ℕ) :
    ∃ s : Finset ℕ, #s = k ∧ ∃ σ : ℕ → Equiv.Perm ℕ,
      (∀ i ∈ s, σ i ∈ S.autFix D ∧ ∀ b ∈ B, σ i b = τ i b) ∧
      ∀ i ∈ s, ∀ j ∈ s, ∀ a ∈ A, σ i a = σ j a := by
  have hG := hS.good
  have hu (Z : Finset ℕ) := Set.subset_univ (Z : Set ℕ)
  obtain ⟨E, I, n, hDE, hE, hI, hconj, hn, hmin⟩ := hS.exists_minimal (B := B) hD τ hτ
  obtain ⟨i₁, hi₁⟩ := hI.nonempty
  -- a conjugate `σ₀ A` of `τ i₁ A` over `D ∪ τ i₁ B` that is independent from `E`
  obtain ⟨σ', hσ', hr⟩ := hS.exists_free_rk (hG.strongIn_cl (hu (D ∪ B.image (τ i₁))))
    (A.image (τ i₁)) E
  have hsub := hG.subset_cl (hu (D ∪ B.image (τ i₁)))
  set σ₀ := σ' * τ i₁ with hσ₀
  have hσ₀D : σ₀ ∈ S.autFix D :=
    mul_mem (autFix_anti (coe_subset.2 (subset_union_left.trans hsub)) hσ') (hτ i₁)
  have hσ₀B : ∀ b ∈ B, σ₀ b = τ i₁ b := fun b hb =>
    hσ'.2.2.2 _ (mem_coe.2 (hsub (mem_union_right _ (mem_image_of_mem _ hb))))
  have a₁ : rkOver S (A.image σ₀) (E ∪ B.image (τ i₁)) = rkOver S A D := by
    rw [image_image, rkOver_cl hG] at hr
    rw [← hAB, ← rkOver_image hG (hτ i₁) A, image_union,
      image_eq_of_mem_autFix (hτ i₁) subset_rfl, ← hr, ← rkOver_cl hG _ (_ ∪ E),
      hG.cl_cl_union (hu _) (hu _), rkOver_cl hG, union_right_comm, union_eq_right.2 hDE]
    rfl
  have a₂ : rkOver S (A.image σ₀) E = rkOver S A D := by
    refine le_antisymm ?_ (a₁ ▸ rkOver_anti hG subset_union_left)
    refine (rkOver_anti hG hDE).trans_eq ?_
    rw [← rkOver_image hG hσ₀D A D, image_eq_of_mem_autFix hσ₀D subset_rfl]
  -- the rank of the conjugates of `σ₀ A` over `E`
  have a₃ : ∀ ρ ∈ S.autFix E, rkOver S ((A.image σ₀).image ρ) E = rkOver S A D := fun ρ hρ => by
    rw [← a₂, ← rkOver_image hG hρ (A.image σ₀) E, image_eq_of_mem_autFix hρ subset_rfl]
  have key : ∀ r, ∃ s : Finset ℕ, #s = r ∧ ↑s ⊆ I ∧ ∃ σ : ℕ → Equiv.Perm ℕ, ∃ ρ ∈ S.autFix E,
      (∀ i ∈ s, σ i ∈ S.autFix D ∧ (∀ b ∈ B, σ i b = τ i b) ∧ ∀ a ∈ A, σ i a = ρ (σ₀ a)) ∧
      rkOver S ((A.image σ₀).image ρ) (E ∪ s.biUnion fun i => B.image (τ i)) =
        rkOver S A D := by
    intro r
    induction r with
    | zero => exact ⟨∅, rfl, by simp, fun _ => 1, 1, one_mem _, by simp, by simpa using a₂⟩
    | succ r ih =>
      obtain ⟨s, hs, hsI, σ, ρ, hρ, h, hr⟩ := ih
      set C := s.biUnion fun i => B.image (τ i) with hC
      -- a new index `i`
      obtain ⟨I', hI', hinf, hI'n⟩ := hmin _ (subset_union_left.trans (hG.subset_cl (hu (E ∪ C))))
        (hG.strongIn_cl (hu _))
      obtain ⟨i, hi, his⟩ := hinf.exists_notMem_finset s
      have b₁ : rkOver S (B.image (τ i)) (E ∪ C) = rkOver S (B.image (τ i)) E := by
        rw [← rkOver_cl hG, hI'n i hi, hn i (hI' hi)]
      obtain ⟨ρ', hρ', hρ'B⟩ := hconj i₁ hi₁ i (hI' hi)
      have b₂ : rkOver S ((A.image σ₀).image ρ') (E ∪ B.image (τ i)) =
          rkOver S ((A.image σ₀).image ρ') E := by
        have : E ∪ B.image (τ i) = (E ∪ B.image (τ i₁)).image ρ' := by
          rw [image_union, image_eq_of_mem_autFix hρ' subset_rfl, image_image]
          congr 1
          exact image_congr fun b hb => (hρ'B b hb).symm
        rw [this, rkOver_image hG hρ', a₁, a₃ ρ' hρ']
      have b₃ : ((A.image σ₀).image ρ').image (ρ * ρ'⁻¹) = (A.image σ₀).image ρ := by
        rw [image_image]
        exact image_congr fun a _ => by simp
      obtain ⟨σ₁, hσ₁, σ₂, hσ₂, hc, hr'⟩ := hS.independence hE (mul_mem hρ (inv_mem hρ'))
        (by rw [b₃, hr, a₃ ρ hρ]) b₂ (rkOver_comm b₁)
      have hc' : ∀ a ∈ A, σ₂ (ρ' (σ₀ a)) = σ₁ (ρ (σ₀ a)) := fun a ha => by
        simpa using hc _ (mem_image_of_mem ρ' (mem_image_of_mem σ₀ ha))
      have hED : (D : Set ℕ) ⊆ E := coe_subset.2 hDE
      have hσ₁E := autFix_anti (coe_subset.2 (subset_union_left (s₁ := E) (s₂ := C))) hσ₁
      have hσ₂E := autFix_anti (coe_subset.2 (subset_union_left (s₁ := E)
        (s₂ := B.image (τ i)))) hσ₂
      refine ⟨insert i s, by rw [card_insert_of_notMem his, hs], ?_,
        fun j => if j = i then σ₂ * ρ' * σ₀ else σ₁ * σ j, σ₁ * ρ, mul_mem hσ₁E hρ, ?_, ?_⟩
      · rw [coe_insert]
        exact Set.insert_subset (hI' hi) hsI
      · intro j hj
        by_cases hji : j = i
        · subst hji
          simp only [ite_true]
          refine ⟨mul_mem (autFix_anti hED (mul_mem hσ₂E hρ')) hσ₀D, fun b hb => ?_, hc'⟩
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hσ₀B b hb, hρ'B b hb]
          exact hσ₂.2.2.2 _ (mem_coe.2 (mem_union_right _ (mem_image_of_mem _ hb)))
        · have hjs := mem_of_mem_insert_of_ne hj hji
          obtain ⟨g₁, g₂, g₃⟩ := h j hjs
          simp only [hji, ite_false]
          refine ⟨mul_mem (autFix_anti hED hσ₁E) g₁, fun b hb => ?_, fun a ha => ?_⟩
          · rw [Equiv.Perm.mul_apply, g₂ b hb]
            exact hσ₁.2.2.2 _ (mem_coe.2 (mem_union_right _ (mem_biUnion.2
              ⟨j, hjs, mem_image_of_mem _ hb⟩)))
          · rw [Equiv.Perm.mul_apply, g₃ a ha]
            rfl
      · have h₁ : (A.image σ₀).image (σ₁ * ρ) = ((A.image σ₀).image ρ').image σ₂ := by
          simp only [image_image]
          exact image_congr fun a ha => (hc' a ha).symm
        rw [h₁, biUnion_insert, union_comm (B.image (τ i)), hr', a₃ ρ' hρ']
  obtain ⟨s, hs, -, σ, ρ, -, h, -⟩ := key k
  exact ⟨s, hs, σ, fun i hi => ⟨(h i hi).1, (h i hi).2.1⟩, fun i hi j hj a ha =>
    ((h i hi).2.2 a ha).trans ((h j hj).2.2 a ha).symm⟩

end P0110
