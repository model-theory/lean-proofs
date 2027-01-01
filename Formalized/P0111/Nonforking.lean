module

public import Formalized.P0111.Interbounded

/-!
# P0111: nonforking independence

Let `𝕄` be a graph with a geometry `Ω`. This file shows that nonforking independence in `𝕄`, also
for hyperimaginaries, is independence in the sense of points and lines.

* `P0111.Geometry.notDivides_of_ind`: independence implies nondividing. Given an indiscernible
  sequence of copies of `B`, one glues one copy of `A` to all members of the sequence, and to each
  of them in the same way as `A` to `B`.
* `P0111.Geometry.independent_iff_ind`: small sets `X` and `Y` of hyperimaginaries are independent
  over the small set `S` if and only if `bddElems (X ∪ S)` and `bddElems (Y ∪ S)` are independent
  over `bddElems S`.
-/

@[expose] public section

namespace P0111

open Finset Str FirstOrder FirstOrder.Language MulAction

open scoped FirstOrder.Language.AutGroup Pointwise

namespace Geometry

variable {𝕄 Ω : Type 1} [Language.graph.Structure 𝕄] [Geometry 𝕄 Ω]

local notation "𝓢" => Geometry.str (𝕄 := 𝕄) (Ω := Ω)

local notation "G" => 𝕄 ≃[Language.graph] 𝕄

variable {X Y S B' : Set (Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄)} {A B C : Set Ω}

theorem bigMonster (Ω : Type 1) [Geometry 𝕄 Ω] :
    BigMonster Language.graph Cardinal.univ.{0, 1} 𝕄 :=
  (isMonster (𝕄 := 𝕄) (Ω := Ω)).bigMonster

/-- If the automorphisms over `A` fix `X`, then the automorphisms over a conjugate of `A` fix the
corresponding conjugate of `X`. -/
theorem fix_smul_le (h : fix 𝕄 A ≤ fixGroup X) (σ : G) : fix 𝕄 (σ • A) ≤ fixGroup (σ • X) := by
  rintro τ hτ _ ⟨e, he, rfl⟩
  have h₁ : σ⁻¹ * τ * σ ∈ fix 𝕄 A := mem_fix.2 fun z hz => by
    rw [mul_smul, mul_smul, mem_fix.1 hτ _ (Set.smul_mem_smul_set hz), inv_smul_smul]
  have h₂ : (σ⁻¹ * τ * σ) • e = e := h h₁ e he
  rw [mul_smul, mul_smul, inv_smul_eq_iff] at h₂
  exact h₂

/-- Let `t n` be a sequence of automorphisms such that the images of the set `W` form an
indiscernible sequence. If two elements with supports in `W` have the same images under `t m` and
`t n` for some `m < n`, then this is true for all `m < n`. -/
theorem smul_eq_smul_of_lt {S' W : Set 𝕄} [Small.{0} S'] [Small.{0} W] {t : ℕ → G}
    (ht : Language.graph.IsIndiscernibleSeq S' fun n (w : W) => t n w) {z z' : Ω}
    (hz : ∀ σ : G, (∀ x ∈ W, σ x = x) → σ • z = z) (hz' : ∀ σ : G, (∀ x ∈ W, σ x = x) → σ • z' = z')
    {m n : ℕ} (hmn : m < n) (h : t m • z = t n • z') {k l : ℕ} (hkl : k < l) :
    t k • z = t l • z' := by
  have := bigMonster (𝕄 := 𝕄) Ω
  have : SmallerThan Cardinal.univ.{0, 1} S' := smallerThan_univ_iff.2 inferInstance
  have : SmallerThan Cardinal.univ.{0, 1} W := smallerThan_univ_iff.2 inferInstance
  obtain ⟨g, -, hg⟩ := conjOver_iff_sameTypeOver.2 (ht.sameTypeOver (J := Fin 2) (e := ![m, n])
    (e' := ![k, l]) (by
      intro i j
      fin_cases i <;> fin_cases j <;> simp <;> omega))
  have h₁ : ∀ w ∈ W, g (t m w) = t k w := fun w hw => congrFun hg (0, ⟨w, hw⟩)
  have h₂ : ∀ w ∈ W, g (t n w) = t l w := fun w hw => congrFun hg (1, ⟨w, hw⟩)
  have h₃ : g • t m • z = t k • z := by
    have h₃ := hz ((t k)⁻¹ * (g * t m)) fun w hw => by
      rw [aut_mul_apply, aut_mul_apply, h₁ w hw, aut_inv_apply_self]
    rwa [mul_smul, inv_smul_eq_iff, mul_smul] at h₃
  have h₄ : g • t n • z' = t l • z' := by
    have h₄ := hz' ((t l)⁻¹ * (g * t n)) fun w hw => by
      rw [aut_mul_apply, aut_mul_apply, h₂ w hw, aut_inv_apply_self]
    rwa [mul_smul, inv_smul_eq_iff, mul_smul] at h₄
  rw [← h₃, ← h₄, h]

/-- **Independence implies nondividing.** Let `C = bddElems S`, and let `A` and `B` be small sets of
points and lines that are independent over `C`. If the automorphisms over `A` fix `X` and those over
`B` fix `B'` and `S`, then the type of `X` over `B'` does not divide over `S`. -/
theorem notDivides_of_ind [Small.{0} S] [Small.{0} B'] [Small.{0} A] [Small.{0} B]
    (hAX : fix 𝕄 A ≤ fixGroup X) (hBB : fix 𝕄 B ≤ fixGroup (B' ∪ S))
    (h : (𝓢).Ind (bddElems Ω S) A B) : NotDivides X S B' := by
  have hS : (𝓢).Good Set.univ := good
  set C := bddElems Ω S with hC
  intro b hb₀ hb
  have := bigMonster (𝕄 := 𝕄) Ω
  have : SmallerThan Cardinal.univ.{0, 1} S := smallerThan_univ_iff.2 inferInstance
  have : SmallerThan Cardinal.univ.{0, 1} B' := smallerThan_univ_iff.2 inferInstance
  obtain ⟨W, hW, hWB⟩ := exists_small_support (𝕄 := 𝕄) B
  have : SmallerThan Cardinal.univ.{0, 1} W := smallerThan_univ_iff.2 hW
  obtain ⟨S', κ, t, hS', hS'S, hκ, ht, htb, ht0, hind⟩ := hb.exists_fixes hb₀ W
  have hS's : Small.{0} S' := smallerThan_univ_iff.1 hS'
  have htS : ∀ n, t n ∈ fixGroup S := fun n => hS'S (t n) (ht n)
  have hκS : κ ∈ fixGroup S := hκ.mono Set.subset_union_left
  have hκB' : κ ∈ fixGroup B' := hκ.mono Set.subset_union_right
  -- equalities between elements of the sequence
  have hsupp : ∀ z ∈ B, ∀ σ : G, (∀ x ∈ W, σ x = x) → σ • z = z := fun z hz σ hσ =>
    mem_fix.1 (hWB σ hσ) z hz
  have hlt : ∀ z ∈ B, ∀ z' ∈ B, ∀ m n, m < n → (t m * κ) • z = (t n * κ) • z' → ∀ k l, k < l →
      (t k * κ) • z = (t l * κ) • z' := fun z hz z' hz' m n hmn h k l hkl =>
    smul_eq_smul_of_lt (S' := S') (W := W) (t := fun n => t n * κ) hind (hsupp z hz) (hsupp z' hz')
      hmn h hkl
  have hC' : ∀ n, ∀ z ∈ C, (t n * κ) • z = κ • z := fun n z hz => by
    -- two members of the sequence agree, since `z` has only finitely many conjugates
    have hzB := h.subset_right hz
    obtain ⟨m, k, hmk, hmk'⟩ : ∃ m k, m < k ∧ (t m * κ) • z = (t k * κ) • z := by
      have hfin : (orbit (fixGroup S) z).Finite := finite_orbit hz
      obtain ⟨m, -, k, -, hne, he⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
        (f := fun n : ℕ => (t n * κ) • z) (t := orbit (fixGroup S) z)
        (fun n _ => ⟨⟨t n * κ, mul_mem (htS n) hκS⟩, rfl⟩) hfin
      rcases lt_or_gt_of_ne hne with hlt | hlt
      exacts [⟨m, k, hlt, he⟩, ⟨k, m, hlt, he.symm⟩]
    have ht0' : (t 0 * κ) • z = κ • z := by rw [ht0]; exact congrArg (· • z) (one_mul κ)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ht0'
    · rw [← hlt z hzB z hzB m k hmk hmk' 0 n hn, ht0']
  -- the sequence of the copies of `B` over `C`
  set c : ℕ → G := fun n => κ⁻¹ * (t n * κ) with hc
  have hcC : ∀ n, c n ∈ fix 𝕄 C := fun n => mem_fix.2 fun z hz => by
    rw [hc, mul_smul, hC' n z hz, inv_smul_smul]
  have hinj : ∀ m n, ∀ z ∈ B, ∀ z' ∈ B, c m • z = c n • z' → z = z' := by
    have key : ∀ m n, m < n → ∀ z ∈ B, ∀ z' ∈ B, c m • z = c n • z' → z = z' :=
      fun m n hmn z hz z' hz' he => by
        rw [hc, mul_smul, mul_smul κ⁻¹, smul_left_cancel_iff] at he
        have h₁ := hlt z hz z' hz' m n hmn he
        have h₂ : (t 1 * κ) • z = (t 1 * κ) • z' := by
          rw [h₁ 1 2 (by omega), ← h₁ 0 2 (by omega), h₁ 0 1 (by omega)]
        rwa [smul_left_cancel_iff] at h₂
    intro m n z hz z' hz' he
    rcases lt_trichotomy m n with hmn | rfl | hmn
    · exact key m n hmn z hz z' hz' he
    · rwa [smul_left_cancel_iff] at he
    · exact (key n m hmn z' hz' z hz he.symm).symm
  -- one copy of `A` is glued to all of them
  set D := (𝓢).cl (⋃ n, c n • B) with hD
  have hsub : ∀ n, c n • B ⊆ D := fun n =>
    (Set.subset_iUnion (fun n => c n • B) n).trans (subset_cl _ _)
  have hcCn : ∀ n, c n • C = C := fun n => smul_eq_of_mem_fix (hcC n) subset_rfl
  have hCc : ∀ n, C ⊆ c n • B := fun n => hcCn n ▸ Set.smul_set_mono h.subset_right
  have hadj : ∀ x ∈ A, x ∉ C → ∀ z ∈ B, z ∉ C → (𝓢).R x z → (𝓢).FullySupported C x z :=
    fun x hx hxC z hz hzC => h.adj x hx (fun h' => hxC (h.inter ▸ ⟨hx, h'⟩)) z hz
      fun h' => hzC (h.inter ▸ ⟨h', hz⟩)
  have hcmem : ∀ n z, c n • z ∈ C → z ∈ C := fun n z hz => by
    rw [← hcCn n] at hz
    exact Set.smul_mem_smul_set_iff.1 hz
  obtain ⟨ρ, hρ, hρA, hR⟩ := exists_glue (𝕄 := 𝕄) h.left (strongIn_cl (𝓢) (⋃ n, c n • B)) h.base
    h.subset_left ((hCc 0).trans (hsub 0)) (fun x y => ∃ n, ∃ z ∈ B, c n • z = y ∧ (𝓢).R x z) (by
      rintro x hx hxC _ - hyC ⟨n, z, hz, rfl, hxz⟩ i hi
      have hzC : z ∉ C := fun h' => hyC (by rwa [mem_fix.1 (hcC n) z h'])
      obtain ⟨l, hl, hli, hxl, hzl⟩ := hadj x hx hxC z hz hzC hxz i hi
      have h₁ := (inc_smul (σ := c n)).2 hzl
      rw [mem_fix.1 (hcC n) l hl] at h₁
      exact ⟨l, hl, hli, hxl, h₁⟩)
  have hg : ∀ n, ∃ g : G, (∀ z ∈ A, g • z = ρ • z) ∧ ∀ z ∈ B, g • z = c n • z := fun n => by
    refine exists_smul_eq_of_ind h ?_ (fun z hz => ?_) fun x hx hx' y hy hy' => ?_
    · rw [smul_eq_of_mem_fix hρ subset_rfl]
      exact hρA.mono_right hS (strongIn_smul.2 h.right) (hCc n) (hsub n)
    · rw [mem_fix.1 hρ z hz, mem_fix.1 (hcC n) z hz]
    · have hxC : x ∉ C := fun h' => hx' (h.subset_right h')
      have hyC : y ∉ C := fun h' => hy' (h.subset_left h')
      rw [hR x hx hxC _ (hsub n (Set.smul_mem_smul_set hy)) fun h' => hyC (hcmem n y h')]
      refine ⟨?_, fun h' => ⟨n, y, hy, rfl, h'⟩⟩
      rintro ⟨m, z, hz, he, hxz⟩
      rwa [← hinj m n z hz y hy he]
  choose g hgA hgB using hg
  -- the automorphisms that we need
  have hk : ∀ n, (t n * κ)⁻¹ * (κ * g n) ∈ fixGroup (B' ∪ S) := fun n =>
    hBB (conj_mem_fix fun z hz => by rw [mul_smul, hgB n z hz, hc, ← mul_smul, mul_inv_cancel_left])
  refine ⟨fun n => κ * g n, fun n => ⟨?_, fun e => ?_, fun e he => ?_⟩⟩
  · have h₁ := mul_mem (mul_mem (htS n) hκS) (fixGroup_anti Set.subset_union_right (hk n))
    rwa [mul_inv_cancel_left] at h₁
  · have h₁ : ((t n * κ)⁻¹ * (κ * g n)) • e.1 = e.1 := hk n e.1 (.inl e.2)
    rw [mul_smul, inv_smul_eq_iff, mul_smul (t n) κ, show κ • e.1 = e.1 from hκB' e.1 e.2] at h₁
    exact h₁.trans (htb n e)
  · have h₁ : ((g 0)⁻¹ * g n) • e = e := hAX (conj_mem_fix fun z hz => by
      rw [hgA n z hz, hgA 0 z hz]) e he
    rw [mul_smul, inv_smul_eq_iff] at h₁
    change (κ * g n) • e = (κ * g 0) • e
    rw [mul_smul, mul_smul, h₁]

/-- **Nonforking is independence of points and lines.** Small sets `X` and `Y` of hyperimaginaries
are independent over the small set `S` if and only if `bddElems (X ∪ S)` and `bddElems (Y ∪ S)` are
independent over `bddElems S`. -/
theorem independent_iff_ind [Small.{0} X] [Small.{0} S] [Small.{0} Y] :
    Independent X S Y ↔
      (𝓢).Ind (bddElems Ω S) (bddElems Ω (X ∪ S)) (bddElems Ω (Y ∪ S)) := by
  have hS : (𝓢).Good Set.univ := good
  have hsm : ∀ Z : Set (Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄), Small.{0} Z →
      Small.{0} (bddElems Ω Z) := fun Z hZ => by
    obtain ⟨W, hW, hWZ⟩ := exists_fix_le (Ω := Ω) Z
    exact small_bddElems hWZ
  have hsXS := hsm (X ∪ S) inferInstance
  have hsYS := hsm (Y ∪ S) inferInstance
  have hconj : ∀ σ ∈ fixGroup S, σ • bddElems Ω (X ∪ S) = bddElems Ω (σ • X ∪ S) := fun σ hσ => by
    rw [smul_bddElems, Set.smul_set_union]
    congr 2
    ext e
    constructor
    · rintro ⟨e, he, rfl⟩
      change σ • e ∈ S
      rwa [show σ • e = e from hσ e he]
    · exact fun he => ⟨e, he, hσ e he⟩
  constructor
  · intro h
    obtain ⟨σ, hσ, h₁⟩ := h (Y ∪ code 𝕄 '' bddElems Ω (Y ∪ S)) inferInstance
      Set.subset_union_left
    have hσS : σ ∈ fixGroup S := hσ.mono Set.subset_union_left
    have hσYS : σ ∈ fixGroup (Y ∪ S) := by
      rw [Set.union_comm]
      exact hσ
    have := bigMonster (𝕄 := 𝕄) Ω
    have : SmallerThan Cardinal.univ.{0, 1} S := smallerThan_univ_iff.2 inferInstance
    have : SmallerThan Cardinal.univ.{0, 1} (code 𝕄 '' bddElems Ω (Y ∪ S)) :=
      smallerThan_univ_iff.2 inferInstance
    have : SmallerThan Cardinal.univ.{0, 1}
        (Y ∪ code 𝕄 '' bddElems Ω (Y ∪ S) : Set (Hyperimaginary Language.graph 𝕄)) :=
      smallerThan_univ_iff.2 inferInstance
    have h₂ := h₁.mono_right (B' := code 𝕄 '' bddElems Ω (Y ∪ S)) Set.subset_union_right
    have : Small.{0} (Hyperimaginary.map σ '' X) := inferInstance
    have h₃ := ind_of_notDivides (Ω := Ω) rfl (fix_bddElems_le S) (strongIn_bddElems (Y ∪ S))
      (bddElems_mono (fixGroup_anti Set.subset_union_right)) h₂
    have h₄ := ind_smul h₃ σ⁻¹
    rw [smul_bddElems_of_mem (inv_mem hσS), smul_bddElems_of_mem (inv_mem hσYS),
      show Hyperimaginary.map σ '' X = σ • X from rfl, ← hconj σ hσS, inv_smul_smul] at h₄
    exact h₄
  · intro h B' hB' hYB'
    obtain ⟨W, hW, hWB⟩ := exists_fix_le (Ω := Ω) (B' ∪ S)
    set B := (𝓢).cl (pt '' W) with hB
    have hBB : fix 𝕄 B ≤ fixGroup (B' ∪ S) := (fix_cl_le _).trans hWB
    have hYS : bddElems Ω (Y ∪ S) ⊆ B :=
      bddElems_subset_cl (hWB.trans (fixGroup_anti (Set.union_subset_union_left S hYB')))
    -- a copy that is free from `B`
    obtain ⟨σ, hσ, hfree⟩ := exists_free (𝕄 := 𝕄) h.union (strongIn_cl (𝓢) (pt '' W)) h.right
      Set.subset_union_right hYS
    have hσYS : σ ∈ fixGroup (Y ∪ S) := fix_bddElems_le (Y ∪ S) hσ
    have hσS : σ ∈ fixGroup S := fixGroup_anti Set.subset_union_right hσYS
    refine ⟨σ, by rw [Set.union_comm]; exact hσYS, ?_⟩
    have h₁ := ind_smul h σ
    rw [smul_bddElems_of_mem hσS, smul_bddElems_of_mem hσYS] at h₁
    have h₂ := hfree.toInd
    rw [Set.smul_set_union, smul_bddElems_of_mem hσYS] at h₂
    have hAX : fix 𝕄 (σ • bddElems Ω (X ∪ S)) ≤ fixGroup (σ • X) :=
      fix_smul_le ((fix_bddElems_le (X ∪ S)).trans (fixGroup_anti Set.subset_union_left)) σ
    exact notDivides_of_ind hAX hBB (h₁.trans h₂)

end Geometry

end P0111
