module

public import Formalized.P0111.Dividing
import Formalized.Common.Hyperimaginary.Existence
import Mathlib.Tactic.Group

/-!
# P0111: hyperimaginaries are determined by points and lines

Let `𝕄` be a graph with a geometry `Ω`, and let `X` be a small set of hyperimaginaries. We show that
every automorphism that fixes all elements of `bddElems X` also fixes `X`
(`P0111.Geometry.fix_bddElems_le`). So every hyperimaginary is interbounded with a set of points and
lines.

Let `E = bddElems X`, and let `A` be a small strong set such that the automorphisms over `A` fix
`X`. We take three copies `A₀`, `A₁`, `A₂` of `A` over `X` that are independent over `X`. Then `Aᵢ`
and `Aⱼ` are independent over the third copy, and it follows that they are independent over `E`
(`P0111.Str.ind_of_triangle`). Now let `f` be an automorphism over `E`. By gluing one finds a copy
of `A` that is related to `A` and to `f • A` in the same way as `A₁` to `A₀`. Hence `f` fixes `X`.
-/

@[expose] public section

namespace P0111

open Finset Str FirstOrder FirstOrder.Language MulAction

open scoped FirstOrder.Language.AutGroup Pointwise

/-- Let `K₁` and `K₂` be independent over `A₀`, and let `K₀` and `K₂` be independent over `A₁`. If
`K₁ ⊆ K₀ ∪ K₂`, then `A₀` is independent from every strong subset of `K₀ ∩ K₁` that contains
`A₀ ∩ A₁`, over `A₀ ∩ A₁`. -/
theorem Str.ind_of_triangle {Ω : Type*} {S : Str Ω} (hS : S.Good Set.univ)
    {A₀ A₁ A₂ K₀ K₁ K₂ : Set Ω} (h₀ : S.Ind A₀ K₁ K₂) (h₁ : S.Ind A₁ K₀ K₂) (hK : K₁ ⊆ K₀ ∪ K₂)
    (hA₂ : S.StrongIn Set.univ A₂) (hE : A₀ ∩ A₁ ⊆ A₂) (h₂ : A₂ ⊆ K₀ ∩ K₁) :
    S.Ind (A₀ ∩ A₁) A₀ A₂ := by
  have i₀ : ∀ z ∈ K₁, z ∈ K₂ → z ∈ A₀ := fun z hz hz' => h₀.inter ▸ ⟨hz, hz'⟩
  have i₁ : ∀ z ∈ K₀, z ∈ K₂ → z ∈ A₁ := fun z hz hz' => h₁.inter ▸ ⟨hz, hz'⟩
  have hJ : A₀ ∩ A₁ ⊆ K₀ ∩ K₁ := fun z hz => ⟨h₁.subset_left hz.2, h₀.subset_left hz.1⟩
  -- elements of `A₀` and of `K₀ ∩ K₁` that are not in the other set
  have hu : ∀ u ∈ A₀, u ∉ K₀ ∩ K₁ → u ∈ K₂ ∧ u ∉ K₀ := fun u hu hu' =>
    ⟨h₀.subset_right hu, fun h => hu' ⟨h, h₀.subset_left hu⟩⟩
  have hv : ∀ v ∈ K₀ ∩ K₁, v ∉ A₀ → v ∈ K₀ ∧ v ∈ K₁ ∧ v ∉ K₂ := fun v hv hv' =>
    ⟨hv.1, hv.2, fun h => hv' (i₀ v hv.2 h)⟩
  have hunion : A₀ ∪ K₀ ∩ K₁ = K₁ := by
    refine Set.Subset.antisymm (Set.union_subset h₀.subset_left Set.inter_subset_right)
      fun z hz => ?_
    exact (hK hz).elim (fun h => .inr ⟨h, hz⟩) fun h => .inl (i₀ z hz h)
  have key : S.Ind (A₀ ∩ A₁) A₀ (K₀ ∩ K₁) := by
    refine ⟨h₀.base, h₁.left.inter h₀.left, Set.Subset.antisymm (fun z hz => ⟨hz.1, ?_⟩)
      (Set.subset_inter Set.inter_subset_left hJ), by rw [hunion]; exact h₀.left,
      fun x hx l hl hxl => ?_,
      fun x hx hx' y hy hy' hxy i hi => ?_⟩
    · exact i₁ z hz.2.1 (h₀.subset_right hz.1)
    · by_contra! hno
      by_cases hxA : x ∈ A₀
      · have hlA : l ∉ A₀ := hno.1 hxA
        have hl := hv l (hl.resolve_left hlA) hlA
        have hx := hu x hxA fun h => hno.2 h (hl.1 |> fun h => ⟨h, hl.2.1⟩)
        rcases h₁.inc x (.inr hx.1) l (.inl hl.1) hxl with h | h
        exacts [hx.2 h.1, hl.2.2 h.2]
      · have hx := hv x (hx.resolve_left hxA) hxA
        have hlJ : l ∉ K₀ ∩ K₁ := hno.2 ⟨hx.1, hx.2.1⟩
        have hl := hu l (hl.resolve_right hlJ) hlJ
        rcases h₁.inc x (.inl hx.1) l (.inr hl.1) hxl with h | h
        exacts [hl.2 h.2, hx.2.2 h.1]
    · have hx := hu x hx hx'
      have hy := hv y hy hy'
      obtain ⟨l, hl, hli, hyl, hxl⟩ := h₁.adj y hy.1 hy.2.2 x hx.1 hx.2 (S.R_symm hxy) i hi
      refine ⟨l, ⟨?_, hl⟩, hli, hxl, hyl⟩
      have hl₂ := h₁.subset_right hl
      rcases h₀.inc y (.inl hy.2.1) l (.inr hl₂) hyl with h | h
      exacts [i₀ l h.2 hl₂, absurd h.1 hy.2.2]
  exact key.mono_right hS hA₂ hE h₂

/-- The base of nondividing can be replaced by a subset `S'` of the right side, if the automorphisms
that fix `S'` also fix the old base. -/
theorem NotDivides.of_subset {L : Language.{0, 0}} {M : Type 1} [L.Structure M]
    {A S S' B : Set (Hyperimaginary.{0, 0, 1, 0} L M)} (h : NotDivides A S B) (hS' : S' ⊆ B)
    (hS : fixGroup S' ≤ fixGroup S) : NotDivides A S' B := by
  intro b hb hind
  obtain ⟨τ, hτ⟩ := h b hb fun n i j => (hind n i j).imp fun σ hσ => ⟨hS hσ.1, hσ.2⟩
  refine ⟨τ, fun n => ⟨fun e he => ?_, (hτ n).2⟩⟩
  -- the sequence is constant on `S'`
  obtain ⟨σ, hσ, h'⟩ := hind 1 ⟨⟨fun _ => 0, fun i j _ => Subsingleton.elim i j⟩, by simp⟩
    ⟨⟨fun _ => n, fun i j _ => Subsingleton.elim i j⟩, by simp⟩
  have h₁ := h' 0 ⟨e, hS' he⟩
  change (b 0 ⟨e, hS' he⟩).map σ = b n ⟨e, hS' he⟩ at h₁
  rw [hb, show e.map σ = e from hσ e he] at h₁
  exact ((hτ n).2.1 ⟨e, hS' he⟩).trans h₁.symm

namespace Geometry

variable {𝕄 Ω : Type 1} [Language.graph.Structure 𝕄] [Geometry 𝕄 Ω]

local notation "𝓢" => Geometry.str (𝕄 := 𝕄) (Ω := Ω)

local notation "G" => 𝕄 ≃[Language.graph] 𝕄

variable {X : Set (Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄)} {A D K P : Set Ω} {W : Set 𝕄}

theorem fix_union (P Q : Set Ω) : fix 𝕄 (P ∪ Q) = fix 𝕄 P ⊓ fix 𝕄 Q := by
  ext σ
  rw [Subgroup.mem_inf, mem_fix, mem_fix, mem_fix]
  exact Set.forall_mem_union

theorem fix_cl_le (P : Set Ω) : fix 𝕄 ((𝓢).cl P) ≤ fix 𝕄 P := fix_anti (subset_cl (𝓢) P)

/-- Nondividing over a strong set of points and lines implies independence. -/
theorem ind_of_notDivides_code [Small.{0} W] [Small.{0} K] (hD : (𝓢).StrongIn Set.univ D)
    (hK : (𝓢).StrongIn Set.univ K) (hDK : D ⊆ K)
    (h : NotDivides (Hyperimaginary.ofSet Language.graph W) (code 𝕄 '' D) (code 𝕄 '' K)) :
    (𝓢).Ind D ((𝓢).cl (pt '' W ∪ D)) K := by
  have hDs : Small.{0} D := small_subset hDK
  have h₁ : bddElems Ω (code 𝕄 '' D) = D := by
    rw [bddElems_eq_cl (fixGroup_code D), cl_eq_self hD]
  have h₂ := ind_of_notDivides h₁ (fixGroup_code D).ge hK hDK h
  rwa [bddElems_eq_cl (P := (pt '' W ∪ D : Set Ω)) (by
    rw [fixGroup_union, fixGroup_code, fixGroup_ofSet (Ω := Ω), fix_union])] at h₂

theorem map_image_ofSet (σ : G) (W : Set 𝕄) :
    Hyperimaginary.map σ '' Hyperimaginary.ofSet Language.graph W =
      Hyperimaginary.ofSet Language.graph (σ '' W) := by
  rw [Hyperimaginary.ofSet, Hyperimaginary.ofSet, Set.image_image, Set.image_image]
  exact Set.image_congr fun x _ => Hyperimaginary.map_ofElem σ x

/-- There are a small strong set `A` such that the automorphisms over `A` fix `X`, and a copy of `A`
over `X` that is independent from `A` over `bddElems X`. -/
theorem exists_ind_copy (X : Set (Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄)) [Small.{0} X] :
    ∃ A : Set Ω, Small.{0} A ∧ fix 𝕄 A ≤ fixGroup X ∧
      ∃ η ∈ fixGroup X, (𝓢).Ind (bddElems Ω X) A (η • A) := by
  have hS : (𝓢).Good Set.univ := good
  have := nonempty (𝕄 := 𝕄) (Ω := Ω)
  obtain ⟨W, hW, hWX⟩ := exists_fix_le (Ω := Ω) X
  set A₀ := (𝓢).cl (pt '' W) with hA₀
  have hA₀s : (𝓢).StrongIn Set.univ A₀ := strongIn_cl _ _
  have hA₀X : fix 𝕄 A₀ ≤ fixGroup X := (fix_cl_le _).trans hWX
  have hEA₀ : bddElems Ω X ⊆ A₀ := bddElems_subset_cl hWX
  -- a copy that meets `A₀` only in `bddElems X`
  obtain ⟨η₁, hη₁, hfin⟩ := exists_mem_fixGroup_finite_orbit X A₀ A₀
  have hE₁ : η₁ • bddElems Ω X = bddElems Ω X := smul_bddElems_of_mem hη₁
  have hinter : A₀ ∩ η₁ • A₀ = bddElems Ω X := by
    refine Set.Subset.antisymm ?_ (Set.subset_inter hEA₀ ?_)
    · rintro _ ⟨hz, p, hp, rfl⟩
      rw [← hE₁]
      refine Set.smul_mem_smul_set ?_
      have h₁ := (hfin p hp hz).countable.to_subtype
      exact mem_bddElems.2 inferInstance
    · rw [← hE₁]
      exact Set.smul_set_mono hEA₀
  have hA₁X : fix 𝕄 (η₁ • A₀) ≤ fixGroup X := fun σ hσ => by
    have h₁ : η₁⁻¹ * σ * η₁ ∈ fix 𝕄 A₀ := mem_fix.2 fun z hz => by
      rw [mul_smul, mul_smul, mem_fix.1 hσ _ (Set.smul_mem_smul_set hz), inv_smul_smul]
    have h₂ := mul_mem (mul_mem hη₁ (hA₀X h₁)) (inv_mem hη₁)
    rwa [show η₁ * (η₁⁻¹ * σ * η₁) * η₁⁻¹ = σ by group] at h₂
  -- a copy that is independent from both
  set K₂ := (𝓢).cl (A₀ ∪ η₁ • A₀) with hK₂
  have hK₂s : (𝓢).StrongIn Set.univ K₂ := strongIn_cl _ _
  obtain ⟨η₂, hη₂, hnd⟩ := (isMonster (𝕄 := 𝕄) (Ω := Ω)).exists_notDivides (isSimple (Ω := Ω)) X
    (code 𝕄 '' K₂) W
  rw [map_image_ofSet] at hnd
  have hA₂ : η₂ • A₀ = (𝓢).cl (pt '' (η₂ '' W)) := by
    rw [hA₀, smul_cl]
    congr 1
    rw [← Set.image_smul, Set.image_image, Set.image_image]
    exact Set.image_congr fun x _ => smul_pt η₂ x
  have hsub : ∀ D : Set Ω, D ⊆ K₂ → (𝓢).StrongIn Set.univ D → fix 𝕄 D ≤ fixGroup X →
      (𝓢).Ind D ((𝓢).cl (pt '' (η₂ '' W) ∪ D)) K₂ := fun D hD hDs hDX =>
    ind_of_notDivides_code hDs hK₂s hD (NotDivides.of_subset hnd (Set.image_mono hD)
      ((fixGroup_code D).le.trans hDX))
  have h₀ := hsub A₀ (Set.subset_union_left.trans (subset_cl _ _)) hA₀s hA₀X
  have h₁ := hsub (η₁ • A₀) (Set.subset_union_right.trans (subset_cl _ _))
    (strongIn_smul.2 hA₀s) hA₁X
  refine ⟨A₀, inferInstance, hA₀X, η₂, hη₂, ?_⟩
  rw [← hinter]
  refine Str.ind_of_triangle hS h₀ h₁ (cl_subset h₁.union (Set.union_subset ?_ ?_))
    (strongIn_smul.2 hA₀s) ?_ (Set.subset_inter ?_ ?_)
  · exact (Set.subset_union_left.trans (subset_cl _ _)).trans Set.subset_union_left
  · exact h₀.subset_right.trans Set.subset_union_right
  · rw [hinter, ← smul_bddElems_of_mem hη₂]
    exact Set.smul_set_mono hEA₀
  · rw [hA₂]
    exact cl_mono Set.subset_union_left
  · rw [hA₂]
    exact cl_mono Set.subset_union_left

/-- Conjugating the group of the automorphisms that fix a set. -/
theorem conj_mem_fix {f τ : G} (h : ∀ z ∈ A, f • z = τ • z) : τ⁻¹ * f ∈ fix 𝕄 A :=
  mem_fix.2 fun z hz => by rw [mul_smul, h z hz, inv_smul_smul]

/-- A special case of `P0111.Geometry.fix_bddElems_le`: the automorphism `f` over `E` moves the
elements of `A \ E` out of `A`. Here `A` and `η • A` are independent over `E`, and `η` fixes `X`. -/
theorem mem_fixGroup_of_inter [Small.{0} A] {E : Set Ω} (hAX : fix 𝕄 A ≤ fixGroup X) {η : G}
    (hη : η ∈ fixGroup X) (h : (𝓢).Ind E A (η • A)) {f : G} (hf : f ∈ fix 𝕄 E)
    (hfA : A ∩ f • A = E) : f ∈ fixGroup X := by
  have hS : (𝓢).Good Set.univ := good
  have hA := h.left
  have hfE : f • E = E := smul_eq_of_mem_fix hf subset_rfl
  set B := (𝓢).cl (A ∪ f • A) with hB
  have hAB : A ⊆ B := Set.subset_union_left.trans (subset_cl _ _)
  have hfAB : f • A ⊆ B := Set.subset_union_right.trans (subset_cl _ _)
  have hEA : E ⊆ A := h.subset_left
  have hEη : E ⊆ η • A := h.subset_right
  have hEf : E ⊆ f • A := hfE ▸ Set.smul_set_mono hEA
  -- a copy of `A` that is related to `A` and to `f • A` in the same way as `η • A` to `A`
  let R : Ω → Ω → Prop := fun x y =>
    (y ∈ A ∧ (𝓢).R x y) ∨ (y ∈ f • A ∧ (𝓢).R (f • x) y)
  have hsupp : ∀ x ∈ η • A, x ∉ E → ∀ y ∈ A, y ∉ E → (𝓢).R x y → (𝓢).FullySupported E x y :=
    fun x hx hxE y hy hyE hxy => (h.adj y hy (fun h' => hyE (h.inter ▸ ⟨hy, h'⟩)) x hx
      (fun h' => hxE (h.inter ▸ ⟨h', hx⟩)) ((𝓢).R_symm hxy)).symm
  obtain ⟨σ, hσ, hind, hR⟩ := exists_glue (𝕄 := 𝕄) (A := η • A) (B := B) (C := E)
    (strongIn_smul.2 hA) (strongIn_cl _ _) h.base hEη (hEA.trans hAB) R (by
      rintro x hx hxE y - hyE (⟨hyA, hxy⟩ | ⟨⟨y, hyA, rfl⟩, hxy⟩)
      · exact hsupp x hx hxE y hyA hyE hxy
      · have hyE' : y ∉ E := fun h' => hyE <| by
          have h₁ : f • y ∈ f • E := Set.smul_mem_smul_set h'
          rwa [hfE] at h₁
        intro i hi
        obtain ⟨l, hl, hli, hxl, hyl⟩ := hsupp x hx hxE y hyA hyE' (adj_smul.1 hxy) i hi
        refine ⟨l, hl, hli, hxl, ?_⟩
        have h₂ := (inc_smul (σ := f)).2 hyl
        rwa [mem_fix.1 hf l hl] at h₂)
  have hσE : ∀ z ∈ E, σ • z = z := mem_fix.1 hσ
  have hfz : ∀ z ∈ E, f • z = z := mem_fix.1 hf
  -- this copy is conjugate to `η • A` over `A`
  obtain ⟨ρ, hρ, hρ'⟩ := exists_smul_eq_of_ind (σ := 1) (τ := σ) h
    (by rw [one_smul, one_smul]; exact (hind.mono_right hS hA hEA hAB).symm)
    (fun z hz => by rw [one_smul, hσE z hz]) fun x hx hx' y hy hy' => by
      have hxE : x ∉ E := fun h' => hx' (hEη h')
      have hyE : y ∉ E := fun h' => hy' (hEA h')
      rw [one_smul, adj_comm, hR y hy hyE x (hAB hx) hxE, adj_comm (x := x)]
      exact ⟨fun h' => h'.elim And.right fun h' => absurd (hfA ▸ ⟨hx, h'.1⟩) hxE,
        fun h' => .inl ⟨hx, h'⟩⟩
  -- and it is conjugate to `f • η • A` over `f • A`
  have hf' : (𝓢).Ind E (f • A) (f • η • A) := by
    have h₁ := ind_smul h f
    rwa [hfE] at h₁
  obtain ⟨ρ', hρ₁, hρ₁'⟩ := exists_smul_eq_of_ind (σ := 1) (τ := σ * f⁻¹) hf'
    (by
      rw [one_smul, one_smul, mul_smul, inv_smul_smul]
      exact (hind.mono_right hS (strongIn_smul.2 hA) hEf hfAB).symm)
    (fun z hz => by
      rw [one_smul, mul_smul, inv_smul_eq_iff.2 (hfz z hz).symm, hσE z hz])
    fun x hx hx' y hy hy' => by
      obtain ⟨y, hy, rfl⟩ := hy
      have hy' : f • y ∉ f • A := hy'
      have hxE : x ∉ E := fun h' => hx' (hf'.subset_right h')
      have hyE : y ∉ E := fun h' => hy' (Set.smul_mem_smul_set (hEA h'))
      change (𝓢).R ((1 : G) • x) ((σ * f⁻¹) • f • y) ↔ (𝓢).R x (f • y)
      rw [one_smul, mul_smul, inv_smul_smul, adj_comm, hR y hy hyE x (hfAB hx) hxE,
        adj_comm (x := x)]
      exact ⟨fun h' => h'.elim (fun h' => absurd (hfA ▸ ⟨h'.1, hx⟩) hxE) And.right,
        fun h' => .inr ⟨hx, h'⟩⟩
  -- so all these automorphisms fix `X`
  have k₁ : ρ ∈ fixGroup X := hAX (mem_fix.2 fun z hz => (hρ z hz).trans (one_smul _ z))
  have k₂ : (σ * η)⁻¹ * (ρ * η) ∈ fixGroup X := hAX (conj_mem_fix fun z hz => by
    rw [mul_smul, mul_smul, hρ' _ (Set.smul_mem_smul_set hz)])
  have k₃ : σ * η ∈ fixGroup X := by
    have h₁ := mul_mem (mul_mem k₁ hη) (inv_mem k₂)
    rwa [show ρ * η * ((σ * η)⁻¹ * (ρ * η))⁻¹ = σ * η by group] at h₁
  have k₄ : (σ * η)⁻¹ * (ρ' * f * η) ∈ fixGroup X := hAX (conj_mem_fix fun z hz => by
    rw [mul_smul, mul_smul, hρ₁' _ (Set.smul_mem_smul_set (Set.smul_mem_smul_set hz)), mul_smul,
      inv_smul_smul, mul_smul])
  have k₅ : f⁻¹ * (ρ' * f) ∈ fixGroup X := hAX (conj_mem_fix fun z hz => by
    rw [mul_smul, hρ₁ _ (Set.smul_mem_smul_set hz), one_smul])
  have h₁ := mul_mem (mul_mem (mul_mem k₃ k₄) (inv_mem hη)) (inv_mem k₅)
  rwa [show σ * η * ((σ * η)⁻¹ * (ρ' * f * η)) * η⁻¹ * (f⁻¹ * (ρ' * f))⁻¹ = f by group] at h₁

/-- **Hyperimaginaries are determined by points and lines.** Let `X` be a small set of
hyperimaginaries. Every automorphism that fixes all points and lines with few conjugates over `X`
also fixes `X`. -/
theorem fix_bddElems_le (X : Set (Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄)) [Small.{0} X] :
    fix 𝕄 (bddElems Ω X) ≤ fixGroup X := by
  intro f hf
  obtain ⟨A, hAs, hAX, η, hη, h⟩ := exists_ind_copy (Ω := Ω) X
  have hEA := h.subset_left
  have hfE := smul_eq_of_mem_fix hf subset_rfl
  -- a copy of `A` that is disjoint from `A` and from `f • A`
  obtain ⟨g, hg, hfree⟩ := exists_free (𝕄 := 𝕄) h.left (strongIn_cl (𝓢) (A ∪ f • A)) h.base hEA
    (hEA.trans (Set.subset_union_left.trans (subset_cl _ _)))
  have hgE := smul_eq_of_mem_fix hg subset_rfl
  have h₁ : A ∩ g • A = bddElems Ω X := by
    refine Set.Subset.antisymm ?_ (Set.subset_inter hEA (hgE ▸ Set.smul_set_mono hEA))
    rw [← hfree.inter, Set.inter_comm]
    exact Set.inter_subset_inter_right _ (Set.subset_union_left.trans (subset_cl _ _))
  have h₂ : g • A ∩ f • A = bddElems Ω X := by
    refine Set.Subset.antisymm ?_ (Set.subset_inter (hgE ▸ Set.smul_set_mono hEA)
      (hfE ▸ Set.smul_set_mono hEA))
    rw [← hfree.inter]
    exact Set.inter_subset_inter_right _ (Set.subset_union_right.trans (subset_cl _ _))
  have h₃ := mem_fixGroup_of_inter hAX hη h hg h₁
  have h₄ : g⁻¹ * f ∈ fixGroup X := by
    refine mem_fixGroup_of_inter hAX hη h (mul_mem (inv_mem hg) hf) ?_
    have h₄ := congrArg (g⁻¹ • ·) h₂
    simp only [Set.smul_set_inter, inv_smul_smul] at h₄
    rwa [smul_eq_of_mem_fix (inv_mem hg) subset_rfl, ← mul_smul] at h₄
  have h₅ := mul_mem h₃ h₄
  rwa [mul_inv_cancel_left] at h₅

end Geometry

end P0111
