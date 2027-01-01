module

public import Formalized.P0111.CanonicalBase
public import Formalized.P0111.Flags

/-!
# P0111: canonical bases over quasi-finitary hyperimaginaries

Let `𝕄` be a graph with a geometry `Ω`. This file contains the example that answers a question on
canonical bases.

Let `C` be a strong set that consists of one line of each level, and let `p 0, p 1, …` and `a`, `b`
be independent points that lie on all these lines, except that `a` and `b` are adjacent
(`P0111.Geometry.exists_points`). This edge is fully supported by `C`, and all lines in `C` belong
to the closure of `{p 0, p 1, …}`. So `a` and `b` are independent over this set. But finitely many
lines do not support an edge. Hence `a` and `b` are dependent over every finite set of points and
lines that contains neither of them (`P0111.Geometry.exists_not_subset_bdd`).
-/

@[expose] public section

namespace P0111

open Finset Str FirstOrder FirstOrder.Language MulAction

open scoped FirstOrder.Language.AutGroup Pointwise

namespace Geometry

variable {𝕄 Ω : Type 1} [Language.graph.Structure 𝕄] [Geometry 𝕄 Ω]

local notation "𝓢" => Geometry.str (𝕄 := 𝕄) (Ω := Ω)

local notation "G" => 𝕄 ≃[Language.graph] 𝕄

/-! ### One line of each level -/

/-- There is a point that forms a strong set. -/
theorem exists_strong_point : ∃ z : Ω, (𝓢).lev z = 0 ∧ (𝓢).StrongIn Set.univ {z} := by
  let P : Str PUnit.{2} := ⟨fun _ => 0, fun _ _ => False, fun _ _ => False, False.elim, False.elim,
    False.elim, False.elim, fun _ => id⟩
  have hP : P.Good (({PUnit.unit} : Finset PUnit.{2}) : Set PUnit.{2}) := by
    rw [coe_singleton]
    exact good_singleton rfl
  have hS : (𝓢).Good Set.univ := good
  obtain ⟨z₀⟩ : Nonempty Ω := by
    obtain ⟨x⟩ := nonempty (𝕄 := 𝕄) (Ω := Ω)
    exact ⟨pt x⟩
  obtain ⟨h, h₁, -, h₃⟩ := exists_extend (𝕄 := 𝕄) (Ω := Ω) (g := fun _ => z₀) hP hP.strongIn_empty
    (by constructor <;> simp) (by simpa using hS.strongIn_empty)
  refine ⟨h PUnit.unit, h₁.lev _ (by simp), ?_⟩
  simpa using h₃

/-- Every point in a finite strong set lies on a new line of a given level such that the set with
this line is strong. -/
theorem exists_line [DecidableEq Ω] {H : Finset Ω} (hH : (𝓢).StrongIn Set.univ (H : Set Ω)) {z : Ω}
    (hzH : z ∈ H) (hz : (𝓢).lev z = 0) {i : ℕ} (hi : i ≠ 0) :
    ∃ l ∉ H, (𝓢).lev l = i ∧ (𝓢).I z l ∧ (𝓢).StrongIn Set.univ (insert l H : Finset Ω) := by
  have hS : (𝓢).Good Set.univ := good
  set T := (𝓢).addLine hi hz
  have hiso : ∀ U, IsoOn 𝓢 T some U := fun U =>
    ⟨(Option.some_injective Ω).injOn, fun _ _ => rfl, fun _ _ _ _ => Iff.rfl,
      fun _ _ _ _ => Iff.rfl⟩
  set H' : Finset (Option Ω) := H.image some with hH'
  have hcoe : (H' : Set (Option Ω)) = some '' (H : Set Ω) := coe_image
  have hnone : (none : Option Ω) ∉ H' := by simp [hH']
  have h0 : T.lev none ≠ 0 := hi
  have hcard : #(T.ptsOn H' none) ≤ 1 := by
    refine card_le_one.2 fun x hx y hy => ?_
    have key : ∀ x ∈ T.ptsOn H' none, x = some z := by
      rintro (_ | x) hx
      exacts [((mem_ptsOn.1 hx).2 : False).elim, congrArg some (mem_ptsOn.1 hx).2]
    rw [key x hx, key y hy]
  have hgood : T.Good (H' : Set (Option Ω)) := by
    rw [hcoe]
    exact ((hiso _).good_image subset_rfl).2 (hS.mono hH.closed)
  have hg : IsoOn T 𝓢 (fun x => x.getD z) (H' : Set (Option Ω)) := by
    rw [hcoe]
    exact (hiso _).of_comp (IsoOn.refl 𝓢 _)
  have hgH : (fun x : Option Ω => x.getD z) '' (H' : Set (Option Ω)) = H := by
    rw [hcoe, ← Set.image_comp]
    exact Set.image_id _
  obtain ⟨h, h₁, h₂, h₃⟩ := exists_extend (𝕄 := 𝕄) (good_insert_line hgood hnone h0 hcard)
    (strongIn_insert_line hnone h0 hcard) hg (by rwa [hgH])
  have hmem : ∀ y ∈ H, (some y : Option Ω) ∈ H' := fun y hy => mem_image_of_mem _ hy
  have hh : ∀ y ∈ H, h (some y) = y := fun y hy => h₂ _ (mem_coe.2 (hmem y hy))
  have hn : (none : Option Ω) ∈ ((insert none H' : Finset (Option Ω)) : Set (Option Ω)) :=
    mem_coe.2 (mem_insert_self _ _)
  have hs : ∀ y ∈ H, (some y : Option Ω) ∈ ((insert none H' : Finset _) : Set (Option Ω)) :=
    fun y hy => mem_coe.2 (mem_insert_of_mem (hmem y hy))
  refine ⟨h none, fun hv => ?_, h₁.lev _ hn, ?_, ?_⟩
  · have := h₁.injOn hn (hs _ hv) (hh _ hv).symm
    simp at this
  · have := h₁.inc _ (hs z hzH) _ hn
    rw [hh z hzH] at this
    exact this.2 rfl
  · have e : h '' ((insert none H' : Finset (Option Ω)) : Set (Option Ω)) =
        (insert (h none) H : Finset Ω) := by
      rw [coe_insert, Set.image_insert_eq, coe_insert, hcoe, ← Set.image_comp]
      exact congrArg _ ((Set.image_congr fun y hy => hh y hy).trans (Set.image_id _))
    rwa [e] at h₃

/-- There are a point `z` and lines `l i` of the levels `i + 1` through `z` such that the sets
`{l 0, l 1, …}` and `{z, l 0, l 1, …}` are strong. -/
theorem exists_lines : ∃ (z : Ω) (l : ℕ → Ω), (𝓢).lev z = 0 ∧ (∀ i, (𝓢).lev (l i) = i + 1) ∧
    (∀ i, (𝓢).I z (l i)) ∧ (𝓢).StrongIn Set.univ (Set.range l) ∧
      (𝓢).StrongIn Set.univ (insert z (Set.range l)) := by
  classical
  obtain ⟨z, hz, hzst⟩ := exists_strong_point (𝕄 := 𝕄) (Ω := Ω)
  let I : Type 1 := {H : Finset Ω // (𝓢).StrongIn Set.univ (H : Set Ω) ∧ z ∈ H}
  have hstep : ∀ (i : ℕ) (H : I), ∃ l ∉ H.1, (𝓢).lev l = i + 1 ∧ (𝓢).I z l ∧
      (𝓢).StrongIn Set.univ (insert l H.1 : Finset Ω) := fun i H =>
    exists_line (𝕄 := 𝕄) H.2.1 H.2.2 hz (Nat.succ_ne_zero i)
  choose next hnext using hstep
  let H : ℕ → I := fun n => Nat.rec ⟨{z}, by simpa using hzst, mem_singleton_self z⟩
    (fun i H => ⟨insert (next i H) H.1, (hnext i H).2.2.2, mem_insert_of_mem H.2.2⟩) n
  have hH : ∀ n, ((H n).1 : Set Ω) = insert z ((fun i => next i (H i)) '' Set.Iio n) := fun n => by
    induction n with
    | zero =>
      change (({z} : Finset Ω) : Set Ω) = _
      simp
    | succ n ih =>
      change ((insert (next n (H n)) (H n).1 : Finset Ω) : Set Ω) = _
      rw [coe_insert, ih, Set.insert_comm]
      refine congrArg (insert z) ((Set.image_insert_eq (f := fun i => next i (H i))).symm.trans
        (congrArg _ (Set.ext fun k => ?_)))
      simp only [Set.mem_insert_iff, Set.mem_Iio]
      omega
  set l : ℕ → Ω := fun i => next i (H i) with hl
  have hlev : ∀ i, (𝓢).lev (l i) = i + 1 := fun i => (hnext i (H i)).2.1
  have hinc : ∀ i, (𝓢).I z (l i) := fun i => (hnext i (H i)).2.2.1
  have hinj : Function.Injective l := fun i j hij => by
    have := congrArg (𝓢).lev hij
    rw [hlev, hlev] at this
    omega
  have hst : (𝓢).StrongIn Set.univ (insert z (Set.range l)) := by
    refine strongIn_of_forall_finset (Set.subset_univ _) fun F hF => ?_
    obtain ⟨n, hn⟩ : ∃ n, ∀ i, l i ∈ F → i < n := by
      refine ⟨F.sup (𝓢).lev, fun i hi => ?_⟩
      have := le_sup (f := (𝓢).lev) hi
      rw [hlev] at this
      omega
    refine ⟨(H n).1, ?_, ?_, (H n).2.1⟩
    · rw [hH]
      exact Set.insert_subset_insert (Set.image_subset_range _ _)
    · rw [hH]
      intro x hx
      rcases hF hx with rfl | ⟨i, rfl⟩
      exacts [.inl rfl, .inr ⟨i, hn i (mem_coe.1 hx), rfl⟩]
  refine ⟨z, l, hz, hlev, hinc, hst.trans ?_, hst⟩
  -- the set of the lines is strong in the set with `z`
  have hzl : z ∉ Set.range l := by
    rintro ⟨i, hi⟩
    have := hlev i
    rw [hi, hz] at this
    omega
  have hload : ∀ F : Finset Ω, (F : Set Ω) ⊆ Set.range l → (𝓢).load F z < a := fun F hF => by
    have h₁ : ∑ x ∈ F, (𝓢).inc z x = ∑ i ∈ F.image (𝓢).lev, c i := by
      rw [sum_image fun x hx y hy hxy => ?_]
      · refine sum_congr rfl fun x hx => ?_
        obtain ⟨i, rfl⟩ := hF (mem_coe.2 hx)
        exact inc_eq (hinc i)
      · obtain ⟨i, rfl⟩ := hF hx
        obtain ⟨j, rfl⟩ := hF hy
        rw [hlev, hlev] at hxy
        rw [show i = j by omega]
    have h₂ : F.image (𝓢).lev ⊆ Icc 1 (F.sup (𝓢).lev) := fun i hi => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
      obtain ⟨j, rfl⟩ := hF (mem_coe.2 hx)
      have h₃ := le_sup (f := (𝓢).lev) hx
      rw [hlev] at h₃ ⊢
      exact mem_Icc.2 ⟨by omega, h₃⟩
    calc (𝓢).load F z = ∑ i ∈ F.image (𝓢).lev, c i := h₁
      _ ≤ ∑ i ∈ Icc 1 (F.sup (𝓢).lev), c i :=
        sum_le_sum_of_subset_of_nonneg h₂ fun i _ _ => (c_pos i).le
      _ < a := sum_c_lt _
  refine ⟨⟨Set.subset_insert _ _, fun x hx hx' T hT hTx => ?_, fun x hx hx' F hF => ?_⟩,
    fun X hX hX' => ?_⟩
  · obtain rfl := hx.resolve_right hx'
    have hT0 : T = ∅ := eq_empty_of_forall_notMem fun y hy => (𝓢).I_right (hTx y hy) hz
    rw [hT0, Finset.card_empty, hz]
    exact N_pos 0
  · obtain rfl := hx.resolve_right hx'
    exact (hload F hF).le
  · have hzX : z ∈ X := by
      by_contra hzX
      refine hX' fun x hx => (hX.subset hx).resolve_left ?_
      rintro rfl
      exact hzX hx
    have hcut : cut X (Set.range l) = X.erase z := by
      ext x
      rw [mem_cut, mem_erase]
      constructor
      · rintro ⟨hx, hx'⟩
        exact ⟨fun h => hzl (h ▸ hx'), hx⟩
      · rintro ⟨hxz, hx⟩
        exact ⟨hx, (hX.subset (mem_coe.2 hx)).resolve_left hxz⟩
    have h₁ := δ_insert_point (S := 𝓢) (notMem_erase z X) hz
    have h₂ : ∑ y ∈ X.erase z, (𝓢).price (X.erase z) z y = 0 := sum_eq_zero fun y hy => by
      refine ite_eq_right fun h => ?_
      obtain ⟨hyz, hy⟩ := mem_erase.1 hy
      obtain ⟨i, rfl⟩ := (hX.subset (mem_coe.2 hy)).resolve_left hyz
      have := (𝓢).R_left ((𝓢).R_symm h)
      rw [hlev] at this
      omega
    rw [insert_erase hzX, h₂] at h₁
    have h₃ := hload (X.erase z) (by rw [← hcut]; exact coe_cut_subset _ _)
    rw [hcut]
    linarith

/-! ### The points -/

/-- There are points `p 0, p 1, …` and adjacent points `a` and `b` outside the closure `U` of
`{p 0, p 1, …}` that are independent over `U`. -/
theorem exists_points : ∃ (p : ℕ → 𝕄) (a b : 𝕄) (U : Set Ω),
    (𝓢).cl (Set.range fun n => pt (p n)) = U ∧ pt a ∉ U ∧ pt b ∉ U ∧ (𝓢).R (pt a) (pt b) ∧
      (𝓢).Ind U ((𝓢).cl (insert (pt a) U)) ((𝓢).cl (insert (pt b) U)) := by
  classical
  have hS : (𝓢).Good Set.univ := good
  obtain ⟨z, l, hz, hlev, hinc, hCst, hAst⟩ := exists_lines (𝕄 := 𝕄) (Ω := Ω)
  set C := Set.range l with hC
  set A := insert z C with hA
  have hCA : C ⊆ A := Set.subset_insert z C
  have hzC : z ∉ C := by
    rintro ⟨i, hi⟩
    have := hlev i
    rw [hi, hz] at this
    omega
  have hCs : Small.{0} C := inferInstance
  have hAs : Small.{0} A := inferInstanceAs (Small.{0} (insert z C : Set Ω))
  -- images of `A` under automorphisms over `C`
  have himage : ∀ σ ∈ fix 𝕄 C, σ • A = insert (σ • z) C := fun σ hσ => by
    rw [hA, Set.smul_set_insert, smul_eq_of_mem_fix hσ subset_rfl]
  have hnotC : ∀ σ ∈ fix 𝕄 C, σ • z ∉ C := fun σ hσ h => hzC <| by
    have h₁ := mem_fix.1 hσ _ h
    rw [smul_left_cancel_iff] at h₁
    rwa [h₁] at h
  have hincσ : ∀ σ ∈ fix 𝕄 C, ∀ i, (𝓢).I (σ • z) (l i) := fun σ hσ i => by
    have h := (inc_smul (σ := σ)).2 (hinc i)
    rwa [mem_fix.1 hσ _ ⟨i, rfl⟩] at h
  have hFS : ∀ σ ∈ fix 𝕄 C, ∀ τ ∈ fix 𝕄 C, (𝓢).FullySupported C (σ • z) (τ • z) :=
    fun σ hσ τ hτ i hi => ⟨l (i - 1), ⟨_, rfl⟩, by rw [hlev]; omega, hincσ σ hσ _, hincσ τ hτ _⟩
  -- a free sequence of points
  obtain ⟨s, -, hs⟩ := exists_isFreeSeq (𝕄 := 𝕄) hAst hCst hCA
  set P := Set.range fun n => s n • z with hP
  set U := C ∪ P with hU
  have hcopies : ∀ n, copies C A s (range n) ⊆ U := fun n => by
    refine Set.union_subset Set.subset_union_left (Set.iUnion₂_subset fun k _ => ?_)
    rw [himage _ (hs.mem_fix k)]
    exact Set.insert_subset (.inr ⟨k, rfl⟩) Set.subset_union_left
  have hUst : (𝓢).StrongIn Set.univ U := by
    refine strongIn_of_forall_finset (Set.subset_univ _) fun F hF => ?_
    have h : ∀ x, ∃ k, x ∈ F → x ∈ C ∨ s k • z = x := fun x => by
      by_cases hx : x ∈ F
      · rcases hF (mem_coe.2 hx) with h | ⟨k, h⟩
        exacts [⟨0, fun _ => .inl h⟩, ⟨k, fun _ => .inr h⟩]
      · exact ⟨0, fun h => absurd h hx⟩
    choose k hk using h
    refine ⟨copies C A s (range (F.sup k + 1)), hcopies _, fun x hx => ?_, hs.strongIn_copies _⟩
    rcases hk x (mem_coe.1 hx) with h | h
    · exact subset_copies C A s _ h
    · refine smul_subset_copies C A s (mem_range.2 (Nat.lt_succ_of_le (le_sup (mem_coe.1 hx)))) ?_
      rw [himage _ (hs.mem_fix _)]
      exact .inl h.symm
  have hinj : Function.Injective fun n => s n • z := by
    refine Function.Injective.of_lt_imp_ne fun m n hmn hmn' => hnotC _ (hs.mem_fix n) ?_
    have hmn' : s m • z = s n • z := hmn'
    refine (hs.free n).inter ▸ ⟨?_, Set.smul_mem_smul_set (.inl rfl)⟩
    rw [← hmn']
    exact smul_subset_copies C A s (mem_range.2 hmn) (Set.smul_mem_smul_set (.inl rfl))
  -- the closure of these points
  have hcl : (𝓢).cl P = U := by
    refine (cl_subset hUst Set.subset_union_right).antisymm
      (Set.union_subset ?_ (subset_cl _ _))
    rintro _ ⟨i, rfl⟩
    by_contra hi
    obtain ⟨T, hT, hTc⟩ := (Set.infinite_range_of_injective hinj).exists_subset_card_eq
      (N ((𝓢).lev (l i)))
    refine ((strongIn_cl (𝓢) P).closed.line (l i) (Set.mem_univ _) hi T
      (hT.trans (subset_cl _ _)) fun x hx => ?_).ne hTc
    obtain ⟨n, rfl⟩ := hT (mem_coe.2 hx)
    exact hincσ _ (hs.mem_fix n) i
  have hUs : Small.{0} U := by
    rw [← hcl]
    infer_instance
  -- two more points
  obtain ⟨σ, hσ, hfree⟩ := exists_free (𝕄 := 𝕄) hAst hUst hCst hCA Set.subset_union_left
  have hVst := hfree.union
  rw [himage σ hσ] at hfree hVst
  have hV : insert (σ • z) C ∪ U = insert (σ • z) U := by
    rw [Set.insert_union, Set.union_eq_self_of_subset_left Set.subset_union_left]
  rw [hV] at hVst
  have hVs : Small.{0} (insert (σ • z) U : Set Ω) := inferInstance
  obtain ⟨τ, hτ, hind, hR⟩ := exists_glue (𝕄 := 𝕄) hAst hVst hCst hCA
    (Set.subset_union_left.trans (Set.subset_insert _ U)) (fun x y => x = z ∧ y = σ • z) (by
      rintro _ - - _ - - ⟨rfl, rfl⟩
      have h := hFS 1 (one_mem _) σ hσ
      rwa [one_smul] at h)
  rw [himage τ hτ] at hind
  have hσU : σ • z ∉ U := fun h => hnotC σ hσ (hfree.inter ▸ ⟨.inl rfl, h⟩)
  have hτV : τ • z ∉ insert (σ • z) U := fun h => hnotC τ hτ (hind.inter ▸ ⟨.inl rfl, h⟩)
  have hτU : τ • z ∉ U := fun h => hτV (.inr h)
  have hadj : (𝓢).R (τ • z) (σ • z) :=
    (hR z (.inl rfl) hzC _ (.inl rfl) (hnotC σ hσ)).2 ⟨rfl, rfl⟩
  have hCU : C ⊆ U := Set.subset_union_left
  have hW : insert (τ • z) C ∪ U = insert (τ • z) U := by
    rw [Set.insert_union, Set.union_eq_self_of_subset_left hCU]
  have hWst : (𝓢).StrongIn Set.univ (insert (τ • z) U) := by
    have h := (hind.mono_right hS hUst hCU (Set.subset_insert _ U)).union
    rwa [hW] at h
  -- independence over the closure
  have hindU : (𝓢).Ind U (insert (σ • z) U) (insert (τ • z) U) := by
    refine ⟨hVst, hWst, ?_, ?_, fun x hx y hy hxy => ?_, fun x hx hx' y hy hy' _ => ?_⟩
    · refine Set.Subset.antisymm ?_ (Set.subset_inter (Set.subset_insert _ _)
        (Set.subset_insert _ _))
      rintro x ⟨hx, rfl | hx'⟩
      exacts [absurd hx hτV, hx']
    · have h : insert (σ • z) U ∪ insert (τ • z) U = insert (τ • z) C ∪ insert (σ • z) U := by
        rw [Set.union_insert, Set.insert_union, Set.union_self, Set.insert_union,
          Set.union_eq_self_of_subset_left (hCU.trans (Set.subset_insert _ U))]
      rw [h]
      exact hind.union
    · -- the line `y` belongs to `U`
      have hyU : y ∈ U := by
        have h : ∀ ρ : G, y = ρ • z → y ∈ U := fun ρ hρ => by
          have h₁ := (𝓢).I_right hxy
          rw [hρ, lev_smul, hz] at h₁
          exact absurd rfl h₁
        rcases hy with (h' | h') | (h' | h')
        exacts [h σ h', h', h τ h', h']
      exact hx.imp (fun hx => ⟨hx, .inr hyU⟩) fun hx => ⟨hx, .inr hyU⟩
    · have hx : x = σ • z := hx.resolve_right fun h => hx' (.inr h)
      have hy : y = τ • z := hy.resolve_right fun h => hy' (.inr h)
      rw [hx, hy]
      exact fun i hi => (hFS σ hσ τ hτ i hi).imp fun l hl => ⟨hCU hl.1, hl.2⟩
  have hpt : ∀ ρ : G, ∃ x : 𝕄, pt x = ρ • z := fun ρ =>
    (lev_eq_zero_iff (𝕄 := 𝕄) _).1 ((lev_smul ρ z).trans hz)
  choose q hq using hpt
  refine ⟨fun n => q (s n), q σ, q τ, U, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hq]
    exact hcl
  · rwa [hq]
  · rwa [hq]
  · rw [hq, hq]
    exact (𝓢).R_symm hadj
  · rw [hq, hq, cl_eq_self hVst, cl_eq_self hWst]
    exact hindU

/-! ### Canonical bases -/

theorem fixGroup_ofElem (x : 𝕄) :
    fixGroup ({Hyperimaginary.ofElem x} : Set (Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄)) =
      fix 𝕄 ({pt x} : Set Ω) := by
  have h := fixGroup_ofSet (Ω := Ω) {x}
  rwa [Hyperimaginary.ofSet, Set.image_singleton, Set.image_singleton] at h

theorem bddElems_subset_of_subset_bdd' {B X Y : Set (Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄)}
    [Small.{0} B] (hY : Y ⊆ bdd B) (hX : X ⊆ bdd Y) : bddElems Ω X ⊆ bddElems Ω Y := by
  obtain ⟨Y₀, -, h₁, h₂⟩ := exists_small_eq Ω hY
  have h₃ : bdd Y = bdd Y₀ := by
    ext e
    rw [mem_bdd_iff, mem_bdd_iff, h₂]
  rw [← bddElems_congr h₂]
  exact bddElems_subset_of_subset_bdd (h₃ ▸ hX)

/-- **A property of canonical bases fails.** There are elements `a` and `b` and a countable set `B`
with `b ∈ B` such that no quasi-finitary hyperimaginary `b' ∈ bdd B` with `b ∈ bdd b'` has the
following property: the canonical base of `a` over `b'` is bounded over the canonical base of `a`
over `B`. -/
theorem exists_not_subset_bdd (Ω : Type 1) [Geometry 𝕄 Ω] :
    ∃ (a b : 𝕄) (B : Set 𝕄), B.Countable ∧ b ∈ B ∧
      ∀ b' : Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄, IsQuasiFinitary b' →
        b' ∈ bdd (Hyperimaginary.ofElem '' B) → Hyperimaginary.ofElem b ∈ bdd {b'} →
          ∀ C C', IsCanonicalBaseOver C (fun _ : Fin 1 => a) {b'} →
            IsCanonicalBaseOver C' (fun _ : Fin 1 => a) (Hyperimaginary.ofElem '' B) →
              ¬ C ⊆ bdd C' := by
  obtain ⟨p, a, b, U, hU, haU, hbU, hab, hind⟩ := exists_points (𝕄 := 𝕄) (Ω := Ω)
  have hUst : (str 𝕄 : Str Ω).StrongIn Set.univ U := hU ▸ strongIn_cl _ _
  have hUs : Small.{0} U := hU ▸ inferInstance
  set Z : Set 𝕄 := Set.range p with hZ
  have hBc : (insert b Z).Countable := (Set.countable_range p).insert b
  refine ⟨a, b, insert b Z, hBc, .inl rfl, fun b' hb' hb'B hbb' C C' hC hC' hCC' => ?_⟩
  have := hBc.to_subtype
  have hptZ : (pt '' Z : Set Ω) = Set.range fun n => pt (p n) := (Set.range_comp pt p).symm
  -- the points and lines with few conjugates
  have hEZ : bddElems Ω (Hyperimaginary.ofSet Language.graph Z) = U := by
    rw [bddElems_eq_cl (fixGroup_ofSet Z), hptZ, hU]
  have hEB : bddElems Ω (Hyperimaginary.ofSet Language.graph (insert b Z)) =
      (str 𝕄).cl (insert (pt b) U) := by
    rw [bddElems_eq_cl (fixGroup_ofSet (insert b Z)), Set.image_insert_eq, hptZ,
      Set.insert_eq, Set.union_comm, ← cl_union_cl, hU, Set.union_comm, ← Set.insert_eq]
  -- the closure of `Z` is a base of `a` over `B`
  set M := bdd (Hyperimaginary.ofSet Language.graph Z) with hM
  have hZM : Hyperimaginary.ofSet Language.graph Z ⊆ M := subset_bdd _
  have hEM : bddElems Ω M = U := by
    refine Set.Subset.antisymm (hEZ ▸ bddElems_subset_of_subset_bdd subset_rfl) ?_
    rw [← hEZ]
    exact bddElems_subset hZM
  have hMB : M ⊆ bdd (Hyperimaginary.ofSet Language.graph (insert b Z)) :=
    bdd_mono (Set.image_mono (Set.subset_insert b Z))
  have hfixM : fix 𝕄 U ≤ fixGroup M := by
    rw [← hEM]
    exact fix_bddElems_le_of_subset_bdd subset_rfl
  have hbase : IsBaseOver M (fun _ : Fin 1 => a)
      (Hyperimaginary.ofSet Language.graph (insert b Z)) := by
    refine ⟨hMB, fun e he => ?_, ?_, fun σ hσ => ?_⟩
    · obtain ⟨M₀, hM₀, hM₀s, h⟩ := exists_small_eq Ω (subset_rfl : M ⊆ M)
      exact mem_bdd_of_small hM₀ fun σ _ hσ => he σ (h.le hσ)
    · rw [independent_iff_isBase (Ω := Ω) hMB, hEM, hEB]
      exact hind
    · have hσ : σ ∈ fixGroup M := hσ
      have hσU : σ ∈ fix 𝕄 U := mem_fix.2 fun u hu => by
        rw [← hEZ] at hu
        exact smul_code_eq_iff.1 (hσ _ (code_mem_bdd_iff.2 hu))
      exact sameLascarTypeOver hUst hfixM (inv_mem hσU) (aut_inv_apply_self σ a)
  -- the canonical base over `b'` has only finitely many points and lines
  set D := bddElems Ω C with hD
  have hDU : D ⊆ U := by
    rw [← hEM]
    refine (bddElems_subset_of_subset_bdd' hC'.subset_bdd hCC').trans (bddElems_subset ?_)
    exact hC'.subset_of_isBaseOver M hbase
  obtain ⟨F, hF, hb'F⟩ := hb'
  have hDF : D.Finite := by
    have := hF.countable.to_subtype
    have h₁ : D ⊆ bddElems Ω {b'} := bddElems_subset_of_subset_bdd hC.subset_bdd
    have h₂ : bddElems Ω {b'} ⊆ bddElems Ω (Hyperimaginary.ofSet Language.graph F) :=
      bddElems_subset_of_subset_bdd (Set.singleton_subset_iff.2 hb'F)
    have h₃ : bddElems Ω (Hyperimaginary.ofSet Language.graph F) =
        ((str 𝕄 : Str Ω).hull Set.univ (hF.image pt).toFinset : Finset Ω) := by
      rw [bddElems_eq_cl (fixGroup_ofSet F), Good.coe_hull good, Set.Finite.coe_toFinset]
    exact ((finite_toSet _).subset h₃.le).subset (h₁.trans h₂)
  have hbD : pt b ∈ bddElems Ω {b'} :=
    bddElems_subset_of_subset_bdd (Set.singleton_subset_iff.2 hbb')
      (subset_bddElems (fixGroup_ofElem b).le rfl)
  -- so the edge between `a` and `b` is not supported
  have h := (independent_iff_isBase (Ω := Ω) hC.subset_bdd a).1 hC.independent
  rw [← hD] at h
  have hinter : ∀ x, x ∈ (str 𝕄).cl (insert (pt a) D) → x ∈ bddElems Ω {b'} → x ∈ U :=
    fun x hx hx' => hDU (h.inter ▸ ⟨hx, hx'⟩)
  have h₁ : pt a ∈ (str 𝕄).cl (insert (pt a) D) := subset_cl _ _ (Set.mem_insert _ D)
  have h₂ : pt a ∉ bddElems Ω {b'} := fun h' => haU (hinter _ h₁ h')
  have h₃ : pt b ∉ (str 𝕄).cl (insert (pt a) D) := fun h' => hbU (hinter _ h' hbD)
  have h₄ := h.adj _ h₁ h₂ _ hbD h₃ hab
  have : Nonempty Ω := ⟨pt a⟩
  choose! l hl using h₄
  refine Set.infinite_range_of_injective (f := fun i => l (i + 1)) (fun i j hij => ?_)
    (hDF.subset ?_)
  · have h₅ := (hl (i + 1) (Nat.succ_ne_zero i)).2.1
    have h₆ := (hl (j + 1) (Nat.succ_ne_zero j)).2.1
    have hij : l (i + 1) = l (j + 1) := hij
    rw [hij, h₆] at h₅
    omega
  · rintro _ ⟨i, rfl⟩
    exact (hl (i + 1) (Nat.succ_ne_zero i)).1

end Geometry

end P0111
