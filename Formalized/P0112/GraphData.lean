module

public import Formalized.P0112.Span
public import Formalized.P0112.Witness

/-!
# Families of functions on a regular type

Let `x₀` be a tuple whose type over the small set `C` is regular. The realizations of this type are
called points. Let `σ` be a finite index set with a distinguished index `z₀`, and let `c₀, c₁, …` be
an indiscernible sequence over `C` of `σ`-tuples of points. We regard such a tuple as a point of the
graph of a function: the coordinate with index `z₀` is the value, and the other coordinates are the
arguments. Suppose that the coordinates of each `cᵢ` are independent over `C`, that the arguments of
the `cᵢ` form a Morley sequence over `C`, and that the values form a Morley sequence over `C`, too,
if there are arguments. Suppose also that the first `k` terms of the sequence are independent over
`C`, and that the first `k + 1` terms are not. Then the function belongs to a family with `k`
degrees of freedom: `k` values determine the function, and they can be chosen freely.

* `FirstOrder.Language.GraphData`: such a function is given by a set `B` of parameters, a set `F`
  that contains fixed arguments, the values `t₁, …, tₖ` at these arguments, and a generic point `q`
  of the graph. The field `subset_span` says that the values `tᵢ` are determined by `F` and any `k`
  generic points of the graph that are independent over `B`.
* `FirstOrder.Language.exists_graphData`: an indiscernible sequence as above gives these data.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {C : Set 𝕄} {ρ : Type u₁}
  {x₀ : ρ → 𝕄} {σ : Type u₂} {z₀ : σ} {k : ℕ}

/-- The entries of the arguments of a tuple of points: these are all coordinates except the one with
index `z₀`. -/
def argsOf (z₀ : σ) (e : σ → ρ → 𝕄) : Set 𝕄 := ⋃ s ∈ ({z₀}ᶜ : Set σ), range (e s)

variable (L) in
/-- A function in a family with `k` degrees of freedom on the realizations of a regular type. -/
structure GraphData (κ : Cardinal.{w}) (C : Set 𝕄) (x₀ : ρ → 𝕄) (z₀ : σ) (k : ℕ) where
  /-- The parameters of the function. -/
  B : Set 𝕄
  /-- The entries of the fixed arguments. -/
  F : Set 𝕄
  /-- The values at the first `k` fixed arguments. -/
  t : Fin k → ρ → 𝕄
  /-- A generic point of the graph. -/
  q : σ → ρ → 𝕄
  smallerThan_B : SmallerThan κ B
  base_subset : C ⊆ B
  F_subset : F ⊆ B
  t_subset (i : Fin k) : range (t i) ⊆ B
  conjOver_t (i : Fin k) : L.ConjOver C x₀ (t i)
  conjOver_q (s : σ) : L.ConjOver C x₀ (q s)
  /-- The values are free over the arguments. -/
  isFree_t : L.IsFree C F t
  /-- The values determine the function. -/
  B_subset : B ⊆ L.span C x₀ (F ∪ ⋃ i, range (t i))
  isFree_args : L.IsFree C B fun s : {s // s ≠ z₀} => q s
  /-- The value at the generic argument depends on the function and the argument. -/
  value_subset : range (q z₀) ⊆ L.span C x₀ (B ∪ argsOf z₀ q)
  /-- If the function has arguments, then the first values and the generic point are free. -/
  isFree_sum (h : ∃ s, s ≠ z₀) : L.IsFree C ∅ (Sum.elim t q)
  /-- The function is determined by `k` generic points of the graph. -/
  subset_span (α : Fin k → 𝕄 ≃[L] 𝕄) (hα : ∀ i, (α i).Fixes B)
    (h : L.IndepFam B fun i => α i '' ⋃ s, range (q s)) :
    ⋃ i, range (t i) ⊆ L.span C x₀ (F ∪ ⋃ i, α i '' ⋃ s, range (q s))

/-- The arguments of a tuple, as a union over the indices different from `z₀`. -/
theorem argsOf_eq_iUnion (e : σ → ρ → 𝕄) :
    argsOf z₀ e = ⋃ s : {s // s ≠ z₀}, range (e s) := by
  ext x
  simp [argsOf]

/-- The arguments of a tuple, as the range of a tuple of elements. -/
theorem range_args (e : σ → ρ → 𝕄) :
    (range fun p : {s // s ≠ z₀} × ρ => e p.1 p.2) = argsOf z₀ e := by
  ext x
  simp [argsOf]

theorem argsOf_congr {e e' : σ → ρ → 𝕄} (h : ∀ s ≠ z₀, e s = e' s) : argsOf z₀ e = argsOf z₀ e' :=
  iUnion₂_congr fun s hs => by rw [h s hs]

theorem image_argsOf (α : 𝕄 ≃[L] 𝕄) (e : σ → ρ → 𝕄) :
    α '' argsOf z₀ e = argsOf z₀ fun s => α ∘ e s := by
  simp only [argsOf, image_iUnion₂, range_comp]

/-- The entries of a tuple are those of its value and its arguments. -/
theorem iUnion_range_eq (e : σ → ρ → 𝕄) :
    ⋃ s, range (e s) = range (e z₀) ∪ argsOf z₀ e := by
  rw [argsOf, ← biUnion_insert (s := {z₀}ᶜ) (a := z₀) fun s => range (e s), ← union_singleton,
    compl_union_self, biUnion_univ]

instance SmallerThan.argsOf {κ : Cardinal.{w}} [RegularUncountable κ] [SmallerThan κ ρ] [Finite σ]
    (e : σ → ρ → 𝕄) : SmallerThan κ ↥(argsOf z₀ e) := by
  unfold Language.argsOf
  infer_instance

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄]
  [SmallerThan κ C] [SmallerThan κ ρ] [Finite σ]

include κ

/-- The main step for the recovery of a function. Let `Q₀, Q₁, …` be a Morley sequence over `B ⊇ C`
of tuples of points, such that the first `k` terms are free over `F ⊆ B` and the arguments of `Q₀`
are free over `B`. If fewer than `k` conjugates of `Q₀` over `B` are given that are independent over
`B` from each other and from `Q₀`, then the value of `Q₀` does not depend on `F`, these conjugates
and the arguments of `Q₀`. -/
theorem forkIndep_value (h₀ : L.IsRegularSet κ C (range x₀)) {B F : Set 𝕄} [SmallerThan κ B]
    {Q : ℕ → σ → ρ → 𝕄} (hCB : C ⊆ B) (hFB : F ⊆ B)
    (hQ : L.IsMorleySequenceOver B fun i (p : σ × ρ) => Q i p.1 p.2)
    (hx : ∀ s, L.ConjOver C x₀ (Q 0 s))
    (hargs : L.IsFree C B fun s : {s // s ≠ z₀} => Q 0 s)
    (hfree : L.IsFree C F fun p : Fin k × σ => Q p.1 p.2) {ι : Type u₃} [Finite ι]
    (hι : Nat.card ι < k) {α : ι → 𝕄 ≃[L] 𝕄} (hα : ∀ i, (α i).Fixes B)
    (h : L.IndepFam B fun i => α i '' ⋃ s, range (Q 0 s))
    (hw : L.ForkIndep B (⋃ i, α i '' ⋃ s, range (Q 0 s)) (⋃ s, range (Q 0 s))) :
    L.ForkIndep C (range (Q 0 z₀))
      (F ∪ (⋃ i, α i '' ⋃ s, range (Q 0 s)) ∪ argsOf z₀ (Q 0)) := by
  classical
  have hF : SmallerThan κ F := .of_subset hFB
  set w : Set 𝕄 := ⋃ i, α i '' ⋃ s, range (Q 0 s) with hw_def
  by_contra hbad
  -- the arguments and the values of the conjugates
  let Y : Set 𝕄 := ⋃ i, argsOf z₀ fun s => α i ∘ Q 0 s
  let Z (i : ι) : ρ → 𝕄 := α i ∘ Q 0 z₀
  have hwYZ : w ⊆ Y ∪ ⋃ i, range (Z i) := by
    refine iUnion_subset fun i => ?_
    rw [iUnion_range_eq (z₀ := z₀), image_union, image_argsOf, ← range_comp]
    exact union_subset ((subset_iUnion (fun i => range (Z i)) i).trans subset_union_right)
      ((subset_iUnion (fun i => argsOf z₀ fun s => α i ∘ Q 0 s) i).trans subset_union_left)
  have hYw : Y ⊆ w := by
    refine iUnion_mono fun i => ?_
    rw [← image_argsOf]
    refine image_mono ?_
    rw [iUnion_range_eq (z₀ := z₀)]
    exact subset_union_right
  -- the arguments of the conjugates are free over `B`
  have hY : L.ForkIndep C Y B := by
    refine (IndepFam.descend (C := C) (A := B) (u := fun i => argsOf z₀ fun s => α i ∘ Q 0 s)
      ?_ fun i => ?_).2
    · rw [union_eq_right.2 hCB]
      refine h.mono fun i => ?_
      rw [← image_argsOf, iUnion_range_eq (z₀ := z₀)]
      exact image_mono subset_union_right
    · have := (hargs.image ((hα i).mono hCB)).forkIndep_iUnion
      rwa [(hα i).image_eq, ← argsOf_eq_iUnion fun s => α i ∘ Q 0 s] at this
  -- we make the Morley sequence indiscernible over the conjugates
  have hrange : (range fun p : σ × ρ => Q 0 p.1 p.2) = ⋃ s, range (Q 0 s) := by
    ext x
    simp
  obtain ⟨τ, hτ, hind⟩ := ForkIndep.exists_fixes_isIndiscernibleSeq (by rwa [hrange]) hQ.1
  have hτB : τ.Fixes B := hτ.mono subset_union_left
  let g (i : ℕ) (s : σ) : ρ → 𝕄 := τ ∘ Q i s
  have hg₀ (s : σ) : g 0 s = Q 0 s := Equiv.fixes_range_iff.1 <| hτ.mono <| Subset.trans
    (by rw [hrange]; exact subset_iUnion (fun s => range (Q 0 s)) s) subset_union_right
  have hS := (hQ.image_of_fixes hτB).forkIndep_of_isIndiscernibleSeq hind
  -- so the values of the new sequence depend on their arguments, `F` and the conjugates
  have hbad' (i : ℕ) : ¬ L.ForkIndep C (range (g i z₀)) (F ∪ w ∪ argsOf z₀ (g i)) := by
    obtain ⟨ν, hν, hνg⟩ := hind.conjOver 0 i
    have hν' (s : σ) : ν ∘ Q 0 s = g i s := by
      rw [← hg₀]
      exact funext fun r => congr_fun hνg (s, r)
    have h₁ := (IndepOf.image_iff forkSmall_isInvariant ν).not.2 hbad
    rwa [(hν.mono (hCB.trans subset_union_left)).image_eq, ← range_comp, image_union, image_union,
      (hν.mono (hFB.trans subset_union_left)).image_eq, (hν.mono subset_union_right).image_eq,
      image_argsOf, hν', funext hν'] at h₁
  -- the first `k` values are free over their arguments, `F` and the arguments of the conjugates
  have hgF : L.IsFree C F fun p : Fin k × σ => g p.1 p.2 := by
    have := hfree.image (hτB.mono hCB)
    rwa [(hτB.mono hFB).image_eq] at this
  have hG : L.ForkIndep C (⋃ p : Fin k × σ, range (g p.1 p.2)) (F ∪ Y) := by
    have h₁ := hgF.forkIndep_iUnion
    have h₂ : L.ForkIndep B Y (⋃ p : Fin k × σ, range (g p.1 p.2)) := by
      refine hS.mono hYw (Subset.trans (iUnion_subset ?_) subset_union_right)
      rintro ⟨i, s⟩ _ ⟨r, rfl⟩
      exact ⟨i, mem_univ _, (s, r), rfl⟩
    indep only [h₁, h₂, hY, hFB, hCB]
  have hZ : L.IsFree C (F ∪ Y ∪ ⋃ i : Fin k, argsOf z₀ (g i)) fun i : Fin k => g i z₀ := by
    refine (hgF.indepFam.isFree hG).regroup (f := fun i : Fin k => (i, z₀))
      (fun i j h => congrArg Prod.fst h) (union_subset_union_right _ (iUnion_subset fun i =>
        iUnion₂_subset fun s hs => ?_))
    exact subset_biUnion_of_mem (u := fun p : Fin k × σ => range (g p.1 p.2)) (x := (i, s))
      (by rintro ⟨j, hj⟩; exact hs (congrArg Prod.snd hj).symm)
  -- but they lie in the span of these sets and fewer than `k` further points
  have hC (β : 𝕄 ≃[L] 𝕄) (hβ : β.Fixes B) (s : σ) : L.ConjOver C x₀ (β ∘ Q 0 s) :=
    (hx s).trans ⟨β, hβ.mono hCB, rfl⟩
  have hgx (i : ℕ) : L.ConjOver C x₀ (g i z₀) := by
    refine ((hx z₀).trans ?_ : L.ConjOver C x₀ _)
    rw [← hg₀]
    exact ((hind.conjOver 0 i).mono (hCB.trans subset_union_left)).comp fun r => (z₀, r)
  have hcard := hZ.card_le h₀ (fun i => hgx i) (fun i => hC (α i) (hα i) z₀) fun i =>
    (range_subset_span_of_not_forkIndep (hgx i) (hbad' i)).trans (span_mono ?_)
  · rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
    exact hcard.not_gt hι
  · refine union_subset (union_subset ?_ ?_) ?_
    · exact (subset_union_left.trans subset_union_left).trans subset_union_left
    · exact hwYZ.trans (union_subset_union_left _
        (subset_union_right.trans subset_union_left))
    · exact ((subset_iUnion (fun i : Fin k => argsOf z₀ (g i)) i).trans
        subset_union_right).trans subset_union_left

/-- **Recovery.** Let `B ⊇ C` be a set of parameters in the span of `F ⊆ B` and `k` points `tᵢ`. Let
`Q₀, Q₁, …` be a Morley sequence over `B` of tuples of points, such that the first `k` terms are
free over `F`, the arguments of `Q₀` are free over `B`, and the value of `Q₀` lies in the span of
`B` and the arguments. If `k` conjugates of `Q₀` over `B` are independent over `B`, then the points
`tᵢ` lie in the span of `F` and these conjugates. -/
theorem iUnion_range_subset_span (h₀ : L.IsRegularSet κ C (range x₀)) {B F : Set 𝕄}
    [SmallerThan κ B] {t : Fin k → ρ → 𝕄} {Q : ℕ → σ → ρ → 𝕄} (hCB : C ⊆ B) (hFB : F ⊆ B)
    (hQ : L.IsMorleySequenceOver B fun i (p : σ × ρ) => Q i p.1 p.2)
    (hx : ∀ s, L.ConjOver C x₀ (Q 0 s)) (ht : ∀ i, L.ConjOver C x₀ (t i))
    (hB : B ⊆ L.span C x₀ (F ∪ ⋃ i, range (t i)))
    (hq : L.IndepFam C fun s => range (Q 0 s))
    (hargs : L.IsFree C B fun s : {s // s ≠ z₀} => Q 0 s)
    (hval : range (Q 0 z₀) ⊆ L.span C x₀ (B ∪ argsOf z₀ (Q 0)))
    (hfree : L.IsFree C F fun p : Fin k × σ => Q p.1 p.2) (α : Fin k → 𝕄 ≃[L] 𝕄)
    (hα : ∀ i, (α i).Fixes B) (h : L.IndepFam B fun i => α i '' ⋃ s, range (Q 0 s)) :
    ⋃ i, range (t i) ⊆ L.span C x₀ (F ∪ ⋃ i, α i '' ⋃ s, range (Q 0 s)) := by
  classical
  have hF : SmallerThan κ F := .of_subset hFB
  -- the conjugates `W i`, their values `a i z₀` and their arguments
  let W (i : Fin k) : Set 𝕄 := α i '' ⋃ s, range (Q 0 s)
  let a (i : Fin k) (s : σ) : ρ → 𝕄 := α i ∘ Q 0 s
  have hWa (i : Fin k) : W i = range (a i z₀) ∪ argsOf z₀ (a i) := by
    simp only [W]
    rw [iUnion_range_eq (z₀ := z₀), image_union, image_argsOf, ← range_comp]
  have hY (i : Fin k) : L.ForkIndep C (argsOf z₀ (a i)) B := by
    have := (hargs.image ((hα i).mono hCB)).forkIndep_iUnion
    rwa [(hα i).image_eq, ← argsOf_eq_iUnion fun s => α i ∘ Q 0 s] at this
  -- each conjugate is independent from `F` and the earlier conjugates
  have key (r : Fin k) : L.ForkIndep C (W r) (F ∪ ⋃ i ∈ Iio r, W i) := by
    have hcard : Nat.card (Iio r) < k := by
      have := ncard_lt_ncard (s := Iio r) (t := Set.univ)
        ⟨subset_univ _, fun h => lt_irrefl r (h (mem_univ r))⟩
      rwa [ncard_univ, Nat.card_fin, ← Nat.card_coe_set_eq] at this
    have hcomp (i : Fin k) : ((α r).symm.comp (α i)) '' (⋃ s, range (Q 0 s)) =
        (α r).symm '' W i := Equiv.image_comp _ _ _
    have h₁ : L.ForkIndep C (range (a r z₀)) (F ∪ (⋃ i ∈ Iio r, W i) ∪ argsOf z₀ (a r)) := by
      have := forkIndep_value h₀ hCB hFB hQ hx hargs hfree (ι := Iio r)
        hcard (α := fun i => (α r).symm.comp (α i))
        (fun i => (hα r).symm.comp (hα i)) (by
          simp only [hcomp]
          exact (h.comp_injective Subtype.val_injective).image (hα r).symm) (by
          simp only [hcomp]
          have := (h.forkIndep (s := Iio r) (t := {r}) (by simp) Subset.rfl
            subset_union_right).image_of_fixes forkSmall_isInvariant (hα r).symm
          rwa [biUnion_singleton, Equiv.symm_image_image, biUnion_eq_iUnion, image_iUnion] at this)
      have := this.image_of_fixes forkSmall_isInvariant ((hα r).mono hCB)
      simp only [hcomp] at this
      rwa [← range_comp, image_union, image_union, ((hα r).mono hFB).image_eq, image_iUnion,
        image_argsOf, iUnion_congr fun i : Iio r => Equiv.image_symm_image (α r) (W i),
        ← biUnion_eq_iUnion (s := Iio r) (t := fun i _ => W i)] at this
    have h₂ : L.ForkIndep B (W r) (⋃ i ∈ Iio r, W i) :=
      h.forkIndep (s := {r}) (t := Iio r) (by simp) (by simp [W]) subset_union_right
    have h₃ := hY r
    rw [hWa r] at h₂ ⊢
    indep only [h₁, h₂, h₃, hCB, hFB]
  have hW : L.IndepFam C W ∧ L.ForkIndep C (⋃ i, W i) F :=
    IndepFam.descend (.of_forall_lt fun r => by have := key r; indep only [this])
      fun r => by have := key r; indep only [this]
  -- so the points of the conjugates are free over `F`
  have haW (i : Fin k) (s : σ) : range (a i s) ⊆ W i := by
    rw [range_comp]
    exact image_mono (subset_iUnion (fun s => range (Q 0 s)) s)
  have ha : L.IsFree C F fun p : Fin k × σ => a p.1 p.2 := by
    refine IndepFam.isFree ?_ (hW.2.mono_left (iUnion_subset fun p =>
      (haW p.1 p.2).trans (subset_iUnion W p.1)))
    refine (hW.1.sigma (J := fun _ => σ) (x := fun i s => range (a i s)) (fun i => ?_)
      haW).comp_injective (f := fun p : Fin k × σ => ⟨p.1, p.2⟩) ?_
    · have := hq.image ((hα i).mono hCB)
      simpa only [← range_comp] using this
    · rintro ⟨i, s⟩ ⟨j, s'⟩ h
      cases h
      rfl
  have hZ : L.IsFree C (F ∪ ⋃ i, argsOf z₀ (a i)) fun i => a i z₀ := by
    refine ha.regroup (f := fun i : Fin k => (i, z₀)) (fun i j h => congrArg Prod.fst h)
      (union_subset_union_right _ (iUnion_subset fun i => iUnion₂_subset fun s hs => ?_))
    exact subset_biUnion_of_mem (u := fun p : Fin k × σ => range (a p.1 p.2)) (x := (i, s))
      (by rintro ⟨j, hj⟩; exact hs (congrArg Prod.snd hj).symm)
  -- the values of the conjugates lie in the span of the arguments, `F` and the points `tᵢ`
  have hxa (i : Fin k) : L.ConjOver C x₀ (a i z₀) := (hx z₀).trans ⟨α i, (hα i).mono hCB, rfl⟩
  have hsub (i : Fin k) : range (a i z₀) ⊆
      L.span C x₀ (F ∪ (⋃ i, argsOf z₀ (a i)) ∪ ⋃ j, range (t j)) := by
    have := image_mono (f := α i) hval
    rw [← range_comp, image_span ((hα i).mono hCB), image_union, (hα i).image_eq,
      image_argsOf] at this
    refine this.trans (h₀.span_subset_span (union_subset ?_ ?_))
    · exact hB.trans (span_mono (union_subset_union_left _ subset_union_left))
    · exact ((subset_iUnion (fun i => argsOf z₀ (a i)) i).trans subset_union_right).trans
        (subset_union_left.trans subset_span)
  refine iUnion_subset fun j => (hZ.subset_span_of_card_le h₀ hxa ht hsub le_rfl j).trans
    (span_mono (union_subset (union_subset subset_union_left ?_) ?_))
  · refine (iUnion_mono fun i => ?_).trans subset_union_right
    exact subset_union_right.trans (hWa i).ge
  · refine (iUnion_mono fun i => ?_).trans subset_union_right
    exact subset_union_left.trans (hWa i).ge

/-- Let `c` be an indiscernible sequence over `C` of tuples of points, such that the coordinates of
each term are independent over `C`. Suppose that the arguments form a Morley sequence over `C`, and
the values, too, if there are arguments. If the first `k` terms are independent over `C`, but not
the first `k + 1`, then the terms are generic points of the graph of a function in a family with `k`
degrees of freedom. -/
theorem exists_graphData (h₀ : L.IsRegularSet κ C (range x₀)) {c : ℕ → σ × ρ → 𝕄}
    (hc : L.IsIndiscernibleSeq C c) (hx : ∀ s, L.ConjOver C x₀ fun r => c 0 (s, r))
    (hfree : L.IndepFam C fun s => range fun r => c 0 (s, r))
    (hk : ∀ i < k, L.ForkIndep C (range (c i)) (entries c (Iio i)))
    (hk' : ¬ L.ForkIndep C (range (c k)) (entries c (Iio k)))
    (hy : L.IsMorleySequenceOver C fun i (p : {s // s ≠ z₀} × ρ) => c i (p.1, p.2))
    (hz : (∃ s, s ≠ z₀) → L.IsMorleySequenceOver C fun i r => c i (z₀, r)) :
    ∃ G : L.GraphData κ C x₀ z₀ k, L.ConjOver C (c 0) fun p => G.q p.1 p.2 := by
  classical
  obtain ⟨e, he, hec⟩ := hc.exists_continuation
  obtain rfl : (fun i => e (Sum.inlₗ i)) = c := funext hec
  -- the points of the long sequence
  have hconj (j : ℕ ⊕ₗ ℕ) : L.ConjOver C (e (Sum.inlₗ 0)) (e j) := he.conjOver _ j
  let P (j : ℕ ⊕ₗ ℕ) (s : σ) : ρ → 𝕄 := fun r => e j (s, r)
  have hPx (j : ℕ ⊕ₗ ℕ) (s : σ) : L.ConjOver C x₀ (P j s) :=
    (hx s).trans ((hconj j).comp fun r => (s, r))
  have hPfree (j : ℕ ⊕ₗ ℕ) : L.IndepFam C fun s => range (P j s) := by
    obtain ⟨ν, hν, hνe⟩ := hconj j
    have := hfree.image hν
    simp only [← range_comp] at this
    convert this using 3 with s
    exact funext fun r => (congr_fun hνe (s, r)).symm
  have hrange (j : ℕ ⊕ₗ ℕ) : range (e j) = range (P j z₀) ∪ argsOf z₀ (P j) := by
    rw [← iUnion_range_eq]
    ext x
    simp [P]
  have hPe (j : ℕ ⊕ₗ ℕ) (s : σ) : range (P j s) ⊆ range (e j) := by
    rintro _ ⟨r, rfl⟩
    exact ⟨(s, r), rfl⟩
  -- the parameters, the fixed arguments and the first `k` terms
  set B : Set 𝕄 := firstHalf C e with hB
  let F : Set 𝕄 := ⋃ i : ℕ, argsOf z₀ (P (Sum.inlₗ i))
  let E : Set 𝕄 := entries (fun i => e (Sum.inlₗ i)) (Iio k)
  have hCB : C ⊆ B := subset_union_left
  have hPB (i : ℕ) : range (e (Sum.inlₗ i)) ⊆ B := by
    rintro _ ⟨p, rfl⟩
    exact .inr ⟨i, mem_univ i, p, rfl⟩
  have hFB : F ⊆ B := iUnion_subset fun i => iUnion₂_subset fun s _ => (hPe _ s).trans (hPB i)
  have hEB : E ⊆ B := (entries_mono (subset_univ _)).trans subset_union_right
  -- all later terms depend on the first `k` terms
  have hdep (j : ℕ ⊕ₗ ℕ) (hj : Sum.inlₗ k ≤ j) : ¬ L.ForkIndep C (range (e j)) E := by
    obtain ⟨ν, hν, hνe⟩ := he.exists_fixes (J := Option (Fin k))
      (e := fun o => o.elim (Sum.inlₗ k) fun i => Sum.inlₗ i)
      (e' := fun o => o.elim j fun i => Sum.inlₗ i) (by
        have hlt (i : Fin k) : Sum.inlₗ (i : ℕ) < (Sum.inlₗ k : ℕ ⊕ₗ ℕ) := strictMono_inlₗ i.2
        rintro (_ | i) (_ | i')
        · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
        · exact iff_of_false (hlt i').not_gt ((hlt i').trans_le hj).not_gt
        · exact iff_of_true (hlt i) ((hlt i).trans_le hj)
        · exact Iff.rfl)
    have hE : ν '' E = E := by
      refine Equiv.Fixes.image_eq ?_
      rintro _ ⟨i, hi, p, rfl⟩
      exact congr_fun (hνe (some ⟨i, hi⟩)) p
    have := (IndepOf.image_iff forkSmall_isInvariant ν).not.2 hk'
    rwa [hν.image_eq, ← range_comp, show ν ∘ e (Sum.inlₗ k) = e j from hνe none, hE] at this
  -- the arguments of the later terms are independent from the first `k` terms
  have hT : L.ForkIndep C E
      (entries (fun i (p : {s // s ≠ z₀} × ρ) => e (Sum.inlₗ (k + i)) (p.1, p.2)) univ) :=
    (hy.comp_strictMono (g := (k + ·)) fun _ _ h => Nat.add_lt_add_left h k)
      |>.forkIndep_of_isIndiscernibleSeq
        ((hc.tail k).comp_right fun p : {s // s ≠ z₀} × ρ => ((p.1 : σ), p.2))
  have hYE (i : ℕ) (hi : k ≤ i) : L.ForkIndep C (argsOf z₀ (P (Sum.inlₗ i))) E := by
    refine ForkIndep.symm (hT.mono_right (iUnion₂_subset fun s hs => ?_))
    rintro _ ⟨r, rfl⟩
    refine ⟨i - k, mem_univ _, (⟨s, hs⟩, r), ?_⟩
    simp only [P, Nat.add_sub_cancel' hi]
  -- an automorphism that maps the first half to the second half
  obtain ⟨ν, hν, hνe⟩ := he.exists_fixes (J := ℕ) (e := Sum.inlₗ) (e' := Sum.inrₗ) fun i i' =>
    strictMono_inlₗ.lt_iff_lt.trans strictMono_inrₗ.lt_iff_lt.symm
  have hνP (i : ℕ) (s : σ) : ν ∘ P (Sum.inlₗ i) s = P (Sum.inrₗ i) s :=
    funext fun r => congr_fun (hνe i) (s, r)
  -- the arguments of the second half are independent from the parameters
  have hYB : L.ForkIndep C B
      (entries (fun i (p : {s // s ≠ z₀} × ρ) => e (Sum.inrₗ i) (p.1, p.2)) univ) := by
    have h₁ := hy.image_of_fixes hν
    have h₂ : (fun i : ℕ => ν ∘ fun p : {s // s ≠ z₀} × ρ => e (Sum.inlₗ i) (p.1, p.2)) =
        fun i p => e (Sum.inrₗ i) (p.1, p.2) :=
      funext fun i => funext fun p => congr_fun (hνe i) (p.1, p.2)
    rw [h₂] at h₁
    refine h₁.forkIndep_of_isIndiscernibleSeq ?_
    rw [union_eq_right.2 hCB]
    exact he.inr_firstHalf.comp_right fun p : {s // s ≠ z₀} × ρ => ((p.1 : σ), p.2)
  have hqB : L.ForkIndep C (argsOf z₀ (P (Sum.inrₗ 0))) B := by
    refine ForkIndep.symm (hYB.mono_right (iUnion₂_subset fun s hs => ?_))
    rintro _ ⟨r, rfl⟩
    exact ⟨0, mem_univ _, (⟨s, hs⟩, r), rfl⟩
  -- the first `k` terms and the arguments of the first half
  let t (i : Fin k) : ρ → 𝕄 := P (Sum.inlₗ i) z₀
  have hEspan : E ⊆ F ∪ ⋃ i, range (t i) := by
    rintro _ ⟨i, hi, ⟨s, r⟩, rfl⟩
    by_cases hs : s = z₀
    · subst hs
      exact .inr (mem_iUnion.2 ⟨⟨i, hi⟩, r, rfl⟩)
    · exact .inl (mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨s, hs, r, rfl⟩⟩)
  have hfam : L.IndepFam C fun i : Fin k => range (e (Sum.inlₗ i)) := .of_forall_lt fun i => by
    refine (hk i i.2).mono_right (iUnion₂_subset fun j hj => ?_)
    rintro _ ⟨p, rfl⟩
    exact ⟨j, hj, p, rfl⟩
  have hfam' : L.IndepFam C fun p : Fin k × σ => range (P (Sum.inlₗ p.1) p.2) :=
    (hfam.sigma (J := fun _ => σ) (x := fun i s => range (P (Sum.inlₗ i) s))
      (fun i => hPfree _) fun i s => hPe _ s).comp_injective
        (f := fun p : Fin k × σ => ⟨p.1, p.2⟩) (by rintro ⟨i, s⟩ ⟨j, s'⟩ h; cases h; rfl)
  -- the values are free over the arguments
  have ht : L.IsFree C F t := by
    have h₁ : L.ForkIndep C (⋃ p : Fin k × σ, range (P (Sum.inlₗ p.1) p.2))
        (entries (fun i (p : {s // s ≠ z₀} × ρ) => e (Sum.inlₗ (k + i)) (p.1, p.2)) univ) := by
      refine hT.mono_left (iUnion_subset ?_)
      rintro ⟨i, s⟩ _ ⟨r, rfl⟩
      exact ⟨i, i.2, (s, r), rfl⟩
    refine (hfam'.isFree h₁).regroup (f := fun i : Fin k => (i, z₀))
      (fun i j h => congrArg Prod.fst h) (iUnion_subset fun i => iUnion₂_subset fun s hs => ?_)
    rintro _ ⟨r, rfl⟩
    by_cases hi : i < k
    · refine .inr (mem_iUnion₂.2 ⟨(⟨i, hi⟩, s), ?_, r, rfl⟩)
      rintro ⟨j, hj⟩
      exact hs (congrArg Prod.snd hj).symm
    · refine .inl ⟨i - k, mem_univ _, (⟨s, hs⟩, r), ?_⟩
      simp only [P, Nat.add_sub_cancel' (not_lt.1 hi)]
  -- the values determine all parameters
  have hB_span : B ⊆ L.span C x₀ (F ∪ ⋃ i, range (t i)) := by
    refine union_subset base_subset_span ?_
    rintro _ ⟨i, -, ⟨s, r⟩, rfl⟩
    by_cases hs : s = z₀
    · subst hs
      by_cases hi : i < k
      · exact subset_span (.inr (mem_iUnion.2 ⟨⟨i, hi⟩, r, rfl⟩))
      · refine range_subset_span_of_not_forkIndep (hPx (Sum.inlₗ i) s) (fun h => ?_) ⟨r, rfl⟩
        have h₁ := hYE i (not_lt.1 hi)
        have h₂ : L.ForkIndep C (range (P (Sum.inlₗ i) s)) (E ∪ argsOf s (P (Sum.inlₗ i))) :=
          h.mono_right (union_subset hEspan ((subset_iUnion
            (fun i : ℕ => argsOf s (P (Sum.inlₗ i))) i).trans subset_union_left))
        refine hdep (Sum.inlₗ i) (strictMono_inlₗ.monotone (not_lt.1 hi)) ?_
        rw [hrange]
        indep only [h₁, h₂]
    · exact subset_span (.inl (mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨s, hs, r, rfl⟩⟩))
  have hargs : L.IsFree C B fun s : {s // s ≠ z₀} => P (Sum.inrₗ 0) s := by
    refine ((hPfree (Sum.inrₗ 0)).comp_injective Subtype.val_injective).isFree ?_
    rwa [← argsOf_eq_iUnion (P (Sum.inrₗ 0))]
  have hval : range (P (Sum.inrₗ 0) z₀) ⊆ L.span C x₀ (B ∪ argsOf z₀ (P (Sum.inrₗ 0))) := by
    refine range_subset_span_of_not_forkIndep (hPx _ _) fun h => ?_
    refine hdep (Sum.inrₗ 0) (Sum.Lex.inl_lt_inr _ _).le ?_
    rw [hrange]
    indep only [h, hqB, hEB]
  -- the first `k` terms of the second half are free over the fixed arguments
  have hQ : L.IsFree C F fun p : Fin k × σ => P (Sum.inrₗ p.1) p.2 := by
    have h₁ := hfam'.image hν
    simp only [← range_comp, hνP] at h₁
    refine h₁.isFree ?_
    have h₂ := hy.forkIndep_of_isIndiscernibleSeq
      (he.inl_union_entries.comp_right fun p : {s // s ≠ z₀} × ρ => ((p.1 : σ), p.2))
    refine h₂.mono (iUnion_subset ?_) (Subset.trans (iUnion_subset fun i =>
      iUnion₂_subset fun s hs => ?_) subset_union_right)
    · rintro ⟨i, s⟩ _ ⟨r, rfl⟩
      exact ⟨i, mem_univ _, (s, r), rfl⟩
    · rintro _ ⟨r, rfl⟩
      exact ⟨i, mem_univ _, (⟨s, hs⟩, r), rfl⟩
  -- if there are arguments, then the values are independent
  have hsum (h : ∃ s, s ≠ z₀) : L.IsFree C ∅ (Sum.elim t (P (Sum.inrₗ 0))) := by
    have h₁ : L.ForkIndep C (range (e (Sum.inrₗ 0)))
        (entries (fun i r => e (Sum.inlₗ i) (z₀, r)) univ) := by
      refine (hz h).forkIndep_of_isIndiscernibleSeq
        ((he.inl_union_entries.comp_right fun r => (z₀, r)).mono (union_subset_union_right C ?_))
      exact range_subset_entries (a := fun i : ℕ => e (Sum.inrₗ i)) (mem_univ 0)
    have h₂ : L.IndepFam C fun i => range (t i) :=
      (hz h).indepFam.comp_injective (f := fun i : Fin k => (i : ℕ)) Fin.val_injective
    have h₃ : L.ForkIndep C (⋃ i, range (t i)) (⋃ s, range (P (Sum.inrₗ 0) s)) := by
      refine ForkIndep.symm (h₁.mono (iUnion_subset fun s => hPe _ s) ?_)
      refine Subset.trans (iUnion_subset fun i => ?_) subset_union_right
      rintro _ ⟨r, rfl⟩
      exact ⟨i, mem_univ _, r, rfl⟩
    have h₄ : L.IndepFam C fun i => range (Sum.elim t (P (Sum.inrₗ 0)) i) := by
      convert h₂.sum (hPfree (Sum.inrₗ 0)) h₃ with i
      cases i <;> rfl
    have h₀ : HasExistenceIn L 𝕄 := inferInstance
    exact h₄.isFree (h₀.forkIndep_empty _ _)
  have hrec := iUnion_range_subset_span (t := t) (Q := fun i => P (Sum.inrₗ i)) h₀ hCB hFB
    he.isMorleySequenceOver_inr (hPx _) (fun i => hPx _ _) hB_span (hPfree _) hargs hval hQ
  exact ⟨{
    B := B
    F := F
    t := t
    q := P (Sum.inrₗ 0)
    smallerThan_B := inferInstance
    base_subset := hCB
    F_subset := hFB
    t_subset := fun i => (hPe _ _).trans (hPB i)
    conjOver_t := fun i => hPx _ _
    conjOver_q := hPx _
    isFree_t := ht
    B_subset := hB_span
    isFree_args := hargs
    value_subset := hval
    isFree_sum := hsum
    subset_span := hrec }, hconj (Sum.inrₗ 0)⟩

end FirstOrder.Language
