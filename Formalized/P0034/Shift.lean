module

public import Formalized.Common.IteratedUltrafilter

/-!
# P0034: functions that do not change under a shift

Let `D` be an ultrafilter on a set `X`, and let `iter D ℤ` be the iterated ultrafilter on the set of
all functions `ω : ℤ → X`. We show that a function `f` of finitely many coordinates is constant
almost everywhere if `f (fun i ↦ ω (i + 1)) = f ω` holds for almost all `ω`
(`P0034.exists_eventually_eq`).

After `n` steps the value of `f` does not change either. If `n` is large, then the coordinates of
the shifted function lie above those of `f`. So for almost all values of the lower coordinates and
then for almost all values of the upper ones, the two values of `f` agree. We fix the lower
coordinates.
-/

@[expose] public section

open Filter Ultrafilter

namespace P0034

variable {X : Type} {D : Ultrafilter X}

/-- The iterated quantifiers along a list that consists of two parts. -/
theorem eventually_iterList_append {P : (ℤ → X) → Prop} {l₁ l₂ : List ℤ} {x : ℤ → X} :
    (∀ᶠ ω in (iterList D (l₁ ++ l₂) x : Filter (ℤ → X)), P ω) ↔
      ∀ᶠ ω₁ in (iterList D l₁ x : Filter (ℤ → X)),
        ∀ᶠ ω in (iterList D l₂ ω₁ : Filter (ℤ → X)), P ω := by
  induction l₁ generalizing x with
  | nil => rw [List.nil_append, eventually_iterList_nil]
  | cons i l₁ ih =>
    rw [List.cons_append, eventually_iterList_cons, eventually_iterList_cons]
    exact eventually_congr (.of_forall fun t ↦ ih)

/-- The iterated quantifiers along a list do not change the other coordinates. -/
theorem eventually_iterList_eqOn {l : List ℤ} (x : ℤ → X) :
    ∀ᶠ ω in (iterList D l x : Filter (ℤ → X)), ∀ i, i ∉ l → ω i = x i := by
  induction l generalizing x with
  | nil => exact eventually_iterList_nil.mpr fun _ _ ↦ rfl
  | cons j l ih =>
    refine eventually_iterList_cons.mpr (.of_forall fun t ↦ (ih _).mono fun ω hω i hi ↦ ?_)
    rw [List.mem_cons, not_or] at hi
    rw [hω i hi.2, Function.update_of_ne hi.1]

theorem sort_union_of_lt {F F' : Finset ℤ} (h : ∀ i ∈ F, ∀ j ∈ F', i < j) :
    (F ∪ F').sort (· ≤ ·) = F.sort (· ≤ ·) ++ F'.sort (· ≤ ·) := by
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ((F ∪ F').pairwise_sort _) ?_ ?_
  · refine List.pairwise_append.mpr ⟨F.pairwise_sort _, F'.pairwise_sort _, fun i hi j hj ↦ ?_⟩
    exact (h i (by simpa using hi) j (by simpa using hj)).le
  · refine (List.perm_ext_iff_of_nodup ((F ∪ F').sort_nodup _) (List.nodup_append.mpr
      ⟨F.sort_nodup _, F'.sort_nodup _, fun i hi j hj hij ↦ ?_⟩)).2 fun i ↦ by simp
    exact (h i (by simpa using hi) j (by simpa using hj)).ne hij

/-- The shift by `n`. -/
def shift (n : ℤ) : ℤ ↪o ℤ := (OrderIso.addRight n).toOrderEmbedding

@[simp] theorem shift_apply (n i : ℤ) : shift n i = i + n := rfl

/-- **Functions that do not change under a shift.** If a function of finitely many coordinates has
the same value at `ω` and at the shift of `ω`, for almost all `ω`, then it is constant almost
everywhere. -/
theorem exists_eventually_eq {β : Type*} {f : (ℤ → X) → β} {F : Finset ℤ} (hf : DependsOn f F)
    (h : ∀ᶠ ω in (iter D ℤ : Filter (ℤ → X)), f (ω ∘ shift 1) = f ω) :
    ∃ ω₀, ∀ᶠ ω in (iter D ℤ : Filter (ℤ → X)), f ω = f ω₀ := by
  have hdep (n : ℤ) : DependsOn (fun ω ↦ f (ω ∘ shift n) = f ω)
      (F ∪ F.map (shift n).toEmbedding : Finset ℤ) := fun ω ω' hω ↦ by
    have h₁ : f ω = f ω' := hf fun i hi ↦ hω i (by simpa using .inl hi)
    have h₂ : f (ω ∘ shift n) = f (ω' ∘ shift n) :=
      dependsOn_comp_orderEmbedding hf (shift n) fun i hi ↦ hω i (by
        rw [Finset.coe_union]
        exact .inr hi)
    simp only [h₁, h₂]
  -- the value does not change after any number of steps
  have hn (n : ℕ) : ∀ᶠ ω in (iter D ℤ : Filter (ℤ → X)), f (ω ∘ shift n) = f ω := by
    induction n with
    | zero => exact .of_forall fun ω ↦ congrArg f (funext fun i ↦ by simp)
    | succ n ih =>
      refine (((eventually_iter_comp_iff (hdep n) (shift 1)).mpr ih).and h).mono fun ω hω ↦ ?_
      refine Eq.trans (congrArg f (funext fun i ↦ ?_)) (hω.1.trans hω.2)
      simp [add_assoc]
  -- the shifted coordinates lie above the others
  obtain ⟨b, hb⟩ := F.bddBelow
  obtain ⟨b', hb'⟩ := F.bddAbove
  obtain ⟨n, hbn⟩ : ∃ n : ℕ, b' - b < n := ⟨(b' - b).toNat + 1, by omega⟩
  have hlt : ∀ i ∈ F, ∀ j ∈ F.map (shift n).toEmbedding, i < j := by
    intro i hi j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
    have h₁ := hb' hi
    have h₂ := hb hk
    change i < k + n
    omega
  have x₀ : ℤ → X := fun _ ↦ D.neBot.nonempty.some
  have h₁ := (eventually_iter_iff (hdep n) x₀).mp (hn n)
  rw [sort_union_of_lt hlt, eventually_iterList_append] at h₁
  obtain ⟨ω₀, hω₀⟩ := h₁.exists
  refine ⟨ω₀, (eventually_iter_comp_iff (P := fun ω ↦ f ω = f ω₀) (F := F) (fun ω ω' hω ↦ by
    simp only [hf hω]) (shift n)).mp ?_⟩
  refine (eventually_iter_iff (F := F.map (shift n).toEmbedding) (fun ω ω' hω ↦ ?_) ω₀).mpr ?_
  · simp only [dependsOn_comp_orderEmbedding hf (shift n) hω]
  · refine (hω₀.and (eventually_iterList_eqOn ω₀)).mono fun ω hω ↦ hω.1.trans (hf fun i hi ↦ ?_)
    exact hω.2 i fun hi' ↦ (hlt i hi i (by simpa using hi')).false

end P0034
