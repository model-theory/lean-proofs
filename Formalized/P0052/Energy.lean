module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Tactic.Linarith

/-!
# P0052: the dominant value of a family of functions that almost agree

Let `f i`, for `i : ι`, be functions on a set `Λ` such that any two of them differ at no more than
`n` points of a set `F ⊆ Λ`. We define at every point `l` of `F` at most one *dominant* value. The
definition uses nothing but the family and the set `F`, so it is invariant under all symmetries
(`P0052.dominant_image_iff`). In the paper, the centre of a bounded set in a Hilbert space plays
this role.

For a finitely supported probability measure `m` on `ι`, the *energy* is the average number of
points of `F` at which two independent random functions of the family differ. It is at most `n`. Let
`E` be the supremum of all energies. If the energies of `m` and `m'` are at least `E - ε`, then for
every `l ∈ F` and every value `o` the probabilities of `f i l = o` with respect to `m` and to `m'`
differ by at most `2 * √ε` (`P0052.NearMax.sq_sub_le`). The value `o` is dominant at `l` if these
probabilities are greater than `1 / 2` for all measures whose energy is close enough to `E`.

Now let a chain of such sets `F` be given, and let `r` be a function that differs from every `f i`
at no more than `n₁` points of a set `U` that is contained in all sets of the chain. Then `r l` is
the dominant value at `l`, with respect to all sets of the chain, for all points `l` of `U` with at
most `(64 * n + 1) * (8 * n₁)` exceptions (`P0052.encard_not_dominant_le`).
-/

@[expose] public section

namespace P0052

variable {ι Λ O : Type*}

/-! ### Definitions -/

/-- Any two functions of the family `f` differ at no more than `n` points of `F`. -/
def DifferLE (f : ι → Λ → O) (F : Set Λ) (n : ℕ) : Prop :=
  ∀ i j, {l ∈ F | f i l ≠ f j l}.encard ≤ n

/-- Finitely supported weights with sum one. -/
def IsWeight (m : ι →₀ ℝ) : Prop :=
  (∀ i, 0 ≤ m i) ∧ Finsupp.linearCombination ℝ (fun _ => (1 : ℝ)) m = 1

/-- The bilinear form with the kernel "number of points of `F` at which `f i` and `f j` differ". For
weights `m`, the number `energy f F m m` is the average number of these points. -/
noncomputable def energy (f : ι → Λ → O) (F : Set Λ) : (ι →₀ ℝ) →ₗ[ℝ] (ι →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun i => Finsupp.linearCombination ℝ fun j =>
    (({l ∈ F | f i l ≠ f j l}.ncard : ℕ) : ℝ)

/-- The weights `m` have the largest possible energy up to `ε`. -/
def NearMax (f : ι → Λ → O) (F : Set Λ) (ε : ℝ) (m : ι →₀ ℝ) : Prop :=
  IsWeight m ∧ ∀ m', IsWeight m' → energy f F m' m' ≤ energy f F m m + ε

open scoped Classical in
/-- The total weight of the functions that have the value `o` at `l`. -/
noncomputable def massAt (f : ι → Λ → O) (l : Λ) (o : O) : (ι →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun i => if f i l = o then 1 else 0

/-- The value `o` is *dominant* at `l` with respect to `F`: for all weights whose energy is close
enough to the supremum, more than half of the functions have the value `o` at `l`. -/
def Dominant (f : ι → Λ → O) (F : Set Λ) (l : Λ) (o : O) : Prop :=
  ∃ ε > 0, ∀ m, NearMax f F ε m → 1 / 2 < massAt f l o m

variable {f : ι → Λ → O} {F F' : Set Λ} {n : ℕ} {m m' : ι →₀ ℝ} {ε ε' : ℝ} {l : Λ} {o o' : O}

/-! ### Weights and energies -/

theorem DifferLE.finite (hF : DifferLE f F n) (i j : ι) : {l ∈ F | f i l ≠ f j l}.Finite :=
  Set.finite_of_encard_le_coe (hF i j)

theorem DifferLE.ncard_le (hF : DifferLE f F n) (i j : ι) : {l ∈ F | f i l ≠ f j l}.ncard ≤ n :=
  (Set.encard_le_coe_iff_finite_ncard_le.1 (hF i j)).2

theorem IsWeight.sum_eq (hm : IsWeight m) : ∑ i ∈ m.support, m i = 1 := by
  simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hm.2

theorem IsWeight.single (i : ι) : IsWeight (Finsupp.single i (1 : ℝ)) :=
  ⟨fun j => Finsupp.single_nonneg.2 zero_le_one j, by simp⟩

/-- The midpoint of two weights is a weight. -/
theorem IsWeight.midpoint (hm : IsWeight m) (hm' : IsWeight m') :
    IsWeight ((1 / 2 : ℝ) • (m + m')) := by
  refine ⟨fun i => ?_, ?_⟩
  · have := hm.1 i
    have := hm'.1 i
    simp only [smul_apply, add_apply, smul_eq_mul]
    positivity
  · rw [map_smul, map_add, hm.2, hm'.2]
    norm_num

theorem energy_apply (m m' : ι →₀ ℝ) : energy f F m m' =
    ∑ i ∈ m.support, ∑ j ∈ m'.support, m i * m' j * ({l ∈ F | f i l ≠ f j l}.ncard : ℝ) := by
  simp [energy, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply, Finset.mul_sum,
    mul_assoc]

open scoped Classical in
theorem massAt_apply (m : ι →₀ ℝ) :
    massAt f l o m = ∑ i ∈ m.support, if f i l = o then m i else 0 := by
  simp only [massAt, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, mul_ite, mul_one,
    mul_zero]

theorem energy_comm (m m' : ι →₀ ℝ) : energy f F m m' = energy f F m' m := by
  rw [energy_apply, energy_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (m j)]
  simp only [ne_comm]

theorem energy_nonneg (hm : ∀ i, 0 ≤ m i) : 0 ≤ energy f F m m := by
  rw [energy_apply]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hm i) (hm j)) (Nat.cast_nonneg _)

theorem energy_le (hF : DifferLE f F n) (hm : IsWeight m) : energy f F m m ≤ n := by
  rw [energy_apply]
  calc
    _ ≤ ∑ i ∈ m.support, ∑ j ∈ m.support, m i * m j * (n : ℝ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hF.ncard_le i j)) (mul_nonneg (hm.1 i) (hm.1 j))
    _ = n := by simp only [← Finset.sum_mul, ← Finset.mul_sum, hm.sum_eq, one_mul]

/-- The energy increases with the set `F`. -/
theorem energy_mono (h : F ⊆ F') (hF' : DifferLE f F' n) (hm : ∀ i, 0 ≤ m i) :
    energy f F m m ≤ energy f F' m m := by
  rw [energy_apply, energy_apply]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (Nat.cast_le.2 (Set.ncard_le_ncard (fun l hl => ⟨h hl.1, hl.2⟩) (hF'.finite i j)))
    (mul_nonneg (hm i) (hm j))

/-! ### Symmetries -/

/-- Dominant values are preserved by all symmetries. -/
theorem dominant_image_iff (e : ι ≃ ι) (eΛ : Λ ≃ Λ) (eO : O ≃ O)
    (h : ∀ i l, f (e i) (eΛ l) = eO (f i l)) (F : Set Λ) (l : Λ) (o : O) :
    Dominant f (eΛ '' F) (eΛ l) (eO o) ↔ Dominant f F l o := by
  classical
  have hd (i j : ι) : {l ∈ eΛ '' F | f (e i) l ≠ f (e j) l}.ncard =
      {l ∈ F | f i l ≠ f j l}.ncard := by
    rw [← Set.ncard_image_of_injective {l ∈ F | f i l ≠ f j l} eΛ.injective]
    congr 1
    ext l
    obtain ⟨l, rfl⟩ := eΛ.surjective l
    simp [h]
  have hE (m m' : ι →₀ ℝ) :
      energy f (eΛ '' F) (m.mapDomain e) (m'.mapDomain e) = energy f F m m' := by
    have h1 (G : Set Λ) (m m' : ι →₀ ℝ) : energy f G m m' =
        Finsupp.linearCombination ℝ (fun i => Finsupp.linearCombination ℝ
          (fun j => (({l ∈ G | f i l ≠ f j l}.ncard : ℕ) : ℝ)) m') m := by
      simp [energy, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
    simp only [h1, Finsupp.linearCombination_mapDomain, Function.comp_def, hd]
  have hM (m : ι →₀ ℝ) : massAt f (eΛ l) (eO o) (m.mapDomain e) = massAt f l o m := by
    rw [massAt, massAt, Finsupp.linearCombination_mapDomain]
    congr 2
    ext i
    simp only [Function.comp_apply, h, eO.injective.eq_iff]
  have hW (m : ι →₀ ℝ) : IsWeight (m.mapDomain e) ↔ IsWeight m := by
    rw [IsWeight, IsWeight, Finsupp.linearCombination_mapDomain, e.surjective.forall]
    simp only [Finsupp.mapDomain_apply_of_injective e.injective, Function.comp_def]
  have hs := Finsupp.mapDomain_surjective (M := ℝ) e.surjective
  have hN (ε : ℝ) (m : ι →₀ ℝ) : NearMax f (eΛ '' F) ε (m.mapDomain e) ↔ NearMax f F ε m :=
    and_congr (hW m) (hs.forall.trans (forall_congr' fun m' => by rw [hW, hE, hE]))
  exact exists_congr fun ε => and_congr_right fun _ =>
    hs.forall.trans (forall_congr' fun m => by rw [hN, hM])

/-! ### The energy of a difference of two weights -/

/-- If the total weight of `δ` is zero, then the energy of `δ` is at most `0`, and it bounds the
total weight of the functions with a given value at a given point. -/
theorem sq_massAt_le (hF : DifferLE f F n) {δ : ι →₀ ℝ}
    (hδ : Finsupp.linearCombination ℝ (fun _ => (1 : ℝ)) δ = 0) (hl : l ∈ F) (o : O) :
    massAt f l o δ ^ 2 ≤ -energy f F δ δ := by
  classical
  obtain ⟨t, ht⟩ : ∃ t, t = δ.support := ⟨_, rfl⟩
  have hδ : ∑ i ∈ t, δ i = 0 := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, ht] using hδ
  -- `Q` contains `l` and all points of `F` at which two of the functions in question differ
  let Q : Finset Λ := insert l (t.biUnion fun i => t.biUnion fun j => (hF.finite i j).toFinset)
  -- the weight of the pairs of functions that agree at a given point
  let c (l' : Λ) : ℝ := ∑ i ∈ t, ∑ j ∈ t, if f i l' = f j l' then δ i * δ j else 0
  have hc (l' : Λ) : massAt f l' o δ ^ 2 ≤ c l' := by
    have h1 : c l' = ∑ o' ∈ insert o (t.image (f · l')), massAt f l' o' δ ^ 2 := by
      have h2 := Finset.sum_fiberwise_of_maps_to (g := (f · l')) (s := t)
        (t := insert o (t.image (f · l')))
        (fun i hi => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
        fun i => ∑ j ∈ t, if f i l' = f j l' then δ i * δ j else 0
      refine h2.symm.trans (Finset.sum_congr rfl fun o' _ => ?_)
      rw [sq, massAt_apply, ← ht, ← Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.1 hi).2, ← Finset.sum_filter, Finset.mul_sum]
      simp only [eq_comm]
    rw [h1]
    exact Finset.single_le_sum (f := fun o' => massAt f l' o' δ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_insert_self _ _)
  have hE : energy f F δ δ + ∑ l' ∈ Q, c l' = 0 := by
    have h1 : ∑ l' ∈ Q, c l' =
        ∑ i ∈ t, ∑ j ∈ t, ∑ l' ∈ Q, if f i l' = f j l' then δ i * δ j else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    have h2 : ∀ i ∈ t, ∀ j ∈ t, δ i * δ j * ({l ∈ F | f i l ≠ f j l}.ncard : ℝ) +
        ∑ l' ∈ Q, (if f i l' = f j l' then δ i * δ j else 0) = δ i * δ j * Q.card := by
      intro i hi j hj
      have h3 : {l ∈ F | f i l ≠ f j l} = ↑{l ∈ Q | ¬ f i l = f j l} := by
        ext l'
        simp only [Finset.coe_filter, Set.mem_ofPred_eq]
        refine and_congr_left fun h => ⟨fun h' => ?_, fun h' => ?_⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_biUnion.2
            ⟨j, hj, (hF.finite i j).mem_toFinset.2 ⟨h', h⟩⟩⟩)
        · rcases Finset.mem_insert.1 h' with rfl | h'
          · exact hl
          · simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset] at h'
            obtain ⟨_, _, _, _, h', _⟩ := h'
            exact h'
      rw [h3, Set.ncard_coe_finset, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        ← Finset.card_filter_add_card_filter_not (s := Q) (fun l => f i l = f j l)]
      push_cast
      ring
    calc
      _ = ∑ i ∈ t, ∑ j ∈ t, δ i * δ j * (Q.card : ℝ) := by
        rw [h1, energy_apply, ← ht, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj => h2 i hi j hj
      _ = 0 := by simp only [← Finset.sum_mul, ← Finset.mul_sum, hδ, zero_mul]
  calc
    massAt f l o δ ^ 2 ≤ c l := hc l
    _ ≤ ∑ l' ∈ Q, c l' := Finset.single_le_sum (fun l' _ => (sq_nonneg _).trans (hc l'))
      (Finset.mem_insert_self _ _)
    _ = -energy f F δ δ := by linarith

/-- If the energies of `m` and `m'` are nearly maximal, then `m` and `m'` give nearly the same
weight to the functions with a given value at a given point. -/
theorem NearMax.sq_sub_le (hF : DifferLE f F n) (hm : NearMax f F ε m) (hm' : NearMax f F ε' m')
    (hl : l ∈ F) (o : O) : (massAt f l o m - massAt f l o m') ^ 2 ≤ 2 * ε + 2 * ε' := by
  have h1 := sq_massAt_le hF (δ := m - m') (by rw [map_sub, hm.1.2, hm'.1.2, sub_self]) hl o
  have h2 := hm.2 _ (hm.1.midpoint hm'.1)
  have h3 := hm'.2 _ (hm.1.midpoint hm'.1)
  have h4 := energy_comm (f := f) (F := F) m m'
  simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.add_apply, smul_eq_mul] at h1 h2 h3
  linarith

/-! ### Functions that differ from a given function at few points -/

/-- If every function of the family differs from `r` at no more than `n₁` points of `U`, then the
weight of the functions with the value `r l` at `l` is at most `7 / 8` for no more than `8 * n₁`
points `l` of `U`. -/
theorem encard_massAt_le (hm : IsWeight m) {U : Set Λ} {r : Λ → O} {n₁ : ℕ}
    (hr : ∀ i, {l ∈ U | f i l ≠ r l}.encard ≤ n₁) :
    {l ∈ U | massAt f l (r l) m ≤ 7 / 8}.encard ≤ (8 * n₁ : ℕ) := by
  classical
  by_contra! hlt
  obtain ⟨V, hV, hcard⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  lift V to Finset Λ using
    Set.finite_of_encard_le_coe (k := 8 * n₁ + 1) (by exact_mod_cast hcard.le)
  have hcard : V.card = 8 * n₁ + 1 := by
    rw [Set.encard_coe_eq_coe_finsetCard] at hcard
    exact_mod_cast hcard
  have h1 : ∑ l ∈ V, massAt f l (r l) m ≤ V.card * (7 / 8 : ℝ) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun l hl => (hV hl).2
  have h2 (i : ι) : (V.card : ℝ) - n₁ ≤ ({l ∈ V | f i l = r l} : Finset Λ).card := by
    have h3 : ({l ∈ V | ¬ f i l = r l} : Finset Λ).card ≤ n₁ := by
      have h4 : (({l ∈ V | ¬ f i l = r l} : Finset Λ) : Set Λ) ⊆ {l ∈ U | f i l ≠ r l} := by
        intro l hl
        obtain ⟨hl, h5⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hl)
        exact ⟨(hV hl).1, h5⟩
      have h5 := (Set.encard_le_encard h4).trans (hr i)
      rw [Set.encard_coe_eq_coe_finsetCard] at h5
      exact_mod_cast h5
    have h5 := Finset.card_filter_add_card_filter_not (s := V) (fun l => f i l = r l)
    rw [← h5]
    push_cast
    have : (({l ∈ V | ¬ f i l = r l} : Finset Λ).card : ℝ) ≤ n₁ := by exact_mod_cast h3
    linarith
  have h3 : (V.card : ℝ) - n₁ ≤ ∑ l ∈ V, massAt f l (r l) m := by
    calc
      (V.card : ℝ) - n₁ = ∑ i ∈ m.support, m i * ((V.card : ℝ) - n₁) := by
        rw [← Finset.sum_mul, hm.sum_eq, one_mul]
      _ ≤ ∑ i ∈ m.support, m i * ({l ∈ V | f i l = r l} : Finset Λ).card :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h2 i) (hm.1 i)
      _ = ∑ l ∈ V, massAt f l (r l) m := by
        simp only [massAt_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hcard] at h1 h3
  push_cast at h1 h3
  linarith

/-! ### The supremum of the energies -/

/-- The supremum of the energies of all weights. -/
noncomputable def maxEnergy (f : ι → Λ → O) (F : Set Λ) : ℝ :=
  ⨆ m : {m : ι →₀ ℝ // IsWeight m}, energy f F m m

instance [Nonempty ι] : Nonempty {m : ι →₀ ℝ // IsWeight m} :=
  ⟨⟨_, .single (Classical.arbitrary ι)⟩⟩

theorem DifferLE.bddAbove (hF : DifferLE f F n) :
    BddAbove (Set.range fun m : {m : ι →₀ ℝ // IsWeight m} => energy f F m m) :=
  ⟨n, by rintro _ ⟨m, rfl⟩; exact energy_le hF m.2⟩

variable [Nonempty ι]

theorem maxEnergy_le (hF : DifferLE f F n) : maxEnergy f F ≤ n := ciSup_le fun m => energy_le hF m.2

theorem maxEnergy_nonneg (hF : DifferLE f F n) : 0 ≤ maxEnergy f F :=
  (energy_nonneg (IsWeight.single (Classical.arbitrary ι)).1).trans
    (le_ciSup hF.bddAbove ⟨_, .single _⟩)

theorem nearMax_iff (hF : DifferLE f F n) :
    NearMax f F ε m ↔ IsWeight m ∧ maxEnergy f F ≤ energy f F m m + ε :=
  and_congr_right fun _ => by rw [maxEnergy, ciSup_le_iff hF.bddAbove, Subtype.forall]

theorem exists_nearMax (hF : DifferLE f F n) (hε : 0 < ε) : ∃ m, NearMax f F ε m := by
  obtain ⟨m, hm⟩ := exists_lt_of_lt_ciSup (sub_lt_self (maxEnergy f F) hε)
  exact ⟨m, (nearMax_iff hF).2 ⟨m.2, by linarith⟩⟩

/-- If the supremum of the energies increases by at most `ε'` from `F` to a larger set `F'`, then
nearly maximal weights for `F` are nearly maximal for `F'`. -/
theorem NearMax.mono (h : F ⊆ F') (hF : DifferLE f F n) (hF' : DifferLE f F' n)
    (hm : NearMax f F ε m) (hε' : maxEnergy f F' ≤ maxEnergy f F + ε') :
    NearMax f F' (ε + ε') m := by
  have h1 := (nearMax_iff hF).1 hm
  have h2 := energy_mono h hF' h1.1.1
  exact (nearMax_iff hF').2 ⟨h1.1, by linarith⟩

/-! ### Dominant values -/

/-- There is at most one dominant value at a point. -/
theorem Dominant.unique (hF : DifferLE f F n) (h : Dominant f F l o) (h' : Dominant f F l o') :
    o = o' := by
  classical
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨ε', hε', h'⟩ := h'
  obtain ⟨m, hm⟩ := exists_nearMax hF (lt_min hε hε')
  have h1 := h m ⟨hm.1, fun m' hm' => (hm.2 m' hm').trans (by gcongr; exact min_le_left _ _)⟩
  have h2 := h' m ⟨hm.1, fun m' hm' => (hm.2 m' hm').trans (by gcongr; exact min_le_right _ _)⟩
  by_contra hne
  have h3 : massAt f l o m + massAt f l o' m ≤ 1 := by
    rw [massAt_apply, massAt_apply, ← Finset.sum_add_distrib, ← hm.1.sum_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    have := hm.1.1 i
    split_ifs with h4 h5
    · exact absurd (h4.symm.trans h5) hne
    all_goals simp [this]
  linarith

/-- Let `𝓕` be a chain of sets such that any two functions of the family differ at no more than `n`
points of every member of `𝓕`. Let `U` be a set that is contained in all members of `𝓕`, and suppose
that every function of the family differs from `r` at no more than `n₁` points of `U`. Then for all
but boundedly many points `l` of `U` the value `r l` is dominant at `l` with respect to all members
of `𝓕`. -/
theorem encard_not_dominant_le {n₁ : ℕ} {𝓕 : Set (Set Λ)}
    (hchain : IsChain (· ⊆ ·) 𝓕) (h𝓕 : ∀ F ∈ 𝓕, DifferLE f F n) {U : Set Λ}
    (hU : ∀ F ∈ 𝓕, U ⊆ F) {r : Λ → O} (hr : ∀ i, {l ∈ U | f i l ≠ r l}.encard ≤ n₁) :
    {l ∈ U | ∃ F ∈ 𝓕, ¬ Dominant f F l (r l)}.encard ≤ ((64 * n + 1) * (8 * n₁) : ℕ) := by
  -- we divide the members of `𝓕` into `64 * n + 1` classes, such that the suprema of the energies
  -- for two members of the same class differ by at most `1 / 64`
  let j (F : Set Λ) : ℕ := ⌊64 * maxEnergy f F⌋₊
  have hj {F : Set Λ} (hF : F ∈ 𝓕) : j F < 64 * n + 1 := by
    have h1 := maxEnergy_le (h𝓕 F hF)
    refine Nat.lt_succ_of_le (Nat.floor_le_of_le ?_)
    push_cast
    linarith
  have hj' {F F' : Set Λ} (hF : F ∈ 𝓕) (hF' : F' ∈ 𝓕) (h : j F = j F') :
      maxEnergy f F' ≤ maxEnergy f F + 1 / 64 := by
    have h1 := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) (maxEnergy_nonneg (h𝓕 F hF)))
    have h2 := Nat.lt_floor_add_one (64 * maxEnergy f F')
    change (j F : ℝ) ≤ _ at h1
    change _ < (j F' : ℝ) + 1 at h2
    rw [h] at h1
    linarith
  let B (k : ℕ) : Set Λ := {l ∈ U | ∃ F ∈ 𝓕, j F = k ∧ ¬ Dominant f F l (r l)}
  have hB (k : ℕ) : (B k).encard ≤ (8 * n₁ : ℕ) := by
    by_cases hk : ∃ F₀ ∈ 𝓕, j F₀ = k
    · obtain ⟨F₀, hF₀, rfl⟩ := hk
      obtain ⟨m₀, hm₀⟩ := exists_nearMax (h𝓕 F₀ hF₀) (ε := 1 / 64) (by norm_num)
      refine (Set.encard_le_encard ?_).trans (encard_massAt_le hm₀.1 hr)
      rintro l ⟨hl, F, hF, hjF, hd⟩
      refine ⟨hl, ?_⟩
      simp only [Dominant, not_exists, not_and, not_forall, not_lt] at hd
      obtain ⟨m, hm, hm1⟩ := hd (1 / 64) (by norm_num)
      have h1 : (massAt f l (r l) m - massAt f l (r l) m₀) ^ 2 ≤ 6 / 64 := by
        rcases hchain.total hF hF₀ with h | h
        · have := (hm.mono h (h𝓕 F hF) (h𝓕 F₀ hF₀) (hj' hF hF₀ hjF)).sq_sub_le (h𝓕 F₀ hF₀) hm₀
            (hU F₀ hF₀ hl) (r l)
          linarith
        · have := hm.sq_sub_le (h𝓕 F hF)
            (hm₀.mono h (h𝓕 F₀ hF₀) (h𝓕 F hF) (hj' hF₀ hF hjF.symm)) (hU F hF hl) (r l)
          linarith
      by_contra! h2
      nlinarith
    · have : B k = ∅ := Set.eq_empty_of_forall_notMem fun l hl => hk (by
        obtain ⟨-, F, hF, h, -⟩ := hl
        exact ⟨F, hF, h⟩)
      simp [this]
  calc
    _ ≤ (⋃ k ∈ Finset.range (64 * n + 1), B k).encard := by
      refine Set.encard_le_encard ?_
      rintro l ⟨hl, F, hF, hd⟩
      exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (hj hF))) ⟨hl, F, hF, rfl, hd⟩
    _ ≤ ∑ k ∈ Finset.range (64 * n + 1), (B k).encard := Finset.set_encard_biUnion_le _ _
    _ ≤ ∑ k ∈ Finset.range (64 * n + 1), ((8 * n₁ : ℕ) : ℕ∞) := Finset.sum_le_sum fun k _ => hB k
    _ = _ := by simp

end P0052
