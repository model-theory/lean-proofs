module

public import Formalized.P0107.Flip
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.LocallyCompactRegular

/-! Continuous reduction of eventual equality into an arbitrary residual set. -/

@[expose] public section

set_option maxHeartbeats 2000000

namespace P0107
open Filter Topology

/-- Some whole orbit lies in every given residual set. -/
private theorem residual_orbit {R : Set Bits} (hR : R ∈ residual Bits) :
    ∃ z : Bits, ∀ y : Bits, Agree z y → y ∈ R := by
  have hg : ∀ᶠ z in residual Bits, ∀ a : Flip, toggle a z ∈ R := by
    apply eventually_countable_forall.mpr
    intro a
    have hc : Continuous (toggle a) := by
      refine continuous_pi fun i => ?_
      exact (continuous_of_discreteTopology (f := fun b : Bool => if i ∈ a then !b else b)).comp
        (continuous_apply i)
    have hi : Function.Involutive (toggle a) := by
      intro x
      rw [← toggle_add]
      simp [toggle_empty]
    let e : Bits ≃ₜ Bits := ⟨⟨toggle a, toggle a, hi, hi⟩, hc, hc⟩
    exact tendsto_residual_of_isOpenMap e.continuous e.isOpenMap hR
  obtain ⟨z, hz⟩ := (dense_of_mem_residual hg).nonempty
  use z
  intro y hy
  obtain ⟨a, rfl⟩ := (agree_iff_toggle z y).mp hy
  exact hz a

/-- One finite block of `z`, starting just after any prescribed position, forces
membership in an open set containing the entire orbit of `z`. -/
private theorem forcing_block {U : Set Bits} (ho : IsOpen U) {z : Bits}
    (hz : ∀ y, Agree z y → y ∈ U) (k : ℕ) :
    ∃ m, k < m ∧ ∀ y : Bits, (∀ i, k < i → i < m → z i = y i) → y ∈ U := by
  let V (m : ℕ) : Set Bits := {y | ∃ i, k < i ∧ i < m ∧ z i ≠ y i}
  have hV : ∀ m, IsOpen (V m) := by
    intro m
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro y ⟨i, hi, hj, hy⟩
    have h : IsOpen {x : Bits | z i ≠ x i} := isOpen_ne_fun continuous_const (continuous_apply i)
    filter_upwards [h.mem_nhds hy] with x hx
    exact ⟨i, hi, hj, hx⟩
  have hmono : Monotone V := by
    rintro m n h y ⟨i, hi, hj, hy⟩
    exact ⟨i, hi, hj.trans_le h, hy⟩
  have hcov : Uᶜ ⊆ ⋃ m, V m := by
    intro y hy
    by_contra h
    refine hy (hz y ?_)
    filter_upwards [eventually_gt_atTop k] with i hi
    by_contra hne
    exact h (Set.mem_iUnion.mpr ⟨i+1, i, hi, Nat.lt_succ_self _, hne⟩)
  obtain ⟨m, hm⟩ := ho.isClosed_compl.isCompact.elim_directed_cover V hV hcov hmono.directed_le
  refine ⟨max m (k+1), (Nat.lt_succ_self _).trans_le (le_max_right _ _), ?_⟩
  intro y hy
  by_contra h
  obtain ⟨i, hi, hj, hne⟩ := hm h
  exact hne (hy i hi (hj.trans_le (le_max_left _ _)))

/-- Put each input bit at a fixed marker and copy a common template at all
other positions. The blocks between consecutive markers force the successive
open requirements, irrespective of any previous choices of input bits. -/
theorem continuous_into_residual {R : Set Bits} (hR : R ∈ residual Bits) :
    ∃ f : Bits → Bits, Continuous f ∧ Function.Injective f ∧
      (∀ x, f x ∈ R) ∧ (∀ x y, Agree (f x) (f y) ↔ Agree x y) := by
  classical
  obtain ⟨G, hGR, hG, hd⟩ := mem_residual.mp hR
  obtain ⟨z, hz⟩ := residual_orbit (residual_of_dense_Gδ hG hd)
  obtain ⟨U, hU, eq⟩ := hG.eq_iInter_nat
  rw [eq] at hz hGR
  choose bound hbound hforce using
    fun n => forcing_block (hU n) (z := z) (fun y h => Set.mem_iInter.mp (hz y h) n)
  let k : ℕ → ℕ := Nat.rec 0 bound
  have hk : StrictMono k := strictMono_nat_of_lt_succ fun n => hbound n (k n)
  let f := fun x : Bits => Function.extend k x z
  have hf (x : Bits) (n : ℕ) : f x (k n) = x n := hk.injective.extend_apply x z n
  have hout (x : Bits) (i : ℕ) (hi : ¬ ∃ n, k n = i) : f x i = z i :=
    Function.extend_apply' x z i hi
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · refine continuous_pi fun i => ?_
    rcases Classical.em (∃ n, k n = i) with ⟨n, rfl⟩ | hi
    · simp only [hf]
      exact continuous_apply n
    · simp only [hout _ i hi]
      exact continuous_const
  · intro x y h
    funext n
    rw [← hf x n, h, hf]
  · intro x
    refine hGR <| Set.mem_iInter.mpr fun n => hforce n (k n) (f x) ?_
    intro i hi hj
    change i < k (n+1) at hj
    refine (hout x i ?_).symm
    rintro ⟨j, rfl⟩
    exact (Nat.not_lt_of_ge (hk.lt_iff_lt.mp hi)) (hk.lt_iff_lt.mp hj)
  · intro x y
    constructor
    · intro h
      have h' := hk.tendsto_atTop.eventually h
      simpa only [hf, Agree] using h'
    · intro h
      obtain ⟨m, hm⟩ := eventually_atTop.mp h
      filter_upwards [eventually_ge_atTop (k m)] with i hi
      rcases Classical.em (∃ n, k n = i) with ⟨n, rfl⟩ | hi'
      · rw [hf, hf, hm n (hk.le_iff_le.mp hi)]
      · rw [hout x i hi', hout y i hi']

theorem into_residual {R : Set Bits} (hR : R ∈ residual Bits) :
    ∃ f : Bits → Bits, Measurable f ∧ (∀ x, f x ∈ R) ∧
      (∀ x y, Agree (f x) (f y) ↔ Agree x y) := by
  obtain ⟨f, hf, _, hr, h⟩ := continuous_into_residual hR
  exact ⟨f, hf.measurable, hr, h⟩

end P0107
