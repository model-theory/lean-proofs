module

public import Formalized.P0107.Basic
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Eventual equality is not smooth

The tail flips of a point approach the point and all agree eventually with its
bitwise complement.  A homeomorphism preserves residual sets.  Thus each
invariant Borel predicate agrees generically with its value on the complement,
and this remains true for countably many tests at once.
-/

@[expose] public section

set_option maxHeartbeats 2000000

namespace P0107

open Filter Topology

/-- Complement the bits at positions at least `n`. -/
private def flipTail (n : ℕ) (x : Bits) : Bits := fun i =>
  if n ≤ i then !(x i) else x i

private theorem flip_involutive (n : ℕ) : Function.Involutive (flipTail n) := by
  intro x
  funext i
  unfold flipTail
  split <;> simp

private theorem flip_continuous (n : ℕ) : Continuous (flipTail n) := by
  apply continuous_pi
  intro i
  exact (continuous_of_discreteTopology (f := fun b : Bool => if n ≤ i then !b else b)).comp
    (continuous_apply i)

private theorem flip_residual (n : ℕ) :
    Tendsto (flipTail n) (residual Bits) (residual Bits) := by
  let e : Bits ≃ₜ Bits := ⟨⟨flipTail n, flipTail n, flip_involutive n, flip_involutive n⟩,
    flip_continuous n, flip_continuous n⟩
  exact tendsto_residual_of_isOpenMap e.continuous e.isOpenMap

private theorem flip_limit (x : Bits) :
    Tendsto (fun n => flipTail n x) atTop (𝓝 x) := by
  refine tendsto_pi_nhds.mpr fun i => EventuallyEq.tendsto ?_
  filter_upwards [eventually_gt_atTop i] with n hn
  simp [flipTail, hn.not_ge]

private theorem flip_agree (x : Bits) (n : ℕ) : Agree (flipTail n x) (flipTail 0 x) := by
  filter_upwards [eventually_ge_atTop n] with i hi
  simp [flipTail, hi]

/-- A Borel set invariant under eventual equality cannot distinguish generic
sequences from their complements.  Work outside one meagre exceptional set for
the open approximation of `s` and all of its inverse images under tail flips. -/
private theorem invariant_flip (s : Set Bits) (hs : MeasurableSet s)
    (hi : ∀ x y, Agree x y → (x ∈ s ↔ y ∈ s)) :
    ∀ᶠ x in residual Bits, x ∈ s ↔ flipTail 0 x ∈ s := by
  obtain ⟨u, hu, he⟩ := hs.residualEq_isOpen
  have he' := eventuallyEqSet_iff.mp he
  have hg : ∀ᶠ x in residual Bits, ∀ n : ℕ, flipTail n x ∈ s ↔ flipTail n x ∈ u :=
    eventually_countable_forall.mpr fun n => (flip_residual n).eventually he'
  have himp : ∀ᶠ x in residual Bits, x ∈ s → flipTail 0 x ∈ s := by
    filter_upwards [he', hg] with x hx hgx hxs
    obtain ⟨n, hn⟩ := ((flip_limit x).eventually_mem (hu.mem_nhds (hx.mp hxs))).exists
    exact (hi _ _ (flip_agree x n)).mp ((hgx n).mpr hn)
  filter_upwards [himp, (flip_residual 0).eventually himp] with x hx hy
  exact ⟨hx, fun h => (flip_involutive 0 x) ▸ hy h⟩

/-- No countable family of invariant Borel sets separates the classes of E₀. -/
theorem unseparated_pair {ι : Type*} [Countable ι] (s : ι → Set Bits)
    (hs : ∀ i, MeasurableSet (s i))
    (hi : ∀ i x y, Agree x y → (x ∈ s i ↔ y ∈ s i)) :
    ∃ x y : Bits, ¬Agree x y ∧ ∀ i, x ∈ s i ↔ y ∈ s i := by
  have hg : ∀ᶠ x in residual Bits, ∀ i, x ∈ s i ↔ flipTail 0 x ∈ s i :=
    eventually_countable_forall.mpr fun i => invariant_flip (s i) (hs i) (hi i)
  obtain ⟨x, hx⟩ := (dense_of_mem_residual hg).nonempty
  refine ⟨x, flipTail 0 x, ?_, hx⟩
  intro h
  obtain ⟨i, hi⟩ := h.exists
  exact Bool.not_ne_self (x i) (by simpa [flipTail] using hi.symm)

/-- Eventual equality on Cantor space is not smooth. -/
theorem nonsmooth :
    ¬ ∃ f : Bits → ℝ, Measurable f ∧ ∀ x y, Agree x y ↔ f x = f y := by
  rintro ⟨f, hf, he⟩
  obtain ⟨x, y, hn, hg⟩ := unseparated_pair (fun q : ℚ => f ⁻¹' Set.Ioi (q : ℝ))
    (fun _ => measurableSet_Ioi.preimage hf)
    (fun _ a b hab => by simp only [Set.mem_preimage, (he a b).mp hab])
  change ∀ q : ℚ, (q : ℝ) < f x ↔ (q : ℝ) < f y at hg
  exact hn <| (he x y).mpr <| le_antisymm
    (le_of_forall_rat_lt_imp_le fun q hq => ((hg q).mp hq).le)
    (le_of_forall_rat_lt_imp_le fun q hq => ((hg q).mpr hq).le)

end P0107
