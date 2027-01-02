module

public import Formalized.P0151.Cluster
public import Formalized.P0151.Intersection
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Fintype.BigOperators

/-!
# Two prime runs with simultaneous good differences

Each choice of a position in every block admits a run of consecutive primes. Pick one
run for each choice, then restrict to the most frequent pattern of block indices. Its
density is bounded below independently of the width of the blocks and of the modulus.
-/

@[expose] public section

namespace P0151
open Finset
variable {k K D q M : ℕ} [NeZero M]

/-- A tuple of multiples of `q` also consists of multiples of any divisor `D`. -/
theorem Cluster.of_dvd (C : Cluster k K D) (h : D ∣ q) : Cluster k K q := by
  intro S hS hs
  exact C S hS fun s hmem => ⟨(hs s hmem).1, h.trans (hs s hmem).2⟩

/-- Choose a run with one offset in each of `k + 1` distinct blocks. -/
theorem Cluster.block_run (C : Cluster k K q) (hq : 0 < q) (x : Fin K → ZMod M) :
    ∃ f : Fin (k + 1) → Fin K, Function.Injective f ∧
      ∃ A : ℕ, ∃ a : ℕ → ℕ, PrimeRun k a ∧
        ∀ i : Fin (k + 1),
          a i.val = A + q * ((f i).val * M + (x (f i)).val + 1) := by
  let t (j : Fin K) := q * (j.val * M + (x j).val + 1)
  have mono : StrictMono t := by
    intro i j hij
    apply Nat.mul_lt_mul_of_pos_left _ hq
    have h := Nat.mul_le_mul_right M (show i.val + 1 ≤ j.val from hij)
    rw [Nat.add_mul, Nat.one_mul] at h
    have := (x i).val_lt
    omega
  let S := univ.image t
  have hS : S.card = K := by simp [S, card_image_of_injective _ mono.injective]
  have hs : ∀ s ∈ S, 0 < s ∧ q ∣ s := by
    intro s h
    obtain ⟨j, _, rfl⟩ := mem_image.mp h
    exact ⟨Nat.mul_pos hq (Nat.succ_pos _), dvd_mul_right _ _⟩
  obtain ⟨A, a, ha, hm⟩ := C.window hS hs
  have ex (i : Fin (k + 1)) : ∃ j, a i.val = A + t j := by
    obtain ⟨s, h, e⟩ := hm i.val (Nat.le_of_lt_succ i.isLt)
    obtain ⟨j, _, rfl⟩ := mem_image.mp h
    exact ⟨j, e⟩
  choose f hf using ex
  have inc : StrictMono (fun i : Fin (k + 1) => A + t (f i)) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    rw [← hf, ← hf]
    exact ha.increasing i.val i.isLt
  exact ⟨f, fun _ _ e => inc.injective (congrArg (fun j => A + t j) e), A, a, ha, hf⟩

/-- The error tolerance is chosen before the modulus and the width of the blocks. -/
theorem exists_two_runs (k K : ℕ) (hK : 0 < K) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ {q M : ℕ} [NeZero M], 0 < q → Cluster k K q →
      ∀ (r : Fin (k + 1) → ℕ), (∀ i, Overlap (M := M) q (r i) ε) →
      ∃ (a b : ℕ → ℕ) (A B : ℕ) (f : Fin (k + 1) → Fin K) (x y : Fin K → ZMod M),
        PrimeRun k a ∧ PrimeRun k b ∧ Function.Injective f ∧
        (∀ i : Fin (k + 1),
          a i.val = A + q * ((f i).val * M + (x (f i)).val + 1)) ∧
        (∀ i : Fin (k + 1),
          b i.val = B + q * ((f i).val * M + (y (f i)).val + 1)) ∧
        ∀ i, PrimeShift (q := q) (M := M) (r i) (y (f i) - x (f i)).val := by
  classical
  let : NeZero K := ⟨hK.ne'⟩
  have hp : 0 < (K : ℝ)^(k + 1) := pow_pos (Nat.cast_pos.mpr hK) _
  obtain ⟨ε, hε, he, h⟩ := exists_error k (inv_pos.mpr hp)
  refine ⟨ε, hε, he, ?_⟩
  intro q M _ hq C r hov
  choose F hF using C.block_run hq (M := M)
  have size : Fintype.card (Fin (k + 1) → Fin K) • (((K : ℝ)^(k + 1))⁻¹ * (M : ℝ)^K) ≤
      (Fintype.card (Fin K → ZMod M) : ℝ) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul, Nat.cast_pow,
      mul_inv_cancel_left₀ hp.ne', le_refl]
  obtain ⟨f, hf⟩ := Fintype.exists_le_card_fiber_of_nsmul_le_card F size
  let S := univ.filter fun x => F x = f
  have pos : 0 < (S.card : ℝ) :=
    (mul_pos (inv_pos.mpr hp) (pow_pos (Nat.cast_pos.mpr (NeZero.pos M)) K)).trans_le hf
  obtain ⟨z, hz⟩ := card_pos.mp (Nat.cast_pos.mp pos)
  have inj : Function.Injective f := (mem_filter.mp hz).2 ▸ (hF z).1
  obtain ⟨x, hx, y, hy, hg⟩ := h f inj r hov S hf
  obtain ⟨A, a, ha, hax⟩ := (hF x).2
  obtain ⟨B, b, hb, hby⟩ := (hF y).2
  rw [(mem_filter.mp hx).2] at hax
  rw [(mem_filter.mp hy).2] at hby
  exact ⟨a, b, A, B, f, x, y, ha, hb, inj, hax, hby, hg⟩

end P0151
