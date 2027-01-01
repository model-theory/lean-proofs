module

public import Formalized.P0158.Event
public import Formalized.P0158.Loss
public import Formalized.P0158.PathProb

/-!
# The scenario of the random walk

`P0158.Stages.chainSc st N s` is the scenario of the random walk of `Formalized.P0158.Chain` on
the sample spaces of `st`, with `N + 1` members. The member `i` has the points `X` (with index
`(i, false)`) and `Y` (with index `(i, true)`) and the tuples `Z (false, false)` (with index
`(i, false)`) and `Z s` (with index `(i, true)`).

* `P0158.Chain.cprob_coord`: the probability of an event that depends on one member of the random
  walk is the probability of this event in the original space.
* `P0158.Chain.AllIn.fromEnd`: if all members satisfy `E`, then every member satisfies `E`.
* `P0158.Frame.realize_of_eventually_pos`: a formula that is true at all points of positive
  probability of almost all stages is true for a realization of the likely formulas.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Filter Finset FiniteEntropy

namespace P0158

namespace Chain

variable {Ω : Type u} {𝒳 𝒴 : Type*} [Fintype Ω] {P : Ω → ℝ} {X : Ω → 𝒳} {Y : Ω → 𝒴}

omit [Fintype Ω] in
theorem first_eq_fromEnd : ∀ (k : ℕ) (c : Chain Ω k), first k c = fromEnd k k c
  | 0, _ => rfl
  | k + 1, c => first_eq_fromEnd k c.1

omit [Fintype Ω] in
theorem coord_zero (N : ℕ) (c : Chain Ω N) : coord N 0 c = first N c := by
  rw [coord, Nat.sub_zero, first_eq_fromEnd]

omit [Fintype Ω] in
theorem coord_self (N : ℕ) (c : Chain Ω N) : coord N N c = last N c := by
  rw [coord, Nat.sub_self, fromEnd_zero]

omit [Fintype Ω] in
/-- If all members satisfy `E`, then every member satisfies `E`. -/
theorem AllIn.fromEnd {E : Ω → Prop} : ∀ (k i : ℕ) (c : Chain Ω k), AllIn E k c →
    E (Chain.fromEnd k i c)
  | 0, _, _, h => h
  | _ + 1, 0, _, h => h.2
  | k + 1, i + 1, c, h => AllIn.fromEnd k i c.1 h.1

/-- The probability of an event that depends on one member of the random walk. -/
theorem cprob_coord (hP : ∀ ω, 0 ≤ P ω) (N i : ℕ) (E : Ω → Prop) :
    cprob (weight P X Y N) (fun c => E (coord N i c)) = cprob P E := by
  classical
  rw [cprob_eq_prob, cprob_eq_prob]
  unfold prob
  have h := sum_law_mul (weight P X Y N) (coord N i) fun ω => if E ω then (1 : ℝ) else 0
  have hpmf : ∀ g, pmf (weight P X Y N) (coord N i) g = P g := fun g =>
    pmf_fromEnd hP N (N - i) g
  simp only [hpmf] at h
  calc ∑ c, (if E (coord N i c) then weight P X Y N c else 0)
      = ∑ c, weight P X Y N c * (if E (coord N i c) then 1 else 0) :=
        sum_congr rfl fun c _ => by split_ifs <;> simp
    _ = ∑ ω, P ω * (if E ω then 1 else 0) := h.symm
    _ = ∑ ω, if E ω then P ω else 0 := sum_congr rfl fun ω _ => by split_ifs <;> simp

end Chain

variable {L : Language.{u, v}} {𝕄 : Type (max u v)} [L.Structure 𝕄] {l m : ℕ}
  {p : Set (L.Formula (Fin l))} {φ : L.Formula (Fin l ⊕ Fin m)} {lam C : ℝ}

/-- The scenario of the random walk with `N + 1` members. -/
noncomputable def Stages.chainSc (st : Stages (𝕄 := 𝕄) p φ lam C) (N : ℕ) (s : Bool × Bool) :
    Scenario 𝕄 l m (Fin (N + 1) × Bool) (Fin (N + 1) × Bool) where
  Ω j := Chain (st.Ω j) N
  fin _ := Chain.fintype N
  P j := Chain.weight (st.P j) (st.X j) (st.Y j) N
  nonneg j := Chain.weight_nonneg (st.nonneg j) N
  sum_one j := Chain.sum_weight (st.nonneg j) (st.sum_one j) N
  pt j c ib := cond ib.2 (st.Y j (Chain.coord N ib.1 c)) (st.X j (Chain.coord N ib.1 c))
  w j c ib := cond ib.2 (st.Z j (Chain.coord N ib.1 c) s)
    (st.Z j (Chain.coord N ib.1 c) (false, false))

variable [Nonempty 𝕄] {st : Stages (𝕄 := 𝕄) p φ lam C}

/-- A formula that is true at all points of positive probability of almost all stages is true
for a realization of the likely formulas. -/
theorem Frame.realize_of_eventually_pos (fr : Frame st) {I K : Type} (sc : Scenario 𝕄 l m I K)
    {𝒰 : Ultrafilter ℕ} {σ : Var L l m I K → 𝕄}
    (hσ : ∀ ψ : L.Formula (Var L l m I K), (fr.sys sc).Likely 𝒰 ψ → ψ.Realize σ)
    {ψ : L.Formula (Var L l m I K)}
    (h : ∀ᶠ j in (𝒰 : Filter ℕ), ∀ ω : sc.Ω j, 0 < sc.P j ω →
      ψ.Realize ((fr.sys sc).ev j ω)) : ψ.Realize σ :=
  hσ ψ fun ε hε => h.mono fun j hj => by
    have h0 : cprob (sc.P j) (fun ω => ¬ ψ.Realize ((fr.sys sc).ev j ω)) ≤
        cprob (sc.P j) (fun _ => False) :=
      cprob_mono (sc.nonneg j) fun ω hω hn => hn (hj ω hω)
    rw [cprob_false] at h0
    exact (h0.trans hε.le : cprob (sc.P j) _ ≤ ε)

/-- The sum of numbers `b a` over a finite set of pairs `(i, a)` with `i < N + 1`. -/
theorem sum_snd_le {α : Type*} {N : ℕ} {b : α → ℝ} {η : ℝ} (hb0 : ∀ a, 0 ≤ b a)
    (hb : ∀ J : Finset α, ∑ a ∈ J, b a ≤ η) (I : Finset (Fin (N + 1) × α)) :
    ∑ x ∈ I, b x.2 ≤ (N + 1) * η := by
  classical
  calc ∑ x ∈ I, b x.2 ≤ ∑ x ∈ (univ : Finset (Fin (N + 1))) ×ˢ I.image Prod.snd, b x.2 := by
        refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => hb0 x.2
        exact mem_product.2 ⟨mem_univ _, mem_image_of_mem _ hx⟩
    _ = ∑ _i : Fin (N + 1), ∑ a ∈ I.image Prod.snd, b a := sum_product _ _ _
    _ ≤ ∑ _i : Fin (N + 1), η := sum_le_sum fun _ _ => hb _
    _ = (N + 1) * η := by simp

end P0158
