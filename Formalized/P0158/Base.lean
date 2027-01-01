module

public import Formalized.P0158.Realize

/-!
# The scenario of one random pair

`P0158.Stages.base` is the scenario of the sequence `st` itself: the two points are `X` (with
index `false`) and `Y` (with index `true`), and the four tuples are the witnesses `Z (s, t)`.
For a realization `σ` of all likely formulas of this scenario:

* `P0158.Frame.base_realize_p`: the four tuples realize `p`.
* `P0158.Frame.base_realize_X`, `P0158.Frame.base_realize_Y`: `φ(Z (s, t); X)` is true exactly
  for `s = true`, and `φ(Z (s, t); Y)` exactly for `t = true`.
* `P0158.Frame.base_realize_iff`: the four tuples satisfy the same formulas with parameters among
  the values of the fixed elements.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Filter

namespace P0158

variable {L : Language.{u, v}} {𝕄 : Type (max u v)} [L.Structure 𝕄] {l m : ℕ}
  {p : Set (L.Formula (Fin l))} {φ : L.Formula (Fin l ⊕ Fin m)} {lam C : ℝ}

/-- The scenario of the sequence `st` itself. -/
def Stages.base (st : Stages (𝕄 := 𝕄) p φ lam C) : Scenario 𝕄 l m Bool (Bool × Bool) where
  Ω := st.Ω
  fin := st.fin
  P := st.P
  nonneg := st.nonneg
  sum_one := st.sum_one
  pt j ω i := cond i (st.Y j ω) (st.X j ω)
  w j ω k := st.Z j ω k

/-- The instance of a formula `θ(w; v)` for the tuple `w k` and a tuple of variables. -/
def instW {I K : Type} {β : Type*} (θ : L.Formula (Fin l ⊕ β)) (k : K)
    (b : β → Var L l m I K) : L.Formula (Var L l m I K) :=
  θ.relabel (Sum.elim (wVar k) b)

theorem realize_instW {I K : Type} {β : Type*} (θ : L.Formula (Fin l ⊕ β)) (k : K)
    (b : β → Var L l m I K) (σ : Var L l m I K → 𝕄) :
    (instW θ k b).Realize σ ↔ θ.Realize (Sum.elim (fun c => σ (wVar k c)) fun i => σ (b i)) := by
  rw [instW, Formula.realize_relabel]
  congr! 1
  funext x
  rcases x with x | x <;> rfl

variable [Nonempty 𝕄] {st : Stages (𝕄 := 𝕄) p φ lam C}

namespace Frame

variable (fr : Frame st) {I K : Type} (sc : Scenario 𝕄 l m I K) {𝒰 : Ultrafilter ℕ}
  {σ : Var L l m I K → 𝕄}

/-- An instance with fixed elements as parameters, at a point of a stage. -/
theorem realize_instW_fixed (j : ℕ) (ω : (fr.sys sc).Ω j) {n : ℕ}
    (θ : L.Formula (Fin l ⊕ Fin n)) (k : K)
    (ts : Fin n → (opLang L l).Term Empty) :
    (instW θ k fun i => fixedVar (ts i)).Realize ((fr.sys sc).ev j ω) ↔
      θ.Realize (Sum.elim (sc.w j ω k) fun i => fr.fix j (ts i)) := by
  rw [realize_instW]
  congr! 1
  funext x
  rcases x with x | x
  · rfl
  · exact fr.ev_fixedVar sc j ω (ts x)

/-- An instance with a point as parameter, at a point of a stage. -/
theorem realize_instW_pt (j : ℕ) (ω : (fr.sys sc).Ω j) (θ : L.Formula (Fin l ⊕ Fin m)) (k : K)
    (i : I) :
    (instW θ k fun c => ptVar i (Term.var c)).Realize ((fr.sys sc).ev j ω) ↔
      θ.Realize (Sum.elim (sc.w j ω k) (sc.pt j ω i)) := by
  rw [realize_instW]
  congr! 1

/-- A formula that is equivalent to a fixed statement at all points of almost all stages is
equivalent to it for the realization. -/
theorem realize_iff_of_eventually
    (hσ : ∀ ψ : L.Formula (Var L l m I K), (fr.sys sc).Likely 𝒰 ψ → ψ.Realize σ)
    {ψ : L.Formula (Var L l m I K)} {Q : Prop}
    (h : ∀ᶠ j in (𝒰 : Filter ℕ), ∀ ω, ψ.Realize ((fr.sys sc).ev j ω) ↔ Q) : ψ.Realize σ ↔ Q := by
  by_cases hQ : Q
  · exact iff_of_true (fr.realize_of_eventually sc hσ (h.mono fun j hj ω => (hj ω).2 hQ)) hQ
  · refine iff_of_false ?_ hQ
    have := fr.realize_of_eventually sc hσ (ψ := ψ.not)
      (h.mono fun j hj ω => by rw [Formula.realize_not, hj ω]; exact hQ)
    exact this

end Frame

namespace Frame

variable (fr : Frame st) {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
  {σ : Var L l m Bool (Bool × Bool) → 𝕄}
  (hσ : ∀ ψ : L.Formula (Var L l m Bool (Bool × Bool)),
    (fr.sys st.base).Likely 𝒰 ψ → ψ.Realize σ)

include h𝒰 hσ

/-- The four tuples realize `p`. -/
theorem base_realize_p {ψ : L.Formula (Fin l)} (hψ : ψ ∈ p) (k : Bool × Bool) :
    ψ.Realize fun c => σ (wVar k c) := by
  have := fr.realize_of_eventually st.base hσ (ψ := ψ.relabel (wVar k))
    (((st.realize_p ψ hψ).filter_mono h𝒰).mono fun j hj ω => by
      rw [Formula.realize_relabel]
      exact hj ω k)
  rwa [Formula.realize_relabel] at this

omit h𝒰 in
/-- `φ(Z (s, t); X)` is true exactly for `s = true`. -/
theorem base_realize_X (k : Bool × Bool) :
    φ.Realize (Sum.elim (fun c => σ (wVar k c)) fun c => σ (ptVar false (Term.var c))) ↔
      k.1 = true := by
  rw [← realize_instW]
  refine fr.realize_iff_of_eventually st.base hσ (Eventually.of_forall fun j ω => ?_)
  rw [realize_instW, ← st.realize_X j ω k]
  congr! 1

omit h𝒰 in
/-- `φ(Z (s, t); Y)` is true exactly for `t = true`. -/
theorem base_realize_Y (k : Bool × Bool) :
    φ.Realize (Sum.elim (fun c => σ (wVar k c)) fun c => σ (ptVar true (Term.var c))) ↔
      k.2 = true := by
  rw [← realize_instW]
  refine fr.realize_iff_of_eventually st.base hσ (Eventually.of_forall fun j ω => ?_)
  rw [realize_instW, ← st.realize_Y j ω k]
  congr! 1

/-- The four tuples satisfy the same formulas with parameters among the values of the fixed
elements. -/
theorem base_realize_iff (k k' : Bool × Bool) {n : ℕ} (θ : L.Formula (Fin l ⊕ Fin n))
    {b : Fin n → 𝕄} (hb : ∀ i, b i ∈ fixedSet σ) :
    θ.Realize (Sum.elim (fun c => σ (wVar k c)) b) ↔
      θ.Realize (Sum.elim (fun c => σ (wVar k' c)) b) := by
  choose ts hts using hb
  obtain rfl : b = fun i => σ (fixedVar (ts i)) := funext fun i => (hts i).symm
  rw [← realize_instW, ← realize_instW, ← Formula.realize_iff]
  refine hσ _ fun ε hε => ?_
  refine ((st.indist n θ ε hε).filter_mono h𝒰).mono fun j hj => ?_
  refine le_trans ?_ (hj fun i => fr.fix j (ts i))
  have e : ∀ (k : Bool × Bool) (ω : st.Ω j), (Sum.elim (fun c => (fr.sys st.base).ev j ω (wVar k c))
      fun i => (fr.sys st.base).ev j ω (fixedVar (ts i))) =
      Sum.elim (st.Z j ω k) fun i => fr.fix j (ts i) := by
    intro k ω
    funext x
    rcases x with x | x
    · rfl
    · exact fr.ev_fixedVar st.base j ω (ts x)
  have hmono : cprob (st.P j) (fun ω => ¬ ((instW θ k fun i => fixedVar (ts i)).iff
      (instW θ k' fun i => fixedVar (ts i))).Realize ((fr.sys st.base).ev j ω)) ≤
      cprob (st.P j) (fun ω => ∃ s s', ¬ (θ.Realize (Sum.elim (st.Z j ω s)
        fun i => fr.fix j (ts i)) ↔ θ.Realize (Sum.elim (st.Z j ω s') fun i => fr.fix j (ts i)))) :=
    cprob_mono (st.nonneg j) fun ω _ hω => by
      refine ⟨k, k', fun hiff => hω ?_⟩
      rw [Formula.realize_iff, realize_instW, realize_instW, e, e]
      exact hiff
  exact hmono

end Frame

end P0158
