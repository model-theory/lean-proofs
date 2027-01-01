module

public import Formalized.P0158.NetTable
public import Formalized.P0158.Skolem
public import Formalized.Common.IndependenceProperty
public import Mathlib.ModelTheory.Encoding

/-!
# Operations at every stage: Skolem functions, nets and tables

For a sequence `st : P0158.Stages p φ lam C` of random pairs with witnesses we need countably many
elements of the structure `𝕄` at every stage that are closed under Skolem functions and contain
nets and tables for the witnesses. We describe them by terms.

* `P0158.Op L l n`: the symbols for the operations with `n` arguments. `Op.sk φ` is the Skolem
  function of the formula `φ(x; y₁, …, yₙ)`. `Op.net k θ e s i c` is the coordinate `c` of the
  point `i` of a net for the formula `θ(v; w, z)` and the witness `Z s`, with `ε = 1 / (e + 1)`;
  its arguments are the parameters `z`. `Op.tab k χ e i c` is the coordinate `c` of the point `i`
  of a table for the formula `χ(w; y, z)` and the witness `Z (false, false)`.
* `P0158.opLang L l`: the language with these function symbols. It is countable if `L` is.
* `P0158.Frame st`: a structure of this language on `𝕄` for every stage, with the properties of
  Skolem functions, nets and tables.
* `P0158.exists_frame`: such a frame exists if no formula has the independence property in `𝕄`.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language

namespace P0158

/-- The symbols for the operations with `n` arguments. -/
inductive Op (L : Language.{u, v}) (l : ℕ) : ℕ → Type (max u v)
  /-- The Skolem function of a formula. -/
  | sk {n : ℕ} (φ : L.Formula (Unit ⊕ Fin n)) : Op L l n
  /-- A coordinate of a point of a net. -/
  | net (k : ℕ) {r : ℕ} (θ : L.Formula (Fin k ⊕ (Fin l ⊕ Fin r))) (e : ℕ) (s : Bool × Bool)
      (i : ℕ) (c : Fin k) : Op L l r
  /-- A coordinate of a point of a table. -/
  | tab (k : ℕ) {r : ℕ} (χ : L.Formula (Fin l ⊕ (Fin k ⊕ Fin r))) (e : ℕ) (i : ℕ) (c : Fin l) :
      Op L l r

/-- The language of the operations. -/
def opLang (L : Language.{u, v}) (l : ℕ) : Language.{max u v, 0} := ⟨Op L l, fun _ => Empty⟩

instance (L : Language.{u, v}) (l : ℕ) [Countable L.Symbols] :
    Countable (Σ n, (opLang L l).Functions n) := by
  let dec : ((Σ n, L.Formula (Unit ⊕ Fin n)) ⊕
      ((Σ k, Σ r, L.Formula (Fin k ⊕ (Fin l ⊕ Fin r)) × ℕ × (Bool × Bool) × ℕ × Fin k) ⊕
      (Σ k, Σ r, L.Formula (Fin l ⊕ (Fin k ⊕ Fin r)) × ℕ × ℕ × Fin l))) →
      Σ n, (opLang L l).Functions n
    | .inl ⟨n, φ⟩ => ⟨n, Op.sk φ⟩
    | .inr (.inl ⟨k, r, θ, e, s, i, c⟩) => ⟨r, Op.net k θ e s i c⟩
    | .inr (.inr ⟨k, r, χ, e, i, c⟩) => ⟨r, Op.tab k χ e i c⟩
  have hdec : Function.Surjective dec := by
    rintro ⟨n, f⟩
    rcases f with φ | ⟨k, θ, e, s, i, c⟩ | ⟨k, χ, e, i, c⟩
    · exact ⟨.inl ⟨_, φ⟩, rfl⟩
    · exact ⟨.inr (.inl ⟨k, _, θ, e, s, i, c⟩), rfl⟩
    · exact ⟨.inr (.inr ⟨k, _, χ, e, i, c⟩), rfl⟩
  exact hdec.countable

variable {L : Language.{u, v}} {𝕄 : Type (max u v)} [L.Structure 𝕄] {l m : ℕ}
  {p : Set (L.Formula (Fin l))} {φ : L.Formula (Fin l ⊕ Fin m)} {lam C : ℝ}

/-- **Operations at every stage.** -/
structure Frame [Nonempty 𝕄] (st : Stages (𝕄 := 𝕄) p φ lam C) where
  /-- The operations at the stage `j`. -/
  str : ℕ → (opLang L l).Structure 𝕄
  /-- The number of points in a net. -/
  netSize : ∀ (k r : ℕ), L.Formula (Fin k ⊕ (Fin l ⊕ Fin r)) → ℕ → ℕ
  /-- The number of points in a table. -/
  tabSize : ∀ (k r : ℕ), L.Formula (Fin l ⊕ (Fin k ⊕ Fin r)) → ℕ → ℕ
  sk_eq : ∀ (j n : ℕ) (ψ : L.Formula (Unit ⊕ Fin n)) (a : Fin n → 𝕄),
    (str j).funMap (Op.sk ψ : (opLang L l).Functions n) a = skolem ψ a
  net_spec : ∀ (j k r : ℕ) (θ : L.Formula (Fin k ⊕ (Fin l ⊕ Fin r))) (e : ℕ) (s : Bool × Bool)
    (d : Fin r → 𝕄) (v : Fin k → 𝕄), ∃ i < netSize k r θ e,
      cprob (st.P j) (fun ω => ¬ (θ.Realize (Sum.elim v (Sum.elim (st.Z j ω s) d)) ↔
        θ.Realize (Sum.elim (fun c => (str j).funMap
          (Op.net k θ e s i c : (opLang L l).Functions r) d) (Sum.elim (st.Z j ω s) d)))) ≤
        1 / ((e : ℝ) + 1)
  tabSize_pos : ∀ (k r : ℕ) (χ : L.Formula (Fin l ⊕ (Fin k ⊕ Fin r))) (e : ℕ),
    0 < tabSize k r χ e
  tab_spec : ∀ (j k r : ℕ) (χ : L.Formula (Fin l ⊕ (Fin k ⊕ Fin r))) (e : ℕ) (d : Fin r → 𝕄)
    (b : Fin k → 𝕄),
      |P0153.freq (fun i : Fin (tabSize k r χ e) => χ.Realize (Sum.elim (fun c => (str j).funMap
          (Op.tab k χ e i c : (opLang L l).Functions r) d) (Sum.elim b d))) -
        cprob (st.P j) (fun ω => χ.Realize (Sum.elim (st.Z j ω (false, false)) (Sum.elim b d)))| ≤
        1 / ((e : ℝ) + 1)

/-- A formula without the independence property gives a family of bounded VC-dimension. -/
theorem vcDimLE_of_not_hasIndependencePropertyAt {α β : Type} {θ : L.Formula (α ⊕ β)} {n : ℕ}
    (h : ¬ θ.HasIndependencePropertyAt 𝕄 n) :
    P0153.VCDimLE (fun (a : α → 𝕄) (b : β → 𝕄) => θ.Realize (Sum.elim a b)) n := fun y hy =>
  h ⟨y ∘ Fin.castSucc, fun I => hy.comp Fin.castSuccEmb I⟩

section Existence

variable [Nonempty 𝕄]
  (hNIP : ∀ (α β : Type) [Finite α] [Finite β] (θ : L.Formula (α ⊕ β)),
    ∃ n, ¬ θ.HasIndependencePropertyAt 𝕄 n)

include hNIP

/-- Nets for a formula `θ(v; w, z)`, with a number of points that depends only on the formula and
on `ε = 1 / (e + 1)`. -/
theorem exists_netData (k r : ℕ) (θ : L.Formula (Fin k ⊕ (Fin l ⊕ Fin r))) (e : ℕ) :
    ∃ N : ℕ, ∀ {Ω : Type (max u v)} [Fintype Ω] (P : Ω → ℝ), (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 →
      ∀ (z : Ω → Fin l → 𝕄) (d : Fin r → 𝕄), ∃ pts : ℕ → Fin k → 𝕄, ∀ v : Fin k → 𝕄, ∃ i < N,
        cprob P (fun ω => ¬ (θ.Realize (Sum.elim v (Sum.elim (z ω) d)) ↔
          θ.Realize (Sum.elim (pts i) (Sum.elim (z ω) d)))) ≤ 1 / ((e : ℝ) + 1) := by
  classical
  obtain ⟨χ, hχ⟩ : ∃ χ : L.Formula ((Fin k ⊕ Fin k) ⊕ (Fin l ⊕ Fin r)),
      ∀ (v v' : Fin k → 𝕄) (b : Fin l ⊕ Fin r → 𝕄), χ.Realize (Sum.elim (Sum.elim v v') b) ↔
        ¬ (θ.Realize (Sum.elim v b) ↔ θ.Realize (Sum.elim v' b)) := by
    refine ⟨((θ.relabel (Sum.map Sum.inl id)).iff (θ.relabel (Sum.map Sum.inr id))).not,
      fun v v' b => ?_⟩
    have e1 : Sum.elim (Sum.elim v v') b ∘ Sum.map Sum.inl id = Sum.elim v b := by
      funext x
      rcases x with x | x <;> rfl
    have e2 : Sum.elim (Sum.elim v v') b ∘ Sum.map Sum.inr id = Sum.elim v' b := by
      funext x
      rcases x with x | x <;> rfl
    rw [Formula.realize_not, Formula.realize_iff, Formula.realize_relabel,
      Formula.realize_relabel, e1, e2]
  obtain ⟨n, hn⟩ := hNIP _ _ χ
  have hvcχ := (vcDimLE_of_not_hasIndependencePropertyAt hn).mono (le_max_left n 1)
  have hε0 : (0 : ℝ) < 1 / ((e : ℝ) + 1) := by positivity
  have hε1 : 1 / ((e : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
  refine ⟨2 ^ Nat.floor ((2 * ((max n 1 : ℕ) : ℝ) / (1 / ((e : ℝ) + 1))) *
    Real.log (11 / (1 / ((e : ℝ) + 1)))), fun {Ω} _ P hP hP1 z d => ?_⟩
  obtain ⟨pts, hpts⟩ := exists_net_points hP hP1
    (fun (v : Fin k → 𝕄) (ω : Ω) => θ.Realize (Sum.elim v (Sum.elim (z ω) d)))
    (le_max_right n 1) (fun y hy => hvcχ (fun i => Sum.elim (z (y i)) d) fun s => by
      obtain ⟨vv, h⟩ := hy s
      exact ⟨Sum.elim vv.1 vv.2, fun i => (hχ _ _ _).trans (h i)⟩) hε0 hε1
  refine ⟨fun i => if h : i < _ then pts ⟨i, h⟩ else Classical.arbitrary _, fun v => ?_⟩
  obtain ⟨i, hi⟩ := hpts v
  refine ⟨i.1, i.2, ?_⟩
  simp only [i.2, dite_true]
  exact hi

/-- Tables for a formula `χ(w; y, z)`, with a number of points that depends only on the formula
and on `ε = 1 / (e + 1)`. -/
theorem exists_tabData (k r : ℕ) (χ : L.Formula (Fin l ⊕ (Fin k ⊕ Fin r))) (e : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∀ {Ω : Type (max u v)} [Fintype Ω] (P : Ω → ℝ), (∀ ω, 0 ≤ P ω) →
      ∑ ω, P ω = 1 → ∀ (z : Ω → Fin l → 𝕄) (d : Fin r → 𝕄), ∃ pts : ℕ → Fin l → 𝕄,
        ∀ b : Fin k → 𝕄,
          |P0153.freq (fun i : Fin n => χ.Realize (Sum.elim (pts i) (Sum.elim b d))) -
            cprob P (fun ω => χ.Realize (Sum.elim (z ω) (Sum.elim b d)))| ≤
            1 / ((e : ℝ) + 1) := by
  classical
  obtain ⟨χ', hχ'⟩ : ∃ χ' : L.Formula (Fin k ⊕ (Fin l ⊕ Fin r)),
      ∀ (b : Fin k → 𝕄) (w : Fin l → 𝕄) (d : Fin r → 𝕄),
        χ'.Realize (Sum.elim b (Sum.elim w d)) ↔ χ.Realize (Sum.elim w (Sum.elim b d)) := by
    refine ⟨χ.relabel (Sum.elim (fun w => .inr (.inl w))
      (Sum.elim .inl fun z => .inr (.inr z))), fun b w d => ?_⟩
    rw [Formula.realize_relabel]
    congr! 1
    funext x
    rcases x with x | x | x <;> rfl
  obtain ⟨n₀, hn₀⟩ := hNIP _ _ χ'
  have hvc := vcDimLE_of_not_hasIndependencePropertyAt hn₀
  obtain ⟨s, hs, htab⟩ := exists_table.{max u v, max u v} n₀
    (by positivity : (0 : ℝ) < 1 / ((e : ℝ) + 1))
  refine ⟨s, hs, fun {Ω} _ P hP hP1 z d => ?_⟩
  obtain ⟨ω, hω⟩ := htab P hP hP1
    (fun (b : Fin k → 𝕄) (ω : Ω) => χ.Realize (Sum.elim (z ω) (Sum.elim b d)))
    (fun y hy => hvc (fun i => Sum.elim (z (y i)) d) fun t => by
      obtain ⟨b, h⟩ := hy t
      exact ⟨b, fun i => (hχ' _ _ _).trans (h i)⟩)
  refine ⟨fun i => if h : i < s then z (ω ⟨i, h⟩) else Classical.arbitrary _, fun b => ?_⟩
  have := hω b
  have e1 : (fun i : Fin s => χ.Realize (Sum.elim
      ((fun i => if h : i < s then z (ω ⟨i, h⟩) else Classical.arbitrary _) i.1)
      (Sum.elim b d))) = fun i : Fin s => χ.Realize (Sum.elim (z (ω i)) (Sum.elim b d)) := by
    funext i
    simp only [i.2, dite_true]
  rw [e1]
  exact this

/-- The operations at a stage, for given nets and tables. -/
noncomputable def opFun
    (npts : ∀ (k r : ℕ), L.Formula (Fin k ⊕ (Fin l ⊕ Fin r)) → ℕ → Bool × Bool → (Fin r → 𝕄) →
      ℕ → Fin k → 𝕄)
    (tpts : ∀ (k r : ℕ), L.Formula (Fin l ⊕ (Fin k ⊕ Fin r)) → ℕ → (Fin r → 𝕄) →
      ℕ → Fin l → 𝕄) : ∀ {n : ℕ}, Op L l n → (Fin n → 𝕄) → 𝕄
  | _, .sk ψ, a => skolem ψ a
  | _, .net k θ e s i c, a => npts k _ θ e s a i c
  | _, .tab k χ e i c, a => tpts k _ χ e a i c

/-- **A frame exists.** -/
theorem exists_frame (st : Stages (𝕄 := 𝕄) p φ lam C) : Nonempty (Frame st) := by
  classical
  choose N hN using fun (k r : ℕ) (θ : L.Formula (Fin k ⊕ (Fin l ⊕ Fin r))) (e : ℕ) =>
    exists_netData hNIP k r θ e
  choose n hn0 hn using fun (k r : ℕ) (χ : L.Formula (Fin l ⊕ (Fin k ⊕ Fin r))) (e : ℕ) =>
    exists_tabData hNIP k r χ e
  choose npts hnpts using fun (j k r : ℕ) (θ : L.Formula (Fin k ⊕ (Fin l ⊕ Fin r))) (e : ℕ)
    (s : Bool × Bool) (d : Fin r → 𝕄) =>
      hN k r θ e (st.P j) (st.nonneg j) (st.sum_one j) (fun ω => st.Z j ω s) d
  choose tpts htpts using fun (j k r : ℕ) (χ : L.Formula (Fin l ⊕ (Fin k ⊕ Fin r))) (e : ℕ)
    (d : Fin r → 𝕄) =>
      hn k r χ e (st.P j) (st.nonneg j) (st.sum_one j) (fun ω => st.Z j ω (false, false)) d
  exact ⟨{
    str := fun j => ⟨fun {_} f a => opFun (npts j) (tpts j) f a, fun {_} r _ => r.elim⟩
    netSize := N
    tabSize := n
    sk_eq := fun _ _ _ _ => rfl
    net_spec := fun j k r θ e s d v => hnpts j k r θ e s d v
    tabSize_pos := hn0
    tab_spec := fun j k r χ e d b => htpts j k r χ e d b }⟩

end Existence

end P0158
