module

public import Formalized.P0027.Cube
public import Formalized.P0027.Decide
public import Formalized.P0027.Definable
public import Formalized.P0027.Protected
public import Formalized.P0027.Saturation

/-!
# P0027: elements that fill the standard cut

This file contains Lemma 4.5 of the paper, a version of a lemma of Ehrenfeucht. Let `S` be an
arithmetically closed family that contains the standard system of the countable submodel `K`. For
every `A ∈ S` there is an element `c` that fills the standard cut of `K`, such that `A` is coded
in `K(c)`, and all sets that are coded in `K(c)` belong to `S`.

The first part of the file is about sets of natural numbers. Let `R` be a relation in `S`, and let
`X ∈ S` be infinite. Then there is an infinite set `X' ⊆ X` in `S`, such that the sets
`{n | R m n}` with `m ∈ X'` converge to a set in `S` (`P0027.exists_convergent`). We use the
calculus of `Formalized.P0027.Calculus`.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0027

/-! ### Convergent sequences of sets -/

section

variable {S : Set (Set ℕ)} [PrimrecClosed S] {X : Set ℕ} {R : ℕ → ℕ → Prop}

/-- If every beginning of the set `P` occurs for arbitrarily large `m ∈ X`, then `P` is the limit of
the sets `{n | R m n}` for the elements `m` of an infinite subset of `X`. -/
theorem exists_subsequence (hX : X ∈ S) (hR : In S fun p : ℕ × ℕ ↦ R p.1 p.2) {P : Set ℕ}
    (hP : P ∈ S) (h : ∀ l, ∃ m, l ≤ m ∧ m ∈ X ∧ ∀ i, i < l → (R m i ↔ i ∈ P)) :
    ∃ X' ∈ S, X'.Infinite ∧ X' ⊆ X ∧ ∀ n, ∃ k, ∀ m ∈ X', k ≤ m → (R m n ↔ n ∈ P) := by
  let x (l : ℕ) : ℕ := sInf {m | l ≤ m ∧ m ∈ X ∧ ∀ i, i < l → (R m i ↔ i ∈ P)}
  have hx : InF S x := InF.least (C := fun l m ↦ l ≤ m ∧ m ∈ X ∧ ∀ i, i < l → (R m i ↔ i ∈ P))
    (by belongs)
  have hx' (l : ℕ) : l ≤ x l ∧ x l ∈ X ∧ ∀ i, i < l → (R (x l) i ↔ i ∈ P) :=
    Nat.sInf_mem (s := {m | l ≤ m ∧ m ∈ X ∧ ∀ i, i < l → (R m i ↔ i ∈ P)}) (h l)
  have hX' : In S fun m ↦ ∃ l, x l = m := by belongs
  refine ⟨{m | ∃ l, x l = m}, in_mem.mp hX', ?_, ?_, fun n ↦ ?_⟩
  · refine Set.infinite_of_not_bddAbove fun ⟨b, hb⟩ ↦ ?_
    have h₁ := hb ⟨b + 1, rfl⟩
    have h₂ := (hx' (b + 1)).1
    omega
  · rintro _ ⟨l, rfl⟩
    exact (hx' l).2.1
  · refine ⟨((Finset.range (n + 1)).sup x) + 1, ?_⟩
    rintro _ ⟨l, rfl⟩ hl
    refine (hx' l).2.2 n ?_
    by_contra! hln
    have := Finset.le_sup (f := x) (Finset.mem_range.mpr (by omega : l < n + 1))
    omega

/-- The list `t` occurs as the beginning of the set `{n | R m n}` for infinitely many `m ∈ X`. -/
def Occurs (X : Set ℕ) (R : ℕ → ℕ → Prop) (t : List ℕ) : Prop :=
  ∀ N, ∃ m, N ≤ m ∧ m ∈ X ∧ ∀ i, i < t.length → (t.getD i 0 = 1 ↔ R m i)

/-- The next value on the leftmost branch. -/
noncomputable def nextBit (X : Set ℕ) (R : ℕ → ℕ → Prop) (t : List ℕ) : ℕ :=
  sInf {y | (Occurs X R (t ++ [0]) ∧ y = 0) ∨ (¬Occurs X R (t ++ [0]) ∧ y = 1)}

theorem occurs_hist (hinf : X.Infinite) (n : ℕ) : Occurs X R (hist (nextBit X R) n) := by
  induction n with
  | zero =>
    intro N
    obtain ⟨m, hm, hN⟩ := hinf.exists_gt N
    exact ⟨m, hN.le, hm, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    rw [hist]
    by_cases h : Occurs X R (hist (nextBit X R) n ++ [0])
    · rwa [show nextBit X R (hist (nextBit X R) n) = 0 by simp [nextBit, h]]
    · rw [show nextBit X R (hist (nextBit X R) n) = 1 by simp [nextBit, h]]
      intro N
      unfold Occurs at h
      push Not at h
      obtain ⟨N₁, hN₁⟩ := h
      obtain ⟨m, h₁, h₂, h₃⟩ := ih (max N N₁)
      refine ⟨m, (le_max_left _ _).trans h₁, h₂, ?_⟩
      have hR : R m (hist (nextBit X R) n).length := by
        by_contra hU
        obtain ⟨i, hi, hne⟩ := hN₁ m ((le_max_right _ _).trans h₁) h₂
        rw [getD_concat] at hne
        rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa using hi) with hi' | rfl
        · rw [ite_eq_left hi'] at hne
          rcases hne with ⟨h₅, h₆⟩ | ⟨h₅, h₆⟩
          · exact h₆ ((h₃ i hi').mp h₅)
          · exact h₅ ((h₃ i hi').mpr h₆)
        · simp at hne
          exact hU hne
      intro i hi
      rw [getD_concat]
      rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa using hi) with hi' | rfl
      · rw [ite_eq_left hi']
        exact h₃ i hi'
      · simp [hR]

/-- For every infinite `X ∈ S` there is an infinite `X' ⊆ X` in `S` such that the sets
`{n | R m n}` with `m ∈ X'` converge to a set in `S`. -/
theorem exists_convergent (hX : X ∈ S) (hinf : X.Infinite)
    (hR : In S fun p : ℕ × ℕ ↦ R p.1 p.2) : ∃ X' ∈ S, X'.Infinite ∧ X' ⊆ X ∧
      ∃ P ∈ S, ∀ n, ∃ k, ∀ m ∈ X', k ≤ m → (R m n ↔ n ∈ P) := by
  let P : Set ℕ := {n | nextBit X R (hist (nextBit X R) n) = 1}
  have hO : In S (Occurs X R) := by
    unfold Occurs
    belongs
  have hO' : In S fun p : List ℕ × ℕ ↦ Occurs X R (p.1 ++ [0]) := In.compF hO (by belongs)
  have hB : InF S (nextBit X R) := InF.least (C := fun (t : List ℕ) (y : ℕ) ↦
    (Occurs X R (t ++ [0]) ∧ y = 0) ∨ (¬Occurs X R (t ++ [0]) ∧ y = 1)) (by belongs)
  have hP : P ∈ S := in_mem.mp (in_eq (InF.recursion hB) (InF.prim (Primrec.const 1)))
  obtain ⟨X', hX', h₁, h₂, h₃⟩ := exists_subsequence hX hR hP fun l ↦ by
    obtain ⟨m, hm, hmX, h⟩ := occurs_hist (R := R) hinf l l
    refine ⟨m, hm, hmX, fun i hi ↦ ?_⟩
    have := h i (by rwa [hist_length])
    rw [hist_getD _ hi] at this
    exact this.symm
  exact ⟨X', hX', h₁, h₂, P, hP, h₃⟩

end

/-! ### The new element -/

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Lemma 4.5: let `S` be an arithmetically closed family that contains the standard system of the
countable submodel `K`, and let `A ∈ S`. Then there is an element `c` that fills the standard cut of
`K` such that `A` is coded in `K(c)` and the standard system of `K(c)` is contained in `S`. -/
theorem exists_fill (hV : CountablySaturated V) {K : Submodel V} (hK : (K : Set V).Countable)
    (hn : ∃ t ∈ K, IsNonstandardElement t) {S : Set (Set ℕ)} (hS : ArithClosed S)
    (hKS : K.standardSystem ⊆ S) {A : Set ℕ} (hA : A ∈ S) :
    ∃ c, IsNonstandardElement c ∧ IsBelow K c ∧ A ∈ (K.hull c).standardSystem ∧
      (K.hull c).standardSystem ⊆ S := by
  have := hS.primrecClosed
  obtain ⟨t, ht, htn⟩ := hn
  -- the relation `n ∈ f m` for standard numbers belongs to `S`
  have hrel {f : V → V} (hf : FunOver K fun v : Fin 1 → V ↦ f (v 0)) :
      In S fun p : ℕ × ℕ ↦ ((p.2 : V) ∈ f (p.1 : V)) := by
    obtain ⟨B, hB, hB'⟩ := PredOver.exists_code (K := K) (P := fun x ↦ π₂ x ∈ f (π₁ x))
      (by show_over) ht
    have h₁ : {x : ℕ | (x : V) ∈ B} ∈ S := hKS ⟨B, hB, rfl⟩
    refine (In.comp (in_mem.mpr h₁) (f := fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2)
      (Primrec₂.natPair.comp Primrec.fst Primrec.snd)).congr fun p ↦ ?_
    change _ ↔ ((Nat.pair p.1 p.2 : ℕ) : V) ∈ B
    rw [hB', coe_pair_eq_pair_coe, pi₁_pair, pi₂_pair, ← coe_pair_eq_pair_coe]
    exact ⟨fun h ↦ ⟨htn _, h⟩, fun h ↦ h.2⟩
  -- the numbers that code beginnings of `A`
  have hstart (l : ℕ) : ∃ m : ℕ, l ≤ m ∧ m ∈ (Set.univ : Set ℕ) ∧
      ∀ i, i < l → ((i : V) ∈ (m : V) ↔ i ∈ A) := by
    classical
    obtain ⟨s, -, hs⟩ := Submodel.exists_code_nat (⊤ : Submodel V) l
      (fun i ↦ if i ∈ A then 1 else 0) fun _ _ ↦ by simp
    obtain ⟨B, -, hB⟩ := PredOver.exists_code (K := ⊤) (b := (l : V) + 1)
      (P := fun x : V ↦ x = l ∨ znth s x = 1) (by show_over) (by simp)
    have h₁ : B < ((2 ^ (l + 1) : ℕ) : V) := by
      rw [← pw_natCast]
      have h₂ : B < Exp.exp ((l : V) + 1) := lt_exp_iff.mpr fun x hx ↦ ((hB x).mp hx).1
      rw [exp_eq_pw] at h₂
      push_cast
      exact h₂
    obtain ⟨m, rfl⟩ := eq_nat_of_lt_nat h₁
    refine ⟨m, ?_, trivial, fun i hi ↦ ?_⟩
    · have := lt_of_mem ((hB l).mpr ⟨by simp, .inl rfl⟩)
      exact_mod_cast this.le
    · have hi' : (i : V) < l := by exact_mod_cast hi
      rw [hB, hs i hi]
      by_cases h : i ∈ A
      · simp [h, hi'.le]
      · simp [h, hi'.ne]
  have huniv : (Set.univ : Set ℕ) ∈ S := by
    have h₁ : In S fun _ : ℕ ↦ (0 : ℕ) = 0 := by belongs
    exact in_mem.mp (h₁.congr fun n ↦ by simp)
  obtain ⟨X₀, hX₀, hinf₀, -, h₀⟩ := exists_subsequence (S := S) huniv
    (hrel (f := fun x ↦ x) (.proj 0)) hA hstart
  -- a list of all functions that are definable over `K`
  obtain ⟨f, hf⟩ := (countable_funOver (k := 1) hK).exists_eq_range ⟨_, FunOver.proj 0⟩
  have hfK (k : ℕ) : FunOver K (f k) := (hf ▸ ⟨k, rfl⟩ : f k ∈ {f | FunOver K f})
  -- the decreasing sequence of infinite sets
  let T := {X : Set ℕ // X ∈ S ∧ X.Infinite}
  have hstep (k : ℕ) (X : T) : ∃ (X' : T) (P : Set ℕ), X'.1 ⊆ X.1 ∧ P ∈ S ∧
      ∀ n : ℕ, ∃ b, ∀ m ∈ X'.1, b ≤ m → ((n : V) ∈ f k ![(m : V)] ↔ n ∈ P) := by
    obtain ⟨X', h₁, h₂, h₃, P, hP, h₄⟩ := exists_convergent X.2.1 X.2.2
      (R := fun m n ↦ (n : V) ∈ f k ![(m : V)]) (hrel (f := fun x ↦ f k ![x]) ((hfK k).comp
        (F := fun v ↦ ![v 0]) (.vecCons (.proj 0) .vecEmpty)))
    exact ⟨⟨X', h₁, h₂⟩, P, h₃, hP, h₄⟩
  choose next P hsub hP hlim using hstep
  let X (k : ℕ) : T := k.rec ⟨X₀, hX₀, hinf₀⟩ next
  have hXs (k : ℕ) : X (k + 1) = next k (X k) := rfl
  have hanti {i j : ℕ} (hij : i ≤ j) : (X j).1 ⊆ (X i).1 := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (hXs j ▸ hsub j (X j)).trans ih
  -- the conditions on the new element
  have : Countable K := hK.to_subtype
  let Q : ℕ ⊕ K ⊕ (ℕ × ℕ) → V → Prop
    | .inl n, x => (n : V) < x
    | .inr (.inl d), x => IsNonstandardElement (d : V) → x < d
    | .inr (.inr (k, n)), x => ((n : V) ∈ f k ![x] ↔ n ∈ P k (X k))
  have hQ (i) : ∃ j b, ∀ m ∈ (X j).1, b ≤ m → Q i (m : V) := by
    rcases i with n | d | ⟨k, n⟩
    · exact ⟨0, n + 1, fun m _ hm ↦ by change (n : V) < m; exact_mod_cast hm⟩
    · exact ⟨0, 0, fun m _ _ h ↦ h m⟩
    · obtain ⟨b, hb⟩ := hlim k (X k) n
      exact ⟨k + 1, b, fun m hm hbm ↦ hb m hm hbm⟩
  choose j b hjb using hQ
  obtain ⟨c, hc⟩ := hV.exists_forall (P := Q) (fun i ↦ by
    rcases i with n | d | ⟨k, n⟩
    · change PredOver ⊤ fun v : Fin 1 → V ↦ (n : V) < v 0
      show_over
    · exact (PredOver.const _).imp (by show_over)
    · have h₁ : FunOver ⊤ fun v : Fin 1 → V ↦ f k ![v 0] := ((hfK k).mono le_top).comp
        (F := fun v ↦ ![v 0]) (.vecCons (.proj 0) .vecEmpty)
      exact .iff (by show_over) (.const _)) fun s ↦ by
    obtain ⟨m, hm, hbm⟩ := (X (s.sup j)).2.2.exists_gt (s.sup b)
    exact ⟨m, fun i hi ↦ hjb i m (hanti (Finset.le_sup hi) hm)
      ((Finset.le_sup hi).trans hbm.le)⟩
  have hcP (k n : ℕ) : (n : V) ∈ f k ![c] ↔ n ∈ P k (X k) := hc (.inr (.inr (k, n)))
  have hfun {g : V → V} (hg : FunOver K fun v : Fin 1 → V ↦ g (v 0)) :
      ∃ k, ∀ x, f k ![x] = g x := by
    obtain ⟨k, hk⟩ : (fun v : Fin 1 → V ↦ g (v 0)) ∈ Set.range f := hf ▸ hg
    exact ⟨k, fun x ↦ congrFun hk ![x]⟩
  refine ⟨c, fun n ↦ hc (.inl n), fun d hd hdn ↦ hc (.inr (.inl ⟨d, hd⟩)) hdn, ?_, ?_⟩
  · -- `c` codes the set `A`
    refine ⟨c, K.self_mem_hull c, Set.ext fun n ↦ ?_⟩
    obtain ⟨k, hk⟩ := hfun (g := fun x ↦ x) (.proj 0)
    obtain ⟨b₁, hb₁⟩ := h₀ n
    obtain ⟨b₂, hb₂⟩ := hlim k (X k) n
    obtain ⟨m, hm, hbm⟩ := (X (k + 1)).2.2.exists_gt (max b₁ b₂)
    have h₁ := hb₁ m (hanti (i := 0) (j := k + 1) (Nat.zero_le _) hm)
      ((le_max_left _ _).trans hbm.le)
    have h₂ := hb₂ m hm ((le_max_right _ _).trans hbm.le)
    have h₃ := hcP k n
    rw [hk] at h₂ h₃
    exact h₁.symm.trans (h₂.trans h₃.symm)
  · rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    obtain ⟨k, hk⟩ := hfun hg
    have h₁ : {n : ℕ | (n : V) ∈ g c} = P k (X k) := Set.ext fun n ↦ by
      rw [← hcP k n, hk]; rfl
    exact h₁ ▸ hP k (X k)

end P0027
