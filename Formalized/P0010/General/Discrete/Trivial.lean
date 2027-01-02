module

public import Formalized.P0010.General.Discrete.Shift

/-!
# Definable functions of several members of a sequence of consecutive elements

Let `e 0, e 1, …` be a sequence of consecutive elements of an o-minimal structure `U`, and let
`H : U ^ m → U` be definable. We show that, for separated tuples of members of the sequence, the
value `H (e (x 1), …, e (x m))` depends on at most one of the numbers `x 1, …, x m`
(`P0010.IsConsecutive.exists_forall_ne_eq`). So the sequence has a *trivial* geometry with respect
to functions with values in `U`.

If we increase all indices from position `i` on by one, then the value of `H` does not change, or it
changes to the next element in a direction that depends only on `i`
(`P0010.IsConsecutive.exists_slope`). Let `j` be the last position for which the value changes. If
for a position `i < j` the value changes in another way than for `j`, then there is `c ∈ {1, 2}`
such that `H` has the same value if we increase the index at `i` by `a` and the index at `j` by
`c a`, but another value if we increase the index at `j` by `c a + 1`. This is impossible, because
the truth value of a definable relation is constant for separated tuples. So the value changes in
the same way for all positions `i ≤ j`, and it follows that it does not depend on the other indices.

For a definable map `g` to an arbitrary sort we show that either `g` does not depend on a given
index, or the values are different whenever this index changes by a large number
(`P0010.IsConsecutive.exists_eq_or_dependsOn`).
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language

universe u v w w'

namespace P0010

/-- The tuple `((l + 1) G)_l` with `a` added at position `i` and `b` added at position `j`. -/
def perturbed (G : ℕ) {m : ℕ} (i j : Fin m) (a b : ℕ) : Fin m → ℕ :=
  fun l => (l + 1) * G + (if l = i then a else 0) + if l = j then b else 0

theorem separated_perturbed {D G m : ℕ} {i j : Fin m} (hij : i ≠ j) {a b : ℕ} (ha : a + D ≤ G)
    (hb : b + D ≤ G) : Separated D (perturbed G i j a b) := by
  have h₀ (l : Fin m) : (l + 1) * G ≤ perturbed G i j a b l := by
    unfold perturbed
    omega
  have h₁ (l : Fin m) : perturbed G i j a b l + D ≤ (l + 2) * G := by
    have h₂ : ((l : ℕ) + 2) * G = (l + 1) * G + G := by ring
    unfold perturbed
    rcases eq_or_ne l i with rfl | h
    · rw [ite_eq_left rfl, ite_eq_right hij]
      omega
    · rw [ite_eq_right h]
      split_ifs <;> omega
  refine ⟨fun l => ?_, fun l l' hl => ?_⟩
  · have h₂ : ((l : ℕ) + 1) * G = l * G + G := by ring
    have := h₀ l
    have := Nat.zero_le (l * G)
    omega
  · have h₂ : ((l : ℕ) + 2) * G ≤ (l' + 1) * G :=
      Nat.mul_le_mul_right _ (by have := Fin.lt_def.1 hl; omega)
    exact (h₁ l).trans (h₂.trans (h₀ l'))

theorem update_perturbed_left {G m : ℕ} {i j : Fin m} (hij : i ≠ j) (a b : ℕ) :
    Function.update (perturbed G i j a b) i (perturbed G i j a b i + 1) =
      perturbed G i j (a + 1) b := by
  funext l
  rcases eq_or_ne l i with rfl | hl
  · simp only [Function.update_self, perturbed, ite_true, ite_eq_right hij]
    omega
  · simp only [Function.update_of_ne hl, perturbed, ite_eq_right hl]

theorem update_perturbed_right {G m : ℕ} {i j : Fin m} (hij : i ≠ j) (a b : ℕ) :
    Function.update (perturbed G i j a b) j (perturbed G i j a b j + 1) =
      perturbed G i j a (b + 1) := by
  funext l
  rcases eq_or_ne l j with rfl | hl
  · simp only [Function.update_self, perturbed, ite_true, ite_eq_right hij.symm]
    omega
  · simp only [Function.update_of_ne hl, perturbed, ite_eq_right hl]

/-- The element `b` is the immediate successor of `a` in the direction `Q`. -/
def Covers {U : Type w} (Q : U → U → Prop) (a b : U) : Prop := Q a b ∧ ∀ c, Q a c → ¬ Q c b

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] [LinearOrder U] [L.IsOrdered]
  [L.OrderedStructure U] [L.IsOMinimal U] {R : U → U → Prop} {e : ℕ → U}

/-- **The change of a definable function.** If all indices from position `i` on are increased by
one, then the value of a definable function does not change, for all separated tuples, or there is a
direction such that for all separated tuples the new value is the immediate successor of the old
value in this direction. -/
theorem IsConsecutive.exists_slope (he : IsConsecutive R e) {m : ℕ} {H : (Fin m → U) → U}
    (hH : L.DefinableOver (univ : Set U) H) (i : ℕ) :
    ∃ D : ℕ, (∀ x, Separated D x → H (fun l => e (shiftFrom i x l)) = H fun l => e (x l)) ∨
      ∃ Q : U → U → Prop, IsDirection Q ∧ ∀ x, Separated D x →
        Covers Q (H fun l => e (x l)) (H fun l => e (shiftFrom i x l)) := by
  obtain ⟨σ, hσ, hσe⟩ := he.exists_definableOver_shiftFrom (L := L) (m := m) i
  have hS₀ : L.IsDefinableSetOver (univ : Set U) {y | H (σ y) = H y} := .eq (hH.comp hσ) hH
  have hS (Q : U → U → Prop) (hQ : IsDirection Q) :
      L.IsDefinableSetOver (univ : Set U) {y | Covers Q (H y) (H (σ y))} :=
    hQ.definable_covers hH (hH.comp hσ)
  obtain ⟨D₀, h₀⟩ := he.exists_separated hS₀
  obtain ⟨D₁, h₁⟩ := he.exists_separated (hS (· < ·) (.inl rfl))
  obtain ⟨D₂, h₂⟩ := he.exists_separated (hS (· > ·) (.inr rfl))
  simp only [mem_ofPred_eq, hσe] at h₀ h₁ h₂
  let D := max D₀ (max D₁ D₂)
  have hD₀ : D₀ ≤ D := le_max_left _ _
  have hD₁ : D₁ ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD₂ : D₂ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨x, τ, hτ, hτe, hx', hx⟩ := he.exists_path (L := L) m i D
  have hh : L.DefinableOver (univ : Set U) fun u => H (τ u) := hH.comp hτ
  refine ⟨D, ?_⟩
  rcases he.eventually_eq_or_covers hh with h₃ | ⟨Q, hQ, h₃⟩
  · obtain ⟨n, hn, hn'⟩ := (h₃.and hx).exists
    rw [hτe, hτe, ← hx'] at hn
    refine .inl fun x hx' => (h₀.resolve_right fun h₄ => ?_) x (hx'.mono hD₀)
    exact h₄ _ (hn'.mono hD₀) hn
  · obtain ⟨n, hn, hn'⟩ := (h₃.and hx).exists
    rw [hτe, hτe, ← hx'] at hn
    refine .inr ⟨Q, hQ, ?_⟩
    rcases hQ with rfl | rfl
    · refine fun x hx' => (h₁.resolve_right fun h₄ => ?_) x (hx'.mono hD₁)
      exact h₄ _ (hn'.mono hD₁) hn
    · refine fun x hx' => (h₂.resolve_right fun h₄ => ?_) x (hx'.mono hD₂)
      exact h₄ _ (hn'.mono hD₂) hn

/-- **The geometry of the sequence is trivial.** The value of a definable function `H` with values
in `U` for a separated tuple of members of the sequence depends on at most one index: there is a
position `j` such that the value does not change if an index at another position is increased by
one. -/
theorem IsConsecutive.exists_forall_ne_eq (he : IsConsecutive R e) {m : ℕ} {H : (Fin m → U) → U}
    (hH : L.DefinableOver (univ : Set U) H) :
    ∃ j D : ℕ, ∀ i : Fin m, (i : ℕ) ≠ j → ∀ x, Separated D x →
      Separated D (Function.update x i (x i + 1)) →
        H (fun l => e (Function.update x i (x i + 1) l)) = H fun l => e (x l) := by
  classical
  choose D' hD' using fun i => he.exists_slope hH i
  let D := (Finset.range (m + 1)).sup D'
  have hle (i : ℕ) (hi : i ≤ m) : D' i ≤ D := Finset.le_sup (Finset.mem_range.2 (by omega))
  let Flat : ℕ → Prop := fun i => ∀ x, Separated D x →
    H (fun l => e (shiftFrom i x l)) = H fun l => e (x l)
  let Slope : (U → U → Prop) → ℕ → Prop := fun Q i => ∀ x, Separated D x →
    Covers Q (H fun l => e (x l)) (H fun l => e (shiftFrom i x l))
  have hslope (i : ℕ) (hi : i ≤ m) : Flat i ∨ ∃ Q, IsDirection Q ∧ Slope Q i :=
    (hD' i).imp (fun h x hx => h x (hx.mono (hle i hi)))
      fun ⟨Q, hQ, h⟩ => ⟨Q, hQ, fun x hx => h x (hx.mono (hle i hi))⟩
  have hflat : Flat m := fun x _ => by
    refine congrArg H (funext fun l => ?_)
    have := l.isLt
    simp only [shiftFrom]
    rw [ite_eq_right (by omega)]
  -- a shift from position `i` on is a change at `i` and a shift from position `i + 1` on
  have hupd (i : Fin m) (hi : Flat i) (hi' : Flat (i + 1)) (x : Fin m → ℕ) (hx : Separated D x)
      (hx' : Separated D (Function.update x i (x i + 1))) :
      H (fun l => e (Function.update x i (x i + 1) l)) = H fun l => e (x l) := by
    rw [← hi x hx, shiftFrom_eq, hi' _ hx']
  by_cases hall : ∀ i, i ≤ m → Flat i
  · exact ⟨m, D, fun i _ => hupd i (hall i i.isLt.le) (hall (i + 1) i.isLt)⟩
  -- the last position for which the value changes
  obtain ⟨j, hj, hjm, hlast⟩ : ∃ j, ¬ Flat j ∧ j < m ∧ ∀ i, j < i → i ≤ m → Flat i := by
    have h₁ : ∃ k, k ≤ m ∧ ¬ Flat (m - k) := by
      push Not at hall
      obtain ⟨i, hi, hi'⟩ := hall
      exact ⟨m - i, by omega, by rwa [Nat.sub_sub_self hi]⟩
    refine ⟨m - Nat.find h₁, (Nat.find_spec h₁).2, ?_, fun i hi hi' => ?_⟩
    · have h₂ : Nat.find h₁ ≠ 0 := fun h₂ => by
        have h₃ := (Nat.find_spec h₁).2
        rw [h₂, Nat.sub_zero] at h₃
        exact h₃ hflat
      have := (Nat.find_spec h₁).1
      omega
    · have h₂ := Nat.find_min h₁ (m := m - i) (by omega)
      rw [Nat.sub_sub_self hi'] at h₂
      exact not_not.1 fun h₃ => h₂ ⟨by omega, h₃⟩
  obtain ⟨Q, hQ, hQj⟩ := (hslope j hjm.le).resolve_left hj
  -- the change of the index at position `j`
  have hupdj (x : Fin m → ℕ) (hx : Separated D x)
      (hx' : Separated D (Function.update x ⟨j, hjm⟩ (x ⟨j, hjm⟩ + 1))) :
      Covers Q (H fun l => e (x l))
        (H fun l => e (Function.update x ⟨j, hjm⟩ (x ⟨j, hjm⟩ + 1) l)) := by
    have h₁ := hQj x hx
    rwa [shiftFrom_eq ⟨j, hjm⟩, hlast (j + 1) (by omega) hjm _ hx'] at h₁
  -- the value changes in the same way for all earlier positions
  have hall' (k : ℕ) (hk : k ≤ j) : Slope Q (j - k) := by
    induction k with
    | zero => exact hQj
    | succ k ih =>
      have ih' := ih (by omega)
      obtain ⟨i, hi⟩ : ∃ i, i = j - (k + 1) := ⟨_, rfl⟩
      have him : i < m := by omega
      have hij : (⟨i, him⟩ : Fin m) ≠ ⟨j, hjm⟩ := fun h => by
        have := congrArg Fin.val h
        simp only at this
        omega
      rw [show j - k = i + 1 by omega] at ih'
      rw [← hi]
      -- the change of the index at position `i`, if the value does not change in the same way
      have hi₁ (x : Fin m → ℕ) (hx' : Separated D (Function.update x ⟨i, him⟩ (x ⟨i, him⟩ + 1))) :
          Covers Q (H fun l => e (Function.update x ⟨i, him⟩ (x ⟨i, him⟩ + 1) l))
            (H fun l => e (shiftFrom i x l)) := by
        rw [shiftFrom_eq ⟨i, him⟩]
        exact ih' _ hx'
      -- the relation whose truth value must be constant
      let S : Set ((Fin m → U) × (Fin m → U)) := {p |
        H (fun l => if l = ⟨i, him⟩ ∨ l = ⟨j, hjm⟩ then p.2 l else p.1 l) = H p.1}
      have hS : L.IsDefinableSetOver (univ : Set U) S := by
        refine .eq (hH.comp (.pi fun l => ?_)) (hH.comp .fst)
        by_cases hl : l = ⟨i, him⟩ ∨ l = ⟨j, hjm⟩
        · simp only [hl, ite_true]
          exact (DefinableOver.apply l).comp .snd
        · simp only [hl, ite_false]
          exact (DefinableOver.apply l).comp .fst
      obtain ⟨D₃, hD₃⟩ := he.exists_interleaved hS
      let G := 4 * (D + D₃ + 1)
      let h : ℕ → ℕ → U := fun a b => H fun l => e (perturbed G ⟨i, him⟩ ⟨j, hjm⟩ a b l)
      have hsep (a b : ℕ) (ha : a ≤ 3 * (D + D₃ + 1)) (hb : b ≤ 3 * (D + D₃ + 1)) :
          Separated D (perturbed G ⟨i, him⟩ ⟨j, hjm⟩ a b) :=
        separated_perturbed hij (by omega) (by omega)
      have hb (a b : ℕ) (ha : a ≤ 2 * (D + D₃ + 1)) (hb : b ≤ 2 * (D + D₃ + 1)) :
          Covers Q (h a b) (h a (b + 1)) := by
        have h₁ := hupdj _ (hsep a b (by omega) (by omega)) (by
          rw [update_perturbed_right hij]
          exact hsep _ _ (by omega) (by omega))
        rwa [update_perturbed_right hij] at h₁
      have ha (a b : ℕ) (ha : a ≤ 2 * (D + D₃ + 1)) (hb : b ≤ 2 * (D + D₃ + 1)) :
          Covers Q (h (a + 1) b) (H fun l => e (shiftFrom i
            (perturbed G ⟨i, him⟩ ⟨j, hjm⟩ a b) l)) := by
        have h₁ := hi₁ (perturbed G ⟨i, him⟩ ⟨j, hjm⟩ a b) (by
          rw [update_perturbed_left hij]
          exact hsep _ _ (by omega) (by omega))
        rwa [update_perturbed_left hij] at h₁
      -- a contradiction, if the two changes compensate
      have hcon (c : ℕ) (hc : c = 1 ∨ c = 2) (h₁ : ∀ a ≤ D₃, h a (c * a) = h 0 0) : False := by
        have hmem (b : ℕ) (hb : D₃ ≤ b) (hb' : b ≤ 2 * D₃ + 1) : ∃ x x', Interleaved D₃ x x' ∧
            ((fun l => e (x l), fun l => e (x' l)) ∈ S ↔ h D₃ b = h 0 0) := by
          refine ⟨perturbed G ⟨i, him⟩ ⟨j, hjm⟩ 0 0, fun l => (l + 1) * G +
            if l = ⟨j, hjm⟩ then b else D₃, ⟨fun l => ⟨?_, ?_⟩, fun l l' hl => ?_⟩, ?_⟩
          · have h₂ : ((l : ℕ) + 1) * G = l * G + G := by ring
            have := Nat.zero_le (l * G)
            simp only [perturbed]
            omega
          · simp only [perturbed]
            split_ifs <;> omega
          · have h₂ : ((l : ℕ) + 1) * G + G ≤ (l' + 1) * G := by
              have h₃ : ((l : ℕ) + 1) * G + G = (l + 1 + 1) * G := by ring
              rw [h₃]
              exact Nat.mul_le_mul_right _ (by have := Fin.lt_def.1 hl; omega)
            simp only [perturbed]
            split_ifs <;> omega
          · have h₂ : (fun l => if l = (⟨i, him⟩ : Fin m) ∨ l = ⟨j, hjm⟩ then
                e ((l + 1) * G + if l = ⟨j, hjm⟩ then b else D₃) else
                  e (perturbed G ⟨i, him⟩ ⟨j, hjm⟩ 0 0 l)) =
                fun l => e (perturbed G ⟨i, him⟩ ⟨j, hjm⟩ D₃ b l) := by
              funext l
              rcases eq_or_ne l ⟨i, him⟩ with rfl | hl
              · simp [perturbed, hij]
              · rcases eq_or_ne l ⟨j, hjm⟩ with rfl | hl'
                · simp [perturbed, hl]
                · simp [perturbed, hl, hl']
            change H _ = h 0 0 ↔ _
            rw [h₂]
        have h₂ : h D₃ (c * D₃) = h 0 0 := h₁ D₃ le_rfl
        have h₃ : h D₃ (c * D₃ + 1) ≠ h 0 0 := by
          intro h₃
          have h₄ := (hb D₃ (c * D₃) (by omega) (by rcases hc with rfl | rfl <;> omega)).1
          rw [h₂, h₃] at h₄
          exact hQ.irrefl _ h₄
        obtain ⟨x, x', hx, hx'⟩ := hmem (c * D₃) (by rcases hc with rfl | rfl <;> omega)
          (by rcases hc with rfl | rfl <;> omega)
        obtain ⟨y, y', hy, hy'⟩ := hmem (c * D₃ + 1) (by rcases hc with rfl | rfl <;> omega)
          (by rcases hc with rfl | rfl <;> omega)
        rcases hD₃ with h₄ | h₄
        · exact h₃ (hy'.1 (h₄ _ _ hy))
        · exact h₄ _ _ hx (hx'.2 h₂)
      rcases hslope i him.le with h₁ | ⟨Q', hQ', h₁⟩
      · refine (hcon 1 (.inl rfl) fun a ha' => ?_).elim
        rw [one_mul]
        induction a with
        | zero => rfl
        | succ a iha =>
          refine .trans ?_ (iha (by omega))
          have h₂ := ha a a (by omega) (by omega)
          rw [h₁ _ (hsep a a (by omega) (by omega))] at h₂
          exact hQ.unique_right (hb (a + 1) a (by omega) (by omega)) h₂
      · rcases hQ'.eq_or_eq_swap hQ with rfl | rfl
        · exact h₁
        · refine (hcon 2 (.inr rfl) fun a ha' => ?_).elim
          induction a with
          | zero => rfl
          | succ a iha =>
            refine .trans ?_ (iha (by omega))
            have h₂ := ha a (2 * a) (by omega) (by omega)
            have h₃ := h₁ _ (hsep a (2 * a) (by omega) (by omega))
            have h₄ := hQ.unique_right (hb (a + 1) (2 * a) (by omega) (by omega)) h₂
            rw [← h₄] at h₃
            exact hQ.unique_right (hb (a + 1) (2 * a + 1) (by omega) (by omega))
              ⟨h₃.1, fun c hc hc' => h₃.2 c hc' hc⟩
  refine ⟨j, D, fun i hij x hx hx' => ?_⟩
  rcases lt_or_gt_of_ne hij with h₁ | h₁
  · -- the positions before `j`
    have h₂ : Slope Q i := by
      have h₃ := hall' (j - i) (by omega)
      rwa [show j - (j - i) = i by omega] at h₃
    have h₃ : Slope Q (i + 1) := by
      have h₃ := hall' (j - (i + 1)) (by omega)
      rwa [show j - (j - (i + 1)) = i + 1 by omega] at h₃
    have h₄ := h₃ _ hx'
    rw [← shiftFrom_eq] at h₄
    exact hQ.unique_left h₄ (h₂ x hx)
  · exact hupd i (hlast i h₁ i.isLt.le) (hlast (i + 1) (by omega) i.isLt) x hx hx'

/-- A tuple of definable functions depends on at most as many indices as there are functions. So
some index has no influence if the number of variables is larger than the number of functions. -/
theorem IsConsecutive.exists_forall_eq_of_lt (he : IsConsecutive R e) {r k : ℕ} (hkr : k < r)
    {G : (Fin r → U) → Fin k → U} (hG : L.DefinableOver (univ : Set U) G) :
    ∃ (i : Fin r) (D : ℕ), ∀ x v, Separated D x → Separated D (Function.update x i v) → x i ≤ v →
      G (fun l => e (x l)) = G fun l => e (Function.update x i v l) := by
  choose j D hD using fun l => he.exists_forall_ne_eq (hH := (DefinableOver.apply l).comp hG)
  obtain ⟨i, hi⟩ : ∃ i : Fin r, ∀ l, (i : ℕ) ≠ j l := by
    by_contra! hcon
    choose f hf using hcon
    have h := Fintype.card_le_of_injective f fun i i' h => Fin.ext (by rw [hf i, hf i', h])
    rw [Fintype.card_fin, Fintype.card_fin] at h
    omega
  refine ⟨i, Finset.univ.sup D, fun x v hx hx' hv => funext fun l => ?_⟩
  have hl : D l ≤ Finset.univ.sup D := Finset.le_sup (Finset.mem_univ l)
  -- increase the index step by step
  have h (t : ℕ) (ht : x i + t ≤ v) :
      Separated (Finset.univ.sup D) (Function.update x i (x i + t)) ∧
        G (fun l => e (x l)) l = G (fun l => e (Function.update x i (x i + t) l)) l := by
    have hsep : Separated (Finset.univ.sup D) (Function.update x i (x i + t)) := by
      refine ⟨fun l => ?_, fun l l' hll' => ?_⟩
      · rcases eq_or_ne l i with rfl | h₁
        · rw [Function.update_self]
          have := hx.1 l
          omega
        · rw [Function.update_of_ne h₁]
          exact hx.1 l
      · rcases eq_or_ne l i with rfl | h₁
        · have h₂ := hx'.2 l l' hll'
          rw [Function.update_self, Function.update_of_ne hll'.ne'] at h₂
          rw [Function.update_self, Function.update_of_ne hll'.ne']
          omega
        · rcases eq_or_ne l' i with rfl | h₂
          · have h₃ := hx.2 l l' hll'
            rw [Function.update_self, Function.update_of_ne h₁]
            omega
          · rw [Function.update_of_ne h₁, Function.update_of_ne h₂]
            exact hx.2 l l' hll'
    refine ⟨hsep, ?_⟩
    induction t with
    | zero => rw [Nat.add_zero, Function.update_eq_self]
    | succ t ih =>
      have hsep' : Separated (Finset.univ.sup D) (Function.update x i (x i + t)) := by
        refine ⟨fun l => ?_, fun l l' hll' => ?_⟩
        · rcases eq_or_ne l i with rfl | h₁
          · rw [Function.update_self]
            have := hx.1 l
            omega
          · rw [Function.update_of_ne h₁]
            exact hx.1 l
        · have h₂ := hsep.2 l l' hll'
          rcases eq_or_ne l i with rfl | h₁
          · rw [Function.update_self, Function.update_of_ne hll'.ne'] at h₂ ⊢
            omega
          · rcases eq_or_ne l' i with rfl | h₃
            · have h₄ := hx.2 l l' hll'
              rw [Function.update_self, Function.update_of_ne h₁]
              omega
            · rw [Function.update_of_ne h₁, Function.update_of_ne h₃]
              exact hx.2 l l' hll'
      have h₁ := hD l i (hi l) (Function.update x i (x i + t)) (hsep'.mono hl) (by
        rw [Function.update_self, Function.update_idem]
        exact hsep.mono hl)
      rw [Function.update_self, Function.update_idem] at h₁
      exact (ih (by omega) hsep').trans h₁.symm
  obtain ⟨t, rfl⟩ : ∃ t, v = x i + t := ⟨v - x i, by omega⟩
  exact (h t le_rfl).2

/-- The map `g` depends on the index at position `i`: for separated tuples the values are different
whenever this index changes by a large number. -/
def DependsOn (e : ℕ → U) {m : ℕ} {X : Type*} (g : (Fin m → U) → X) (i : Fin m) : Prop :=
  ∃ D : ℕ, ∀ x v, Separated D x → Separated D (Function.update x i v) → x i + D ≤ v →
    g (fun l => e (x l)) ≠ g fun l => e (Function.update x i v l)

/-- For a definable map `g` and a position `i`, either the value of `g` for separated tuples does
not change if the index at position `i` changes by a large number, or `g` depends on this index. -/
theorem IsConsecutive.exists_eq_or_dependsOn (he : IsConsecutive R e) {m : ℕ} {X : Type w'}
    [PlotSpace L U X] [IsSort L U X] {g : (Fin m → U) → X}
    (hg : L.DefinableOver (univ : Set U) g) (i : Fin m) :
    (∃ D : ℕ, ∀ x v, Separated D x → Separated D (Function.update x i v) → x i + D ≤ v →
      g (fun l => e (x l)) = g fun l => e (Function.update x i v l)) ∨ DependsOn e g i := by
  have hS : L.IsDefinableSetOver (univ : Set U) {p : (Fin m → U) × (Fin m → U) |
      g p.1 = g fun l => if l = i then p.2 l else p.1 l} := by
    refine .eq_sort (hg.comp .fst) (hg.comp (.pi fun l => ?_))
    by_cases hl : l = i
    · simp only [hl, ite_true]
      exact (DefinableOver.apply i).comp .snd
    · simp only [hl, ite_false]
      exact (DefinableOver.apply l).comp .fst
  obtain ⟨D, hD⟩ := he.exists_interleaved hS
  have hred (x : Fin m → ℕ) (v : ℕ) (hx : Separated (2 * D) x)
      (hx' : Separated (2 * D) (Function.update x i v)) (hv : x i + 2 * D ≤ v) :
      ∃ x', Interleaved D x x' ∧ (fun l => if l = i then e (x' l) else e (x l)) =
        fun l => e (Function.update x i v l) := by
    obtain ⟨x', h₀, h₁⟩ : ∃ x' : Fin m → ℕ, x' i = v ∧ ∀ l, l ≠ i → x' l = x l + D :=
      ⟨fun l => if l = i then v else x l + D, ite_eq_left rfl, fun l hl => ite_eq_right hl⟩
    refine ⟨x', ⟨fun l => ?_, fun l l' hl => ?_⟩, funext fun l => ?_⟩
    · have := hx.1 l
      rcases eq_or_ne l i with rfl | h
      · omega
      · have := h₁ l h
        omega
    · rcases eq_or_ne l i with rfl | h
      · have h₂ := hx'.2 l l' hl
        rw [Function.update_self, Function.update_of_ne hl.ne'] at h₂
        omega
      · have := hx.2 l l' hl
        have := h₁ l h
        omega
    · rcases eq_or_ne l i with rfl | h
      · rw [ite_eq_left rfl, h₀, Function.update_self]
      · rw [ite_eq_right h, Function.update_of_ne h]
  refine hD.imp (fun h => ⟨2 * D, fun x v hx hx' hv => ?_⟩)
    fun h => ⟨2 * D, fun x v hx hx' hv => ?_⟩
  · obtain ⟨x', h₁, h₂⟩ := hred x v hx hx' hv
    have h₃ := h x x' h₁
    rw [mem_ofPred_eq, h₂] at h₃
    exact h₃
  · obtain ⟨x', h₁, h₂⟩ := hred x v hx hx' hv
    have h₃ := h x x' h₁
    rw [mem_ofPred_eq, h₂] at h₃
    exact h₃

end P0010
