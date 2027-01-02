module

public import Formalized.P0025.Sentences.Fact
import Formalized.P0025.Dichotomy.Segment

/-!
# P0025: parameter-free induction

Let `M` be a model of `PA⁻` that satisfies induction for all bounded existential formulas without
parameters. We show that `M` satisfies the following form of induction with parameters
(`P0025.uniform_induction`). Let `φ(x, p)` be a bounded existential formula such that `φ(x, p)`
implies `φ(x + 1, p)` for all `x` and all `p`. If `φ(0, p)` is true for some `p`, then `φ(x, p)` is
true for this `p` and all `x`. (In induction with the parameter `p` the first condition would be
needed only for this `p`.) This is Theorem 5.4 in

* R. Kaye, *Diophantine induction*, Ann. Pure Appl. Logic 46 (1990), 1–40.

We first treat the case in which `φ(0, p)` is true for all `p` (`P0025.uniform_induction_aux`). A
pair `(x, p)` is coded by a number in such a way that the successor of the code of `(x, p)` is the
code of `(x + 1, p)`, or the code of a pair `(0, p')`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

namespace P0025

open Question

variable {M : Type u} [PAMinus M]

/-- The model `M` satisfies induction for all bounded existential formulas without parameters. -/
def FreeInduction (M : Type u) [PAMinus M] : Prop :=
  ∀ φ : Fml (Fin 1), φ.sg true → φ.Holds ![(0 : M)] →
    (∀ x : M, φ.Holds ![x] → φ.Holds ![x + 1]) → ∀ x : M, φ.Holds ![x]

theorem freeInduction_of_isModelIE₁Minus (h : @IsModelIE₁Minus M (lstr M)) : FreeInduction M := by
  intro φ hφ h0 hs x
  let _ := lstr M
  have hsnoc (y : M) : (Fin.snoc (Fin.elim0 : Fin 0 → M) y : Fin 1 → M) = ![y] := by
    funext i
    match i with
    | 0 => rfl
  have key := h.induction φ.toE₁ (Fml.isE₁_toE₁ hφ) Fin.elim0
  simp only [Fml.realize_toE₁ hφ] at key
  have h₁ := key ((hsnoc 0).symm ▸ h0) (fun y hy => by
    have h₂ : (Fin.snoc (Fin.elim0 : Fin 0 → M) (opSucc y) : Fin (0 + 1) → M) = ![y + 1] :=
      hsnoc _
    rw [h₂]
    exact hs y ((hsnoc y) ▸ hy)) x
  exact hsnoc x ▸ h₁

/-! ### Pairs -/

/-- The number `z` is the code of the pair `(x, y)`. Every number is the code of exactly one
pair. -/
def Pr (x y z : M) : Prop := y < x ∧ z = x * x + y ∨ x ≤ y ∧ z = y * y + y + x

theorem exists_pr (x y : M) : ∃ z, Pr x y z :=
  (lt_or_ge y x).elim (fun h => ⟨_, .inl ⟨h, rfl⟩⟩) fun h => ⟨_, .inr ⟨h, rfl⟩⟩

theorem Pr.le {x y z : M} (h : Pr x y z) : x ≤ z ∧ y ≤ z := by
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact ⟨(le_mul_self_of x).trans (le_add_right le_rfl), le_add_left le_rfl⟩
  · exact ⟨le_add_left le_rfl, (le_add_left le_rfl).trans (le_add_right le_rfl)⟩

/-- If `d² + b = d'² + b'` with `b ≤ 2 d` and `b' ≤ 2 d'`, then `d = d'` and `b = b'`. -/
theorem sq_add_unique {d b d' b' : M} (hb : b ≤ 2 * d) (hb' : b' ≤ 2 * d')
    (h : d * d + b = d' * d' + b') : d = d' ∧ b = b' := by
  have key : ∀ {d b d' b' : M}, b ≤ 2 * d → d < d' → d * d + b < d' * d' + b' := by
    intro d b d' b' hb hd
    calc d * d + b < d * d + b + 1 := lt_add_one_iff.2 le_rfl
      _ ≤ d * d + 2 * d + 1 := by gcongr
      _ = (d + 1) * (d + 1) := by ring
      _ ≤ d' * d' := mul_le_mul' (add_one_le_iff.2 hd) (add_one_le_iff.2 hd)
      _ ≤ d' * d' + b' := le_add_right le_rfl
  rcases lt_trichotomy d d' with hd | rfl | hd
  · exact absurd h (key hb hd).ne
  · exact ⟨rfl, add_left_cancel h⟩
  · exact absurd h (key hb' hd).ne'

theorem Pr.eq {x y x' y' z : M} (h : Pr x y z) (h' : Pr x' y' z) : x = x' ∧ y = y' := by
  have h2 : ∀ a : M, a ≤ 2 * a := fun a => by rw [two_mul]; exact le_add_right le_rfl
  rcases h with ⟨h, h₁⟩ | ⟨h, h₁⟩ <;> rcases h' with ⟨h', h₁'⟩ | ⟨h', h₁'⟩
  · exact sq_add_unique (h.le.trans (h2 _)) (h'.le.trans (h2 _)) (h₁.symm.trans h₁')
  · obtain ⟨rfl, h₂⟩ := sq_add_unique (h.le.trans (h2 _)) (d' := y') (b' := y' + x')
      (by rw [two_mul]; gcongr) (by rw [← h₁, h₁', add_assoc])
    exact absurd h (h₂ ▸ (le_add_right le_rfl)).not_gt
  · obtain ⟨rfl, h₂⟩ := sq_add_unique (d := y) (b := y + x) (d' := x') (b' := y')
      (by rw [two_mul]; gcongr) (h'.le.trans (h2 _)) (by rw [← h₁', h₁, add_assoc])
    exact absurd h' (h₂ ▸ (le_add_right le_rfl)).not_gt
  · obtain ⟨rfl, h₂⟩ := sq_add_unique (d := y) (b := y + x) (d' := y') (b' := y' + x')
      (by rw [two_mul]; gcongr) (by rw [two_mul]; gcongr) (by
        rw [← add_assoc, ← add_assoc, ← h₁, h₁'])
    exact ⟨add_left_cancel h₂, rfl⟩

/-- The formula that defines `P0025.Pr`. -/
noncomputable def prFml : Fml (Fin 3) :=
  (show Defn (Fin 3) fun _ _ v => Pr (v 0) (v 1) (v 2) by
    dsimp only [Pr]
    reify).fml

theorem holds_prFml (v : Fin 3 → M) : prFml.Holds v ↔ Pr (v 0) (v 1) (v 2) := Iff.rfl

theorem sg_prFml : prFml.sg true := rfl

/-- Every number is the code of a pair. -/
theorem exists_pr_eq (hM : FreeInduction M) (z : M) : ∃ x ≤ z, ∃ y ≤ z, Pr x y z := by
  let φ : Fml (Fin 1) := .bex (.var 0) (.bex (.var (some 0))
    (prFml.map ![some none, none, some (some 0)]))
  have hφ (z : M) : φ.Holds ![z] ↔ ∃ x ≤ z, ∃ y ≤ z, Pr x y z :=
    exists_congr fun x => and_congr Iff.rfl (exists_congr fun y => and_congr Iff.rfl
      ((prFml.holds_map _ _).trans Iff.rfl))
  have hs (z : M) (h : ∃ x ≤ z, ∃ y ≤ z, Pr x y z) : ∃ x ≤ z + 1, ∃ y ≤ z + 1, Pr x y (z + 1) := by
    obtain ⟨x, y, h⟩ : ∃ x y, Pr x y (z + 1) := by
      obtain ⟨x, _, y, _, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩ := h
      · rcases (add_one_le_iff.2 h).lt_or_eq with h' | rfl
        · exact ⟨x, y + 1, .inl ⟨h', add_assoc _ _ _⟩⟩
        · exact ⟨0, y + 1, .inr ⟨zero_le, by ring⟩⟩
      · rcases h.lt_or_eq with h' | rfl
        · exact ⟨x + 1, y, .inr ⟨add_one_le_iff.2 h', add_assoc _ _ _⟩⟩
        · exact ⟨x + 1, 0, .inl ⟨lt_of_lt_of_le one_pos (le_add_left le_rfl), by ring⟩⟩
    exact ⟨x, h.le.1, y, h.le.2, h⟩
  exact (hφ z).1 (hM φ (by simp [φ, Fml.sg, Fml.sg_map, sg_prFml])
    ((hφ 0).2 ⟨0, le_rfl, 0, le_rfl, .inr ⟨le_rfl, by simp⟩⟩)
    (fun z hz => (hφ _).2 (hs z ((hφ z).1 hz))) z)

/-! ### Uniform induction -/

/-- Uniform induction with a single parameter. The variables of the formula are `x` and `p`. -/
theorem uniform_induction_one (hM : FreeInduction M) {φ : Fml (Fin 2)} (hφ : φ.sg true)
    (h0 : ∀ p : M, φ.Holds ![0, p]) (hs : ∀ p x : M, φ.Holds ![x, p] → φ.Holds ![x + 1, p])
    (p x : M) : φ.Holds ![x, p] := by
  -- the code of `(x, p)` is `d² + x`, where `d ≥ x` is the code of a pair `(p, c)`
  let ψ : Fml (Fin 1) := .bex (.var 0) (.bex (.var (some 0)) (.bex (.var (some (some 0)))
    (.bex (.var (some (some (some 0)))) (.and
      (.eq (.var (some (some (some (some 0))))) (.add (.mul (.var (some (some (some none))))
        (.var (some (some (some none))))) (.var (some (some none)))))
      (.and (.le (.var (some (some none))) (.mul (.num 2) (.var (some (some (some none))))))
        (.and (prFml.map ![some none, none, some (some (some none))])
          (.or (.lt (.var (some (some (some none)))) (.var (some (some none))))
            (φ.map ![some (some none), some none]))))))))
  let Ψ (n : M) : Prop := ∃ d ≤ n, ∃ b ≤ n, ∃ a ≤ n, ∃ c ≤ n, n = d * d + b ∧ b ≤ 2 * d ∧
    Pr a c d ∧ (d < b ∨ φ.Holds ![b, a])
  have hψ (n : M) : ψ.Holds ![n] ↔ Ψ n := by
    refine exists_congr fun d => and_congr Iff.rfl (exists_congr fun b => and_congr Iff.rfl
      (exists_congr fun a => and_congr Iff.rfl (exists_congr fun c => and_congr Iff.rfl
        (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ (or_congr Iff.rfl ?_)))))))
    · change b ≤ ((2 : ℕ) : M) * d ↔ _
      rw [Nat.cast_ofNat]
    · exact (prFml.holds_map _ _).trans Iff.rfl
    · rw [Fml.holds_map]
      refine iff_of_eq (congrArg φ.Holds (funext fun i => ?_))
      match i with
      | 0 => rfl
      | 1 => rfl
  -- it is enough to give `d`, `b`, `a` and `c`, because the bounds are clear
  have hmk {n d b a c : M} (h₁ : n = d * d + b) (h₂ : b ≤ 2 * d) (h₃ : Pr a c d)
      (h₄ : d < b ∨ φ.Holds ![b, a]) : Ψ n := by
    have hd : d ≤ n := h₁ ▸ (le_mul_self_of d).trans (le_add_right le_rfl)
    exact ⟨d, hd, b, h₁ ▸ le_add_left le_rfl, a, h₃.le.1.trans hd, c, h₃.le.2.trans hd, h₁, h₂, h₃,
      h₄⟩
  have hψs (n : M) (h : Ψ n) : Ψ (n + 1) := by
    obtain ⟨d, _, b, _, a, _, c, _, rfl, h₂, h₃, h₄⟩ := h
    rcases h₂.lt_or_eq with h₂ | rfl
    · refine hmk (add_assoc _ _ _) (add_one_le_iff.2 h₂) h₃ ?_
      exact h₄.imp (fun h => h.trans (lt_add_one_iff.2 le_rfl)) fun h => hs a b h
    · obtain ⟨a', _, c', _, h₅⟩ := exists_pr_eq hM (d + 1)
      exact hmk (d := d + 1) (b := 0) (by ring) zero_le h₅ (.inr (h0 a'))
  have h₁ : ∀ n, Ψ n := fun n => (hψ n).1 (hM ψ
    (by simp [ψ, Fml.sg, Fml.sg_map, sg_prFml, hφ])
    ((hψ 0).2 (hmk (d := 0) (b := 0) (a := 0) (c := 0) (by simp) (by simp)
      (.inr ⟨le_rfl, by simp⟩) (.inr (h0 0))))
    (fun n hn => (hψ _).2 (hψs n ((hψ n).1 hn))) n)
  obtain ⟨d, hd⟩ := exists_pr p x
  have hxd : x ≤ 2 * d := hd.le.2.trans (by rw [two_mul]; exact le_add_right le_rfl)
  obtain ⟨d', _, b, _, a, _, c, _, h₂, h₃, h₄, h₅⟩ := h₁ (d * d + x)
  obtain ⟨rfl, rfl⟩ := sq_add_unique hxd h₃ h₂
  obtain ⟨rfl, -⟩ := hd.eq h₄
  exact h₅.resolve_left hd.le.2.not_gt

/-- Uniform induction with `k` parameters. The variable `none` of the formula is `x`. -/
theorem uniform_induction_fin (hM : FreeInduction M) : ∀ (k : ℕ) {φ : Fml (Option (Fin k))},
    φ.sg true → (∀ p : Fin k → M, φ.Holds (push 0 p)) →
    (∀ (p : Fin k → M) (x : M), φ.Holds (push x p) → φ.Holds (push (x + 1) p)) →
    ∀ (p : Fin k → M) (x : M), φ.Holds (push x p)
  | 0, φ, hφ, h0, hs, p, x => by
    have key (x y : M) (p : Fin 0 → M) : (φ.map fun _ => (0 : Fin 2)).Holds ![x, y] ↔
        φ.Holds (push x p) := by
      rw [Fml.holds_map]
      refine iff_of_eq (congrArg φ.Holds (funext fun o => ?_))
      match o with
      | none => rfl
      | some i => exact i.elim0
    exact (key x 0 p).1 (uniform_induction_one hM (by rw [Fml.sg_map]; exact hφ)
      (fun y => (key 0 y p).2 (h0 p)) (fun y x h => (key _ y p).2 (hs p x ((key x y p).1 h))) 0 x)
  | 1, φ, hφ, h0, hs, p, x => by
    have key (x : M) (p : Fin 1 → M) : (φ.map fun o => o.elim (0 : Fin 2) fun _ => 1).Holds
        ![x, p 0] ↔ φ.Holds (push x p) := by
      rw [Fml.holds_map]
      refine iff_of_eq (congrArg φ.Holds (funext fun o => ?_))
      match o with
      | none => rfl
      | some 0 => rfl
    exact (key x p).1 (uniform_induction_one hM (by rw [Fml.sg_map]; exact hφ)
      (fun y => (key 0 fun _ => y).2 (h0 _))
      (fun y x h => (key _ fun _ => y).2 (hs _ x ((key x fun _ => y).1 h))) (p 0) x)
  | k + 2, φ, hφ, h0, hs, p, x => by
    -- the first two parameters are replaced by the code of a pair
    let e : Option (Fin (k + 2)) → Option (Option (Option (Fin (k + 1)))) := fun o =>
      o.elim (some (some none)) (Fin.cases (some none)
        (Fin.cases none fun i => some (some (some i.succ))))
    let ψ : Fml (Option (Fin (k + 1))) := .bex (.var (some 0)) (.bex (.var (some (some 0)))
      (.and (prFml.map ![some none, none, some (some (some 0))]) (φ.map e)))
    have hψ (q : Fin (k + 1) → M) (x : M) : ψ.Holds (push x q) ↔ ∃ a ≤ q 0, ∃ b ≤ q 0,
        Pr a b (q 0) ∧ φ.Holds (push x (Fin.cons a (Fin.cons b (Fin.tail q)))) := by
      refine exists_congr fun a => and_congr Iff.rfl (exists_congr fun b => and_congr Iff.rfl
        (and_congr ((prFml.holds_map _ _).trans Iff.rfl) ?_))
      rw [Fml.holds_map]
      refine iff_of_eq (congrArg φ.Holds (funext fun o => ?_))
      cases o with
      | none => rfl
      | some i =>
        refine Fin.cases rfl (fun i => ?_) i
        exact Fin.cases rfl (fun i => rfl) i
    obtain ⟨c, hc⟩ := exists_pr (p 0) (p 1)
    have h₁ := uniform_induction_fin hM (k + 1) (φ := ψ)
      (by simp [ψ, Fml.sg, Fml.sg_map, sg_prFml, hφ])
      (fun q => by
        obtain ⟨a, ha, b, hb, hab⟩ := exists_pr_eq hM (q 0)
        exact (hψ q 0).2 ⟨a, ha, b, hb, hab, h0 _⟩)
      (fun q x h => by
        obtain ⟨a, ha, b, hb, hab, h⟩ := (hψ q x).1 h
        exact (hψ q (x + 1)).2 ⟨a, ha, b, hb, hab, hs _ x h⟩)
      (Fin.cons c (Fin.tail (Fin.tail p))) x
    obtain ⟨a, _, b, _, hab, h⟩ := (hψ _ x).1 h₁
    obtain ⟨rfl, rfl⟩ := hc.eq hab
    have h₂ : (Fin.cons (p 0) (Fin.cons (p 1) (Fin.tail (Fin.cons c (Fin.tail (Fin.tail p)) :
        Fin (k + 1) → M))) : Fin (k + 2) → M) = p := by
      funext i
      refine Fin.cases rfl (fun i => ?_) i
      exact Fin.cases rfl (fun i => rfl) i
    rwa [h₂] at h

/-- Uniform induction with finitely many parameters, if the formula is true at `0` for all
values of the parameters. -/
theorem uniform_induction_aux (hM : FreeInduction M) {β : Type} [Finite β] {φ : Fml (Option β)}
    (hφ : φ.sg true) (h0 : ∀ p : β → M, φ.Holds (push 0 p))
    (hs : ∀ (p : β → M) (x : M), φ.Holds (push x p) → φ.Holds (push (x + 1) p))
    (p : β → M) (x : M) : φ.Holds (push x p) := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin β
  have key (q : Fin k → M) (x : M) : (φ.map (Option.map e)).Holds (push x q) ↔
      φ.Holds (push x (q ∘ e)) := by
    rw [Fml.holds_map]
    refine iff_of_eq (congrArg φ.Holds (funext fun o => ?_))
    cases o <;> rfl
  have h := uniform_induction_fin hM k (φ := φ.map (Option.map e)) (by rw [Fml.sg_map]; exact hφ)
    (fun q => (key q 0).2 (h0 _)) (fun q x h => (key q _).2 (hs _ x ((key q x).1 h)))
    (p ∘ e.symm) x
  have h₁ := (key _ x).1 h
  rwa [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at h₁

/-- **Uniform induction.** Let `φ(x, p)` be a bounded existential formula such that `φ(x, p)`
implies `φ(x + 1, p)` for all `x` and all values of the parameters `p`. If `φ(0, p)` is true for
some `p`, then `φ(x, p)` is true for this `p` and all `x`. -/
theorem uniform_induction (hM : FreeInduction M) {β : Type} [Finite β] {φ : Fml (Option β)}
    (hφ : φ.sg true) (hs : ∀ (p : β → M) (x : M), φ.Holds (push x p) → φ.Holds (push (x + 1) p))
    {p : β → M} (h0 : φ.Holds (push 0 p)) (x : M) : φ.Holds (push x p) := by
  -- the witnesses for `φ(0, p)` are treated as further parameters
  let φ₀ : Fml β := .bex .zero φ
  have hφ₀ (p : β → M) : φ₀.Holds p ↔ φ.Holds (push 0 p) := by
    refine ⟨fun ⟨x, hx, h⟩ => ?_, fun h => ⟨0, le_rfl, h⟩⟩
    obtain rfl : x = 0 := nonpos_iff_eq_zero.1 hx
    exact h
  have hsg : φ₀.sg true := by simpa [φ₀, Fml.sg] using hφ
  let m := (φ₀.toEx true).matrix
  have hm (p : β → M) : φ.Holds (push 0 p) ↔ ∃ w : m.β → M, w ∘ m.e = p ∧ m.θ.Holds w :=
    (hφ₀ p).symm.trans (((φ₀.holds_toEx true hsg p).trans (iff_true_right rfl)).symm.trans
      ((φ₀.toEx true).holds_iff_matrix p))
  have _ : Finite m.β := (φ₀.toEx true).finite_matrix inferInstance
  let ψ : Fml (Option m.β) := .or (.not (m.θ.map some)) (φ.map (Option.map m.e))
  have hψ (w : m.β → M) (x : M) : ψ.Holds (push x w) ↔ ¬ m.θ.Holds w ∨
      φ.Holds (push x (w ∘ m.e)) := by
    refine or_congr (not_congr ((m.θ.holds_map _ _).trans Iff.rfl)) ?_
    rw [Fml.holds_map]
    refine iff_of_eq (congrArg φ.Holds (funext fun o => ?_))
    cases o <;> rfl
  obtain ⟨w, rfl, hw⟩ := (hm p).1 h0
  refine ((hψ w x).1 (uniform_induction_aux hM ?_ (fun w => (hψ w 0).2 ?_)
    (fun w x h => (hψ w _).2 (((hψ w x).1 h).imp id fun h => hs _ x h)) w x)).resolve_left
      (not_not.2 hw)
  · have h₁ : m.θ.qf := (φ₀.toEx true).qf_matrix (φ₀.ok_toEx true hsg)
    simp [ψ, Fml.sg, Fml.sg_map, Fml.sg_of_qf _ h₁, hφ]
  · by_cases h : m.θ.Holds w
    · exact .inr ((hm _).2 ⟨w, rfl, h⟩)
    · exact .inl h

end P0025
