module

public import Formalized.P0027.Fraction

/-!
# P0027: sums in the sense of a model

Let `V` be a model of Peano arithmetic, let `n : V`, and let `F` be a function that is definable
with parameters and has values in the rational numbers of `V`. Then `P0027.isum F n` is the sum of
all `F i` with `i < n` in the sense of `V`. The number `n` can be nonstandard.

All rules for finite sums are proved by induction in `V`. The hypothesis that a function is
definable is shown automatically in most cases, with the tactic `show_over`.

* `P0027.RatOver.isum`: a sum is a definable function of its parameters.
* `P0027.isum_comm`, `P0027.isum_mul_range`: sums over products.
* `P0027.sq_isum_mul_le`: the inequality of Cauchy and Schwarz.
* `P0027.exists_listing`: a definable set with at most `z` elements is listed by a sequence of
  length `z`.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0027

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {K : Submodel V} {k : ℕ}

/-! ### Definition -/

/-- The code of the sum of two rational numbers. -/
noncomputable def addCode (z w : V) : V :=
  ⟪π₁ z * (π₂ (π₂ w) + 1) + π₁ w * (π₂ (π₂ z) + 1),
    ⟪π₁ (π₂ z) * (π₂ (π₂ w) + 1) + π₁ (π₂ w) * (π₂ (π₂ z) + 1),
      π₂ (π₂ z) * π₂ (π₂ w) + π₂ (π₂ z) + π₂ (π₂ w)⟫⟫

theorem val_addCode (z w : V) : RatIn.val (addCode z w) = RatIn.val z + RatIn.val w :=
  RatIn.val_pair _ _ _

theorem defFun_addCode : DefFun fun v : Fin 2 → V ↦ addCode (v 0) (v 1) := by
  show_definable [addCode]

/-- The partial sums of a definable function form a definable function. -/
theorem exists_partialSum {F : V → (Fin k → V) → RatIn V}
    (hF : RatOver K fun w : Fin (k + 1) → V ↦ F (w 0) (w ∘ Fin.succ)) :
    ∃ T : V → (Fin k → V) → RatIn V, (RatOver K fun w : Fin (k + 1) → V ↦
      T (w 0) (w ∘ Fin.succ)) ∧ (∀ v, T 0 v = 0) ∧ ∀ i v, T (i + 1) v = T i v + F i v := by
  obtain ⟨f, ⟨p, hp, g, hg, hfg⟩, hf⟩ := hF
  obtain ⟨G, hG, hG0, hGs⟩ := exists_rec (k := k + 1) (F := fun u : Fin (k + 3) → V ↦
    addCode (u 0) (g (u 2 :> u 1 :> fun i ↦ u i.succ.succ.succ)))
    (by
      have h : DefFun fun u : Fin (k + 3) → V ↦ g (u 2 :> u 1 :> fun i ↦ u i.succ.succ.succ) := by
        refine hg.comp (F := fun u : Fin (k + 3) → V ↦ u 2 :> u 1 :> fun i ↦ u i.succ.succ.succ) ?_
        intro j
        cases j using Fin.cases with
        | zero => exact .proj 2
        | succ j =>
          cases j using Fin.cases with
          | zero => exact .proj 1
          | succ j => exact .proj _
      exact .app₂ defFun_addCode (.proj 0) h) (z := fun _ ↦ ⟪0, ⟪0, 0⟫⟫) (by show_definable)
  refine ⟨fun i v ↦ RatIn.val (G (i :> p :> v)), ?_, fun v ↦ ?_, fun i v ↦ ?_⟩
  · refine ⟨fun w ↦ G (w 0 :> p :> w ∘ Fin.succ), hG.over fun j ↦ ?_, fun _ ↦ rfl⟩
    cases j using Fin.cases with
    | zero => exact .proj 0
    | succ j =>
      cases j using Fin.cases with
      | zero => exact .const hp
      | succ j => exact .proj _
  · change RatIn.val (G (0 :> p :> v)) = 0
    rw [hG0, RatIn.val_pair]; rfl
  · change RatIn.val (G ((i + 1) :> p :> v)) = RatIn.val (G (i :> p :> v)) + F i v
    rw [hGs, val_addCode]
    congr 1
    exact ((hf (i :> v)).trans (congrArg _ (hfg (i :> v)))).symm

open Classical in
/-- The sum of all `F i` with `i < n` in the sense of the model. It is defined with the function of
the partial sums. If there is no such definable function, then the value is `0`. -/
noncomputable def isum (F : V → RatIn V) (n : V) : RatIn V :=
  if h : ∃ T : V → RatIn V, (RatOver ⊤ fun v : Fin 1 → V ↦ T (v 0)) ∧ T 0 = 0 ∧
    ∀ i < n, T (i + 1) = T i + F i then h.choose n else 0

theorem isum_eq {F : V → RatIn V} {n : V} {T : V → RatIn V}
    (hT : RatOver ⊤ fun v : Fin 1 → V ↦ T (v 0)) (h0 : T 0 = 0)
    (hs : ∀ i < n, T (i + 1) = T i + F i) : isum F n = T n := by
  have h : ∃ T : V → RatIn V, (RatOver ⊤ fun v : Fin 1 → V ↦ T (v 0)) ∧ T 0 = 0 ∧
    ∀ i < n, T (i + 1) = T i + F i := ⟨T, hT, h0, hs⟩
  rw [isum, dite_eq_left h]
  obtain ⟨hT', h0', hs'⟩ := h.choose_spec
  generalize h.choose = T' at hT' h0' hs' ⊢
  suffices ∀ i, i ≤ n → T' i = T i from this n le_rfl
  refine PredOver.ind (P := fun i ↦ i ≤ n → T' i = T i) (by show_over)
    (fun _ ↦ h0'.trans h0.symm) fun i ih hi ↦ ?_
  have hi' : i < n := succ_le_iff_lt.mp hi
  rw [hs' i hi', hs i hi', ih hi'.le]

/-- A sum depends only on the values of the function. -/
theorem isum_congr {F G : V → RatIn V} {n : V} (h : ∀ i < n, F i = G i) : isum F n = isum G n := by
  have key : (∃ T : V → RatIn V, (RatOver ⊤ fun v : Fin 1 → V ↦ T (v 0)) ∧ T 0 = 0 ∧
      ∀ i < n, T (i + 1) = T i + F i) ↔ ∃ T : V → RatIn V,
        (RatOver ⊤ fun v : Fin 1 → V ↦ T (v 0)) ∧ T 0 = 0 ∧ ∀ i < n, T (i + 1) = T i + G i :=
    exists_congr fun T ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall₂_congr fun i hi ↦ by rw [h i hi]
  by_cases hF : ∃ T : V → RatIn V, (RatOver ⊤ fun v : Fin 1 → V ↦ T (v 0)) ∧ T 0 = 0 ∧
      ∀ i < n, T (i + 1) = T i + F i
  · obtain ⟨T, hT, h0, hs⟩ := hF
    rw [isum_eq hT h0 hs, isum_eq hT h0 fun i hi ↦ by rw [hs i hi, h i hi]]
  · rw [isum, isum, dite_eq_right hF, dite_eq_right fun h' ↦ hF (key.mpr h')]

/-- Sums are definable functions of their parameters. -/
@[definable_rule]
protected theorem RatOver.isum {F : V → (Fin k → V) → RatIn V} {N : (Fin k → V) → V}
    (hF : RatOver K fun w : Fin (k + 1) → V ↦ F (w 0) (w ∘ Fin.succ)) (hN : FunOver K N) :
    RatOver K fun v ↦ isum (fun i ↦ F i v) (N v) := by
  obtain ⟨T, hT, h0, hs⟩ := exists_partialSum hF
  have h : RatOver K fun v ↦ T (N v) v := by
    refine (hT.comp (G := fun v ↦ N v :> v) fun j ↦ ?_).congr fun v ↦ rfl
    cases j using Fin.cases with
    | zero => exact hN
    | succ j => exact .proj j
  refine h.congr fun v ↦ (isum_eq (T := fun i ↦ T i v) ?_ (h0 v) fun i _ ↦ hs i v).symm
  refine ((hT.mono le_top).comp (G := fun u : Fin 1 → V ↦ u 0 :> v) fun j ↦ ?_).congr fun u ↦ rfl
  cases j using Fin.cases with
  | zero => exact .proj 0
  | succ j => exact .const (Submodel.mem_top _)

/-! ### Rules for sums -/

variable {F G : V → RatIn V} {n m : V}

@[simp] theorem isum_zero : isum F 0 = 0 := by
  rw [isum]
  split_ifs with h
  exacts [h.choose_spec.2.1, rfl]

theorem isum_succ (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0) := by show_over) :
    isum F (n + 1) = isum F n + F n := by
  obtain ⟨T, hT, h0, hs⟩ := exists_partialSum (k := 0) (F := fun i _ ↦ F i) hF
  have hT' : RatOver ⊤ fun v : Fin 1 → V ↦ T (v 0) ![] :=
    hT.congr fun v ↦ congrArg _ (Subsingleton.elim _ _)
  rw [isum_eq (n := n + 1) (T := fun i ↦ T i ![]) hT' (h0 _) fun i _ ↦ hs i _,
    isum_eq (n := n) (T := fun i ↦ T i ![]) hT' (h0 _) fun i _ ↦ hs i _, hs]

@[simp] theorem isum_one (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0) := by show_over) :
    isum F 1 = F 0 := by
  have := isum_succ (n := 0) hF
  simpa using this

theorem isum_add (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0) := by show_over)
    (hG : RatOver ⊤ fun v : Fin 1 → V ↦ G (v 0) := by show_over) :
    isum (fun i ↦ F i + G i) n = isum F n + isum G n := by
  refine PredOver.ind (P := fun n ↦ isum (fun i ↦ F i + G i) n = isum F n + isum G n)
    (by show_over) (by simp) (fun n ih ↦ ?_) n
  rw [isum_succ, isum_succ hF, isum_succ hG, ih]
  ring

theorem isum_mul_left (c : RatIn V)
    (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0) := by show_over) :
    isum (fun i ↦ c * F i) n = c * isum F n := by
  have hc := RatOver.const (k := 1) c
  refine PredOver.ind (P := fun n ↦ isum (fun i ↦ c * F i) n = c * isum F n) (by show_over)
    (by simp) (fun n ih ↦ ?_) n
  rw [isum_succ, isum_succ hF, ih, mul_add]

theorem isum_mul_right (c : RatIn V)
    (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0) := by show_over) :
    isum (fun i ↦ F i * c) n = isum F n * c := by
  rw [mul_comm, ← isum_mul_left c hF]
  exact isum_congr fun i _ ↦ mul_comm _ _

theorem isum_neg (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0) := by show_over) :
    isum (fun i ↦ -F i) n = -isum F n := by
  rw [← neg_one_mul, ← isum_mul_left _ hF]
  exact isum_congr fun i _ ↦ (neg_one_mul _).symm

theorem isum_sub (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0) := by show_over)
    (hG : RatOver ⊤ fun v : Fin 1 → V ↦ G (v 0) := by show_over) :
    isum (fun i ↦ F i - G i) n = isum F n - isum G n := by
  rw [sub_eq_add_neg, ← isum_neg hG, ← isum_add hF (by show_over)]
  exact isum_congr fun i _ ↦ sub_eq_add_neg _ _

theorem isum_const (c : RatIn V) : isum (fun _ ↦ c) n = n * c := by
  refine PredOver.ind (P := fun n ↦ isum (fun _ ↦ c) n = n * c) (by show_over) (by simp)
    (fun n ih ↦ ?_) n
  rw [isum_succ, ih, RatIn.of_add, RatIn.of_one]
  ring

theorem isum_eq_zero (h : ∀ i < n, F i = 0) : isum F n = 0 := by
  rw [isum_congr h, isum_const, mul_zero]

theorem isum_le_isum (h : ∀ i < n, F i ≤ G i)
    (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0) := by show_over)
    (hG : RatOver ⊤ fun v : Fin 1 → V ↦ G (v 0) := by show_over) : isum F n ≤ isum G n := by
  refine PredOver.ind (P := fun m ↦ m ≤ n → isum F m ≤ isum G m) (by show_over) (by simp)
    (fun m ih hm ↦ ?_) n le_rfl
  have hm' : m < n := succ_le_iff_lt.mp hm
  rw [isum_succ hF, isum_succ hG]
  exact add_le_add (ih hm'.le) (h m hm')

theorem isum_nonneg (h : ∀ i < n, 0 ≤ F i)
    (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0) := by show_over) : 0 ≤ isum F n := by
  rw [← mul_zero (n : RatIn V), ← isum_const]
  exact isum_le_isum h

theorem isum_add_range (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0) := by show_over) :
    isum F (n + m) = isum F n + isum (fun i ↦ F (n + i)) m := by
  refine PredOver.ind (P := fun m ↦ isum F (n + m) = isum F n + isum (fun i ↦ F (n + i)) m)
    (by show_over) (by simp) (fun m ih ↦ ?_) m
  rw [← add_assoc, isum_succ hF, ih, isum_succ, add_assoc]

/-- One summand is not larger than the sum. -/
theorem le_isum (h : ∀ i < n, 0 ≤ F i) {a : V} (ha : a < n)
    (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0) := by show_over) : F a ≤ isum F n := by
  obtain ⟨d, rfl⟩ := exists_add_of_le (lt_iff_succ_le.mp ha)
  rw [isum_add_range hF, isum_succ hF]
  have h₁ : 0 ≤ isum F a := isum_nonneg fun i hi ↦ h i (hi.trans ha)
  have h₂ : 0 ≤ isum (fun i ↦ F (a + 1 + i)) d :=
    isum_nonneg fun i hi ↦ h _ (by simpa using hi)
  linarith

/-- Two sums can be interchanged. -/
theorem isum_comm {F : V → V → RatIn V}
    (hF : RatOver ⊤ fun v : Fin 2 → V ↦ F (v 0) (v 1) := by show_over) :
    isum (fun i ↦ isum (fun j ↦ F i j) n) m = isum (fun j ↦ isum (fun i ↦ F i j) m) n := by
  refine PredOver.ind (P := fun m ↦ isum (fun i ↦ isum (fun j ↦ F i j) n) m =
    isum (fun j ↦ isum (fun i ↦ F i j) m) n) (by show_over) ?_ (fun m ih ↦ ?_) m
  · simp only [isum_zero]
    exact (isum_eq_zero fun _ _ ↦ rfl).symm
  · rw [isum_succ, ih, ← isum_add]
    exact isum_congr fun j _ ↦ (isum_succ).symm

/-- A sum over a product. -/
theorem isum_mul_range (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0) := by show_over) :
    isum F (n * m) = isum (fun j ↦ isum (fun i ↦ F (i + n * j)) n) m := by
  refine PredOver.ind (P := fun m ↦ isum F (n * m) =
    isum (fun j ↦ isum (fun i ↦ F (i + n * j)) n) m) (by show_over) (by simp) (fun m ih ↦ ?_) m
  rw [mul_add, _root_.mul_one, isum_add_range hF, ih, isum_succ]
  congr 1
  exact isum_congr fun i _ ↦ by rw [add_comm]

theorem isum_ite_eq {a : V} (c : RatIn V) (ha : a < n) :
    isum (fun i ↦ if i = a then c else 0) n = c := by
  obtain ⟨d, rfl⟩ := exists_add_of_le (lt_iff_succ_le.mp ha)
  rw [isum_add_range, isum_succ, isum_eq_zero (n := a), isum_eq_zero (n := d)]
  · simp
  · exact fun i _ ↦ ite_eq_right (by
      rw [add_assoc]; exact fun h ↦ by simp at h)
  · exact fun i hi ↦ ite_eq_right hi.ne

/-- **The inequality of Cauchy and Schwarz.** -/
theorem sq_isum_mul_le (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0) := by show_over)
    (hG : RatOver ⊤ fun v : Fin 1 → V ↦ G (v 0) := by show_over) :
    isum (fun i ↦ F i * G i) n ^ 2 ≤ isum (fun i ↦ F i ^ 2) n * isum (fun i ↦ G i ^ 2) n := by
  set A := isum (fun i ↦ F i ^ 2) n with hA
  set B := isum (fun i ↦ F i * G i) n with hB
  set C := isum (fun i ↦ G i ^ 2) n with hC
  have hA0 : 0 ≤ A := isum_nonneg fun i _ ↦ sq_nonneg _
  have hC0 : 0 ≤ C := isum_nonneg fun i _ ↦ sq_nonneg _
  have key (s t : RatIn V) : 0 ≤ s ^ 2 * A - 2 * s * t * B + t ^ 2 * C := by
    have h : isum (fun i ↦ (s * F i - t * G i) ^ 2) n = s ^ 2 * A - 2 * s * t * B + t ^ 2 * C := by
      rw [hA, hB, hC, ← isum_mul_left (s ^ 2), ← isum_mul_left (2 * s * t),
        ← isum_mul_left (t ^ 2), ← isum_sub, ← isum_add]
      exact isum_congr fun i _ ↦ by ring
    rw [← h]
    exact isum_nonneg fun i _ ↦ sq_nonneg _
  rcases hC0.eq_or_lt with h | h
  · -- if `C = 0`, then `B = 0`
    have hB0 : B = 0 := by
      by_contra hne
      have h₁ := key 1 ((A + 1) / B)
      have h₂ : 1 ^ 2 * A - 2 * 1 * ((A + 1) / B) * B + ((A + 1) / B) ^ 2 * 0 = -A - 2 := by
        field_simp
        ring
      rw [← h, h₂] at h₁
      linarith
    rw [hB0, ← h]
    simp
  · have h₁ := key C B
    nlinarith

/-- If a sum is small, then one summand is small. -/
theorem exists_lt_of_isum_lt {c : RatIn V} (h : isum F n < n * c)
    (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0) := by show_over) : ∃ i < n, F i < c := by
  by_contra! hcon
  rw [← isum_const] at h
  exact (isum_le_isum hcon).not_gt h

/-- If a definable set has at most `z` elements below `n`, then these are among the first `z`
entries of a sequence. -/
theorem exists_listing {P : V → Prop} [DecidablePred P] {z : V}
    (hP : PredOver ⊤ fun v : Fin 1 → V ↦ P (v 0))
    (hz : isum (fun x ↦ if P x then 1 else 0) n ≤ (z : RatIn V)) :
    ∃ s : V, ∀ x < n, P x → ∃ t < z, znth s t = x := by
  have key : ∃ s : V, Seq s ∧ ((lh s : V) : RatIn V) = isum (fun x ↦ if P x then 1 else 0) n ∧
      ∀ x < n, P x → ∃ t < lh s, znth s t = x := by
    refine PredOver.ind (P := fun n ↦ ∃ s : V, Seq s ∧
      ((lh s : V) : RatIn V) = isum (fun x ↦ if P x then 1 else 0) n ∧
        ∀ x < n, P x → ∃ t < lh s, znth s t = x) (by show_over) ⟨∅, by simp⟩ ?_ n
    rintro n ⟨s, hs, hl, h⟩
    rw [isum_succ, ← hl]
    by_cases hn : P n
    · refine ⟨s ⁀' n, hs.seqCons _, by simp [hs, hn], fun x hx hxP ↦ ?_⟩
      rw [hs.lh_seqCons]
      rcases (lt_succ_iff_le.mp hx).lt_or_eq with hx | rfl
      · obtain ⟨t, ht, htx⟩ := h x hx hxP
        exact ⟨t, ht.trans (by simp), by rw [znth_seqCons_of_lt hs ht, htx]⟩
      · exact ⟨lh s, by simp, znth_seqCons_lh hs⟩
    · refine ⟨s, hs, by simp [hn], fun x hx hxP ↦ ?_⟩
      rcases (lt_succ_iff_le.mp hx).lt_or_eq with hx | rfl
      exacts [h x hx hxP, absurd hxP hn]
  obtain ⟨s, -, hl, h⟩ := key
  have hz' : lh s ≤ z := by rw [← hl] at hz; exact_mod_cast hz
  exact ⟨s, fun x hx hxP ↦ (h x hx hxP).imp fun t ht ↦ ⟨ht.1.trans_le hz', ht.2⟩⟩

end P0027
