module

public import Formalized.P0027.Sum

/-!
# P0027: powers, digits and cubes in the sense of a model

The numbers `z < B ^ n` stand for the functions from `{0, …, n - 1}` to `{0, …, B - 1}`: the
function of `z` is given by the digits of `z` in base `B`. Here `B` and `n` are elements of a model
`V` of Peano arithmetic. We write `pw B n` for the power in the sense of `V`, and `dig B z x` for
the digit with the number `x`.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0027

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {K : Submodel V} {k : ℕ}

/-! ### Powers -/

variable (V) in
theorem exists_pw : ∃ G : V → V → V, (DefFun fun v : Fin 2 → V ↦ G (v 0) (v 1)) ∧
    (∀ B, G B 0 = 1) ∧ ∀ B n, G B (n + 1) = G B n * B := by
  obtain ⟨G, hG, hG0, hGs⟩ := exists_rec (k := 1) (F := fun v : Fin 3 → V ↦ v 0 * v 2)
    (by show_definable) (z := fun _ ↦ 1) (by show_definable)
  exact ⟨fun B n ↦ G ![n, B], by show_definable [hG.comp], fun B ↦ hG0 ![B], fun B n ↦ hGs n ![B]⟩

/-- The power `B ^ n` in the sense of the model. -/
noncomputable def pw (B n : V) : V := (exists_pw V).choose B n

theorem defFun_pw : DefFun fun v : Fin 2 → V ↦ pw (v 0) (v 1) := (exists_pw V).choose_spec.1

@[definable_rule]
protected theorem FunOver.pw {f g : (Fin k → V) → V} (hf : FunOver K f) (hg : FunOver K g) :
    FunOver K fun v ↦ pw (f v) (g v) := .app₂ (f := fun x y ↦ P0027.pw x y) defFun_pw hf hg

@[simp] theorem pw_zero (B : V) : pw B 0 = 1 := (exists_pw V).choose_spec.2.1 B

theorem pw_succ (B n : V) : pw B (n + 1) = pw B n * B := (exists_pw V).choose_spec.2.2 B n

@[simp] theorem pw_one (B : V) : pw B 1 = B := by
  simpa using pw_succ B 0

theorem pw_pos {B : V} (hB : 0 < B) (n : V) : 0 < pw B n := by
  refine PredOver.ind (P := fun n ↦ 0 < pw B n) (by show_over) (by simp) (fun n ih ↦ ?_) n
  rw [pw_succ]
  exact mul_pos ih hB

theorem pw_add (B m n : V) : pw B (m + n) = pw B m * pw B n := by
  refine PredOver.ind (P := fun n ↦ pw B (m + n) = pw B m * pw B n) (by show_over) (by simp)
    (fun n ih ↦ ?_) n
  rw [← add_assoc, pw_succ, ih, pw_succ, mul_assoc]

theorem pw_natCast (B n : ℕ) : pw (B : V) (n : V) = ((B ^ n : ℕ) : V) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, pw_succ, ih]; push_cast; ring

theorem pw_mono {B : V} (hB : 0 < B) {m n : V} (h : m ≤ n) : pw B m ≤ pw B n := by
  obtain ⟨d, rfl⟩ := exists_add_of_le h
  rw [pw_add]
  exact le_mul_of_pos_right (pw_pos hB d)

theorem lt_pw {B : V} (hB : 1 < B) (n : V) : n < pw B n := by
  refine PredOver.ind (P := fun n ↦ n < pw B n) (by show_over) (by simp) (fun n ih ↦ ?_) n
  rw [pw_succ]
  calc n + 1 ≤ pw B n := lt_iff_succ_le.mp ih
    _ < pw B n * B := lt_mul_of_pos_of_one_lt_right ((zero_le (a := n)).trans_lt ih) hB

/-! ### Digits -/

/-- The digit of `z` in base `B` with the number `x`. -/
noncomputable def dig (B z x : V) : V := z / pw B x % B

@[definable_rule]
protected theorem FunOver.dig {f g h : (Fin k → V) → V} (hf : FunOver K f) (hg : FunOver K g)
    (hh : FunOver K h) : FunOver K fun v ↦ dig (f v) (g v) (h v) := by show_over [dig]

theorem dig_lt {B : V} (hB : 0 < B) (z x : V) : dig B z x < B := mod_lt _ hB

theorem dig_add_mul_of_lt {B : V} (hB : 0 < B) {n x : V} (hx : x < n) (z y : V) :
    dig B (z + pw B n * y) x = dig B z x := by
  obtain ⟨d, rfl⟩ := exists_add_of_le (lt_iff_succ_le.mp hx)
  rw [dig, dig, show z + pw B (x + 1 + d) * y = z + pw B x * (B * (pw B d * y)) by
    rw [pw_add, pw_succ]; ring, div_add_mul_self' _ _ (pw_pos hB x), mod_add_mul' _ _ hB]

theorem dig_add_mul_self {B : V} (hB : 0 < B) {n z y : V} (hz : z < pw B n) (hy : y < B) :
    dig B (z + pw B n * y) n = y := by
  rw [dig, div_add_mul_self' _ _ (pw_pos hB n), div_eq_zero_of_lt _ hz, zero_add,
    mod_eq_self_of_lt hy]

/-- Every definable function with values below `B` is given by the digits of a number. -/
theorem exists_dig {B : V} (hB : 0 < B) {f : V → V}
    (hf : FunOver ⊤ fun v : Fin 1 → V ↦ f (v 0)) (n : V) (h : ∀ i < n, f i < B) :
    ∃ z < pw B n, ∀ i < n, dig B z i = f i := by
  refine PredOver.ind (P := fun m ↦ m ≤ n → ∃ z < pw B m, ∀ i < m, dig B z i = f i) (by show_over)
    (fun _ ↦ ⟨0, by simp⟩) (fun m ih hm ↦ ?_) n le_rfl
  have hm' : m < n := succ_le_iff_lt.mp hm
  obtain ⟨z, hz, hzf⟩ := ih hm'.le
  refine ⟨z + pw B m * f m, ?_, fun i hi ↦ ?_⟩
  · rw [pw_succ]
    calc z + pw B m * f m < pw B m + pw B m * f m := by simpa using hz
      _ = pw B m * (f m + 1) := by ring
      _ ≤ pw B m * B := mul_le_mul_left (lt_iff_succ_le.mp (h m hm'))
  · rcases (lt_succ_iff_le.mp hi).lt_or_eq with hi | rfl
    · rw [dig_add_mul_of_lt hB hi, hzf i hi]
    · exact dig_add_mul_self hB hz (h i hm')

theorem exp_eq_pw (x : V) : Exp.exp x = pw 2 x := by
  refine PredOver.ind (P := fun x ↦ Exp.exp x = pw 2 x) (by show_over) (by simp) (fun x ih ↦ ?_) x
  rw [exp_succ, ih, pw_succ, mul_comm]

/-- The elements of a coded set are the positions of the digit `1` in base `2`. -/
theorem dig_two_eq (e x : V) : (x ∈ e → dig 2 e x = 1) ∧ (x ∉ e → dig 2 e x = 0) := by
  have h0 : 0 < pw 2 x := pw_pos (by simp) x
  have h2 : pw 2 (x + 1) = 2 * pw 2 x := by rw [pw_succ, mul_comm]
  constructor <;> intro h
  · obtain ⟨k, u, hu, rfl⟩ := mem_iff_mul_exp_add_exp_add.mp h
    rw [exp_eq_pw] at hu
    rw [dig, exp_eq_pw, exp_eq_pw, h2,
      show k * (2 * pw 2 x) + pw 2 x + u = (2 * k + 1) * pw 2 x + u by ring, div_mul_add _ _ hu]
    simp
  · obtain ⟨k, u, hu, rfl⟩ := not_mem_iff_mul_exp_add.mp h
    rw [exp_eq_pw] at hu
    rw [dig, exp_eq_pw, h2, show k * (2 * pw 2 x) + u = (2 * k) * pw 2 x + u by ring,
      div_mul_add _ _ hu]
    simp

theorem mem_iff_dig {e x : V} : x ∈ e ↔ dig 2 e x = 1 := by
  refine ⟨(dig_two_eq e x).1, fun h ↦ ?_⟩
  by_contra hx
  rw [(dig_two_eq e x).2 hx] at h
  simp at h

/-- A sum over all functions from `{0, …, n}` to `{0, …, B - 1}`. -/
theorem isum_pw_succ {F : V → RatIn V} {B n : V}
    (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0) := by show_over) :
    isum F (pw B (n + 1)) = isum (fun y ↦ isum (fun z ↦ F (z + pw B n * y)) (pw B n)) B := by
  rw [pw_succ, isum_mul_range hF]

theorem isum_two {F : V → RatIn V} (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0) := by show_over) :
    isum F 2 = F 0 + F 1 := by
  rw [← one_add_one_eq_two, isum_succ hF, isum_one hF]

/-! ### Averages -/

/-- The average of the numbers `F i` with `i < n`. -/
noncomputable def avg (n : V) (F : V → RatIn V) : RatIn V := isum F n / n

@[definable_rule]
protected theorem RatOver.avg {F : V → (Fin k → V) → RatIn V} {N : (Fin k → V) → V}
    (hF : RatOver K fun w : Fin (k + 1) → V ↦ F (w 0) (w ∘ Fin.succ)) (hN : FunOver K N) :
    RatOver K fun v ↦ avg (N v) (fun i ↦ F i v) := by show_over [avg]

section

variable {F G : V → RatIn V} {n : V}

theorem avg_congr (h : ∀ i < n, F i = G i) : avg n F = avg n G := by rw [avg, avg, isum_congr h]

theorem avg_add (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0) := by show_over)
    (hG : RatOver ⊤ fun v : Fin 1 → V ↦ G (v 0) := by show_over) :
    avg n (fun i ↦ F i + G i) = avg n F + avg n G := by
  rw [avg, isum_add hF hG, add_div]; rfl

theorem avg_mul_left (c : RatIn V) (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0) := by show_over) :
    avg n (fun i ↦ c * F i) = c * avg n F := by
  rw [avg, isum_mul_left c hF, mul_div_assoc]; rfl

theorem avg_const (hn : 0 < n) (c : RatIn V) : avg n (fun _ ↦ c) = c := by
  have : (n : RatIn V) ≠ 0 := by exact_mod_cast hn.ne'
  rw [avg, isum_const, mul_div_cancel_left₀ _ this]

theorem avg_le_avg (h : ∀ i < n, F i ≤ G i)
    (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0) := by show_over)
    (hG : RatOver ⊤ fun v : Fin 1 → V ↦ G (v 0) := by show_over) : avg n F ≤ avg n G :=
  div_le_div_of_nonneg_right (isum_le_isum h hF hG) (RatIn.of_nonneg n)

theorem avg_nonneg (h : ∀ i < n, 0 ≤ F i)
    (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0) := by show_over) : 0 ≤ avg n F :=
  div_nonneg (isum_nonneg h hF) (RatIn.of_nonneg n)

/-- The inequality of Cauchy and Schwarz for averages. -/
theorem sq_avg_mul_le (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0) := by show_over)
    (hG : RatOver ⊤ fun v : Fin 1 → V ↦ G (v 0) := by show_over) :
    avg n (fun i ↦ F i * G i) ^ 2 ≤ avg n (fun i ↦ F i ^ 2) * avg n (fun i ↦ G i ^ 2) := by
  rw [avg, avg, avg, div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (sq_isum_mul_le hF hG) (sq_nonneg _)

/-- An average over all functions from `{0, …, n}` to `{0, …, B - 1}`. -/
theorem avg_pw_succ {B : V} (hF : RatOver ⊤ fun v : Fin 1 → V ↦ F (v 0) := by show_over) :
    avg (pw B (n + 1)) F = avg B fun y ↦ avg (pw B n) fun z ↦ F (z + pw B n * y) := by
  simp only [avg, isum_pw_succ hF, div_eq_mul_inv]
  rw [isum_mul_right, pw_succ, RatIn.of_mul, mul_inv]
  ring

theorem avg_comm {F : V → V → RatIn V} {m : V}
    (hF : RatOver ⊤ fun v : Fin 2 → V ↦ F (v 0) (v 1) := by show_over) :
    avg m (fun i ↦ avg n fun j ↦ F i j) = avg n fun j ↦ avg m fun i ↦ F i j := by
  simp only [avg, div_eq_mul_inv]
  rw [isum_mul_right, isum_mul_right, isum_comm hF]
  ring

end

end P0027
