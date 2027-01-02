module

public import Formalized.P0160.MainEstimate.HeightFn
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Functions of the absolute value that are given by tuples

Let `T` be a subfield of `L`. We consider functions of absolute values `v` of `L` of the form
`log (max |c i|) - log (max |c' j|)` for two tuples `c` and `c'` of elements of `T`, not all zero
(`P0160.IsTupleFn`). They are closed under sums, differences and maxima, and under the
multiplication by rational numbers if `T` is algebraically closed.
-/

@[expose] public section

open P0102

universe w

namespace P0160

/-! ### Finite suprema -/

section Suprema

variable {α β : Type*} [Finite α] [Finite β]

theorem le_iSup_of_finite (f : α → ℝ) (i : α) : f i ≤ ⨆ i, f i :=
  le_ciSup (Set.finite_range f).bddAbove i

theorem iSup_prod_eq {f : α × β → ℝ} (hf : ∀ p, 0 ≤ f p) : ⨆ p, f p = ⨆ a, ⨆ b, f (a, b) := by
  refine le_antisymm (Real.iSup_le (fun p => ?_) (Real.iSup_nonneg fun a => Real.iSup_nonneg
    fun b => hf _)) (Real.iSup_le (fun a => Real.iSup_le (fun b => le_iSup_of_finite f (a, b))
      (Real.iSup_nonneg hf)) (Real.iSup_nonneg hf))
  exact (le_iSup_of_finite (fun b => f (p.1, b)) p.2).trans
    (le_iSup_of_finite (fun a => ⨆ b, f (a, b)) p.1)

theorem iSup_sum_eq {f : α ⊕ β → ℝ} (hf : ∀ p, 0 ≤ f p) :
    ⨆ p, f p = max (⨆ a, f (.inl a)) (⨆ b, f (.inr b)) := by
  refine le_antisymm (Real.iSup_le (fun p => ?_) ((Real.iSup_nonneg fun a => hf _).trans
    (le_max_left _ _))) (max_le ?_ ?_)
  · rcases p with a | b
    · exact (le_iSup_of_finite (fun a => f (.inl a)) a).trans (le_max_left _ _)
    · exact (le_iSup_of_finite (fun b => f (.inr b)) b).trans (le_max_right _ _)
  · exact Real.iSup_le (fun a => le_iSup_of_finite f _) (Real.iSup_nonneg hf)
  · exact Real.iSup_le (fun a => le_iSup_of_finite f _) (Real.iSup_nonneg hf)

theorem iSup_mul_iSup {f : α → ℝ} {g : β → ℝ} (hf : ∀ a, 0 ≤ f a) (hg : ∀ b, 0 ≤ g b) :
    (⨆ a, f a) * ⨆ b, g b = ⨆ p : α × β, f p.1 * g p.2 := by
  rw [iSup_prod_eq fun p => mul_nonneg (hf _) (hg _), Real.iSup_mul_of_nonneg
    (Real.iSup_nonneg hg)]
  exact iSup_congr fun a => Real.mul_iSup_of_nonneg (hf a) _

/-- A product of suprema is the supremum over all choices. -/
theorem prod_iSup_eq {J : Type*} [Fintype J] [Nonempty α] {g : J → α → ℝ} (hg : ∀ j a, 0 ≤ g j a) :
    ∏ j, ⨆ a, g j a = ⨆ q : J → α, ∏ j, g j (q j) := by
  refine le_antisymm ?_ (ciSup_le fun q => Finset.prod_le_prod₀ (fun j _ => hg j _) fun j _ =>
    le_iSup_of_finite (g j) (q j))
  choose q hq using fun j => exists_eq_ciSup_of_finite (f := g j)
  rw [← Finset.prod_congr rfl fun j _ => hq j]
  exact le_iSup_of_finite (fun q : J → α => ∏ j, g j (q j)) q

end Suprema

section Tuple

variable {L : Type*} [Field L]

/-- The largest absolute value of a tuple different from `0` is positive. -/
theorem iSup_abv_pos (v : AbsoluteValue L ℝ) {α : Type*} [Finite α] {c : α → L} (hc : c ≠ 0) :
    0 < ⨆ i, v (c i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  exact (v.pos hi).trans_le (le_iSup_of_finite (fun i => v (c i)) i)

/-- The tuple of all products of elements of two tuples. -/
def tupleMul {α β : Type*} (c : α → L) (d : β → L) : α × β → L := fun p => c p.1 * d p.2

theorem tupleMul_ne_zero {α β : Type*} {c : α → L} {d : β → L} (hc : c ≠ 0) (hd : d ≠ 0) :
    tupleMul c d ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hd
  exact Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩

theorem iSup_tupleMul (v : AbsoluteValue L ℝ) {α β : Type*} [Finite α] [Finite β] (c : α → L)
    (d : β → L) : ⨆ p, v (tupleMul c d p) = (⨆ i, v (c i)) * ⨆ j, v (d j) := by
  rw [iSup_mul_iSup (fun _ => v.nonneg _) fun _ => v.nonneg _]
  exact iSup_congr fun p => map_mul v _ _

theorem log_iSup_tupleMul (v : AbsoluteValue L ℝ) {α β : Type*} [Finite α] [Finite β] {c : α → L}
    {d : β → L} (hc : c ≠ 0) (hd : d ≠ 0) :
    Real.log (⨆ p, v (tupleMul c d p)) = Real.log (⨆ i, v (c i)) + Real.log (⨆ j, v (d j)) := by
  rw [iSup_tupleMul, Real.log_mul (iSup_abv_pos v hc).ne' (iSup_abv_pos v hd).ne']

/-- Functions of the absolute value that are given by two tuples over a subfield. -/
def IsTupleFn (T : Subfield L) (f : (L → ℝ) → ℝ) : Prop :=
  ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (c : α → L) (c' : β → L), c ≠ 0 ∧ c' ≠ 0 ∧
    (∀ i, c i ∈ T) ∧ (∀ i, c' i ∈ T) ∧
      ∀ v : AbsoluteValue L ℝ, f v = Real.log (⨆ i, v (c i)) - Real.log (⨆ i, v (c' i))

namespace IsTupleFn

variable {T T' : Subfield L} {f g : (L → ℝ) → ℝ}

theorem mono (h : T ≤ T') (hf : IsTupleFn T f) : IsTupleFn T' f := by
  obtain ⟨α, β, _, _, c, c', h1, h2, h3, h4, h5⟩ := hf
  exact ⟨α, β, inferInstance, inferInstance, c, c', h1, h2, fun i => h (h3 i),
    fun i => h (h4 i), h5⟩

theorem congr (hf : IsTupleFn T f) (h : ∀ v : AbsoluteValue L ℝ, g v = f v) : IsTupleFn T g := by
  obtain ⟨α, β, _, _, c, c', h1, h2, h3, h4, h5⟩ := hf
  exact ⟨α, β, inferInstance, inferInstance, c, c', h1, h2, h3, h4, fun v => (h v).trans (h5 v)⟩

/-- The logarithm of the largest absolute value of a tuple. -/
theorem log_iSup {α : Type} [Finite α] {c : α → L} (hc : c ≠ 0) (hcT : ∀ i, c i ∈ T) :
    IsTupleFn T fun v => Real.log (⨆ i, v (c i)) := by
  have := Fintype.ofFinite α
  refine ⟨α, Unit, inferInstance, inferInstance, c, fun _ => 1, hc, ?_, hcT, fun _ => one_mem T,
    fun v => by simp⟩
  exact Function.ne_iff.2 ⟨(), one_ne_zero⟩

theorem log {c : L} (hc : c ≠ 0) (hcT : c ∈ T) : IsTupleFn T fun v => Real.log (v c) := by
  refine (log_iSup (α := Unit) (c := fun _ => c) (Function.ne_iff.2 ⟨(), hc⟩) fun _ => hcT).congr
    fun v => by simp

theorem zero : IsTupleFn T fun _ => 0 :=
  (log one_ne_zero (one_mem T)).congr fun v => by simp

theorem neg (hf : IsTupleFn T f) : IsTupleFn T fun v => -f v := by
  obtain ⟨α, β, _, _, c, c', h1, h2, h3, h4, h5⟩ := hf
  exact ⟨β, α, inferInstance, inferInstance, c', c, h2, h1, h4, h3, fun v => by
    beta_reduce
    rw [h5]
    ring⟩

theorem add (hf : IsTupleFn T f) (hg : IsTupleFn T g) : IsTupleFn T fun v => f v + g v := by
  obtain ⟨α, β, _, _, c, c', h1, h2, h3, h4, h5⟩ := hf
  obtain ⟨α', β', _, _, d, d', k1, k2, k3, k4, k5⟩ := hg
  refine ⟨α × α', β × β', inferInstance, inferInstance, tupleMul c d, tupleMul c' d',
    tupleMul_ne_zero h1 k1, tupleMul_ne_zero h2 k2, fun p => mul_mem (h3 _) (k3 _),
    fun p => mul_mem (h4 _) (k4 _), fun v => ?_⟩
  beta_reduce
  rw [h5, k5, log_iSup_tupleMul v h1 k1, log_iSup_tupleMul v h2 k2]
  ring

theorem sub (hf : IsTupleFn T f) (hg : IsTupleFn T g) : IsTupleFn T fun v => f v - g v := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem sum {J : Type*} (s : Finset J) {F : J → (L → ℝ) → ℝ} (hF : ∀ j ∈ s, IsTupleFn T (F j)) :
    IsTupleFn T fun v => ∑ j ∈ s, F j v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hF j (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem max (hf : IsTupleFn T f) (hg : IsTupleFn T g) :
    IsTupleFn T fun v => Max.max (f v) (g v) := by
  obtain ⟨α, β, _, _, c, c', h1, h2, h3, h4, h5⟩ := hf
  obtain ⟨α', β', _, _, d, d', k1, k2, k3, k4, k5⟩ := hg
  refine ⟨(α × β') ⊕ (α' × β), β × β', inferInstance, inferInstance,
    Sum.elim (tupleMul c d') (tupleMul d c'), tupleMul c' d', ?_, tupleMul_ne_zero h2 k2, ?_,
    fun p => mul_mem (h4 _) (k4 _), fun v => ?_⟩
  · obtain ⟨p, hp⟩ := Function.ne_iff.1 (tupleMul_ne_zero h1 k2)
    exact Function.ne_iff.2 ⟨.inl p, hp⟩
  · rintro (p | p)
    exacts [mul_mem (h3 _) (k4 _), mul_mem (k3 _) (h4 _)]
  · have h6 := iSup_abv_pos v h1
    have h7 := iSup_abv_pos v h2
    have h8 := iSup_abv_pos v k1
    have h9 := iSup_abv_pos v k2
    beta_reduce
    rw [iSup_sum_eq fun _ => v.nonneg _, h5, k5]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [iSup_tupleMul, iSup_tupleMul, iSup_tupleMul, Real.log_mul h7.ne' h9.ne']
    rcases le_total ((⨆ i, v (c i)) * ⨆ j, v (d' j)) ((⨆ i, v (d i)) * ⨆ j, v (c' j)) with h | h
    · have h10 := Real.log_le_log (mul_pos h6 h9) h
      rw [max_eq_right h, Real.log_mul h8.ne' h7.ne']
      rw [Real.log_mul h6.ne' h9.ne', Real.log_mul h8.ne' h7.ne'] at h10
      rw [max_eq_right (by linarith)]
      ring
    · have h10 := Real.log_le_log (mul_pos h8 h7) h
      rw [max_eq_left h, Real.log_mul h6.ne' h9.ne']
      rw [Real.log_mul h6.ne' h9.ne', Real.log_mul h8.ne' h7.ne'] at h10
      rw [max_eq_left (by linarith)]
      ring

theorem nsmul (hf : IsTupleFn T f) (n : ℕ) : IsTupleFn T fun v => n * f v := by
  simpa using sum (Finset.range n) (F := fun _ => f) fun _ _ => hf

/-- The quotient by a natural number, over an algebraically closed field. -/
theorem div_natCast [IsAlgClosed T] (hf : IsTupleFn T f) {n : ℕ} (hn : 0 < n) :
    IsTupleFn T fun v => f v / n := by
  obtain ⟨α, β, _, _, c, c', h1, h2, h3, h4, h5⟩ := hf
  have hroot (x : L) (hx : x ∈ T) : ∃ y ∈ T, y ^ n = x := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (⟨x, hx⟩ : T) hn
    exact ⟨y, y.2, congrArg Subtype.val hy⟩
  choose d hd hdc using fun i => hroot (c i) (h3 i)
  choose d' hd' hdc' using fun i => hroot (c' i) (h4 i)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have key {γ : Type} [Fintype γ] {x y : γ → L} (hxy : ∀ i, y i ^ n = x i) (hx : x ≠ 0) :
      y ≠ 0 ∧ ∀ v : AbsoluteValue L ℝ,
        Real.log (⨆ i, v (y i)) = Real.log (⨆ i, v (x i)) / n := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have : Nonempty γ := ⟨i⟩
    refine ⟨Function.ne_iff.2 ⟨i, fun h => hi ?_⟩, fun v => ?_⟩
    · rw [← hxy, h, Pi.zero_apply, zero_pow hn.ne']
    · have h6 := Real.iSup_pow (f := fun i => v (y i)) (fun i => v.nonneg _) n
      have h7 : ⨆ i, v (x i) = ⨆ i, v (y i) ^ n := iSup_congr fun i => by rw [← hxy, map_pow]
      rw [h7, ← h6, Real.log_pow, mul_div_cancel_left₀ _ hn']
  refine ⟨α, β, inferInstance, inferInstance, d, d', (key hdc h1).1, (key hdc' h2).1, hd, hd',
    fun v => ?_⟩
  beta_reduce
  rw [h5, (key hdc h1).2, (key hdc' h2).2]
  ring

/-- The composition with an embedding. -/
theorem comp (hf : IsTupleFn T f) {τ : L →+* L} (hτ : ∀ c ∈ T, τ c ∈ T') :
    IsTupleFn T' fun v => f fun c => v (τ c) := by
  obtain ⟨α, β, _, _, c, c', h1, h2, h3, h4, h5⟩ := hf
  have key {γ : Type} {x : γ → L} (hx : x ≠ 0) : (fun i => τ (x i)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact Function.ne_iff.2 ⟨i, (map_ne_zero τ).2 hi⟩
  refine ⟨α, β, inferInstance, inferInstance, fun i => τ (c i), fun i => τ (c' i), key h1, key h2,
    fun i => hτ _ (h3 i), fun i => hτ _ (h4 i), fun v => ?_⟩
  exact h5 (v.comp τ.injective)

/-- Finitely many such functions have a common denominator. -/
theorem exists_common_denominator {ι : Type*} [Finite ι] {F : ι → (L → ℝ) → ℝ}
    (hF : ∀ i, IsTupleFn T (F i)) :
    ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (d : ι → α → L) (c' : β → L), c' ≠ 0 ∧
      (∀ j, c' j ∈ T) ∧ ∀ i, d i ≠ 0 ∧ (∀ j, d i j ∈ T) ∧ ∀ v : AbsoluteValue L ℝ,
        Real.log (⨆ j, v (d i j)) = F i v + Real.log (⨆ j, v (c' j)) := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (d : ι → α → L)
      (c' : β → L), c' ≠ 0 ∧ (∀ j, c' j ∈ T) ∧ ∀ i ∈ s, d i ≠ 0 ∧ (∀ j, d i j ∈ T) ∧
        ∀ v : AbsoluteValue L ℝ, Real.log (⨆ j, v (d i j)) = F i v + Real.log (⨆ j, v (c' j)) by
    obtain ⟨α, β, h1, h2, d, c', h3, h4, h5⟩ := h Finset.univ
    exact ⟨α, β, h1, h2, d, c', h3, h4, fun i => h5 i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Unit, Unit, inferInstance, inferInstance, fun _ _ => 1, fun _ => 1,
      Function.ne_iff.2 ⟨(), one_ne_zero⟩, fun _ => one_mem T, by simp⟩
  | insert i₀ s hi₀ ih =>
    obtain ⟨α, β, _, _, d, c', h1, h2, h3⟩ := ih
    obtain ⟨α₀, β₀, _, _, c₀, c₀', k1, k2, k3, k4, k5⟩ := hF i₀
    refine ⟨(α × β₀) ⊕ (α₀ × β), β × β₀, inferInstance, inferInstance, fun i => if i = i₀ then
      Sum.elim (fun _ => 0) (tupleMul c₀ c') else Sum.elim (tupleMul (d i) c₀') fun _ => 0,
      tupleMul c' c₀', tupleMul_ne_zero h1 k2, fun p => mul_mem (h2 _) (k4 _), fun i hi => ?_⟩
    rcases eq_or_ne i i₀ with rfl | hne
    · simp only [ite_true]
      refine ⟨?_, ?_, fun v => ?_⟩
      · obtain ⟨p, hp⟩ := Function.ne_iff.1 (tupleMul_ne_zero k1 h1)
        exact Function.ne_iff.2 ⟨.inr p, hp⟩
      · rintro (p | p)
        exacts [zero_mem T, mul_mem (k3 _) (h2 _)]
      · rw [iSup_sum_eq fun _ => v.nonneg _]
        simp only [Sum.elim_inl, Sum.elim_inr, map_zero, Real.iSup_const_zero]
        rw [max_eq_right (Real.iSup_nonneg fun _ => v.nonneg _), log_iSup_tupleMul v k1 h1,
          log_iSup_tupleMul v h1 k2, k5]
        ring
    · obtain ⟨h4, h5, h6⟩ := h3 i ((Finset.mem_insert.1 hi).resolve_left hne)
      simp only [hne, ite_false]
      refine ⟨?_, ?_, fun v => ?_⟩
      · obtain ⟨p, hp⟩ := Function.ne_iff.1 (tupleMul_ne_zero h4 k2)
        exact Function.ne_iff.2 ⟨.inl p, hp⟩
      · rintro (p | p)
        exacts [mul_mem (h5 _) (k4 _), zero_mem T]
      · rw [iSup_sum_eq fun _ => v.nonneg _]
        simp only [Sum.elim_inl, Sum.elim_inr, map_zero, Real.iSup_const_zero]
        rw [max_eq_left (Real.iSup_nonneg fun _ => v.nonneg _), log_iSup_tupleMul v h4 k2,
          log_iSup_tupleMul v h1 k2, h6]
        ring

end IsTupleFn

end Tuple

end P0160
