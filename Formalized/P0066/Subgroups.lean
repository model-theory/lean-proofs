module

public import Formalized.Common.DefinableGroup
public import Formalized.Common.ODim
public import Formalized.Common.OMinimalReal
public import Formalized.P0066.Cocycle
public import PaperLib.ModelTheory.OMinimality.Basic

/-!
# P0066: the group with the cocycle `F a`, and its definable subgroups

Let `a` be a bounded sequence. The group `Gr a` is the set `ℝ ^ 2` with the multiplication
`(x, s) * (y, t) = (x + y, s + t + F a (x, y))`. It is abelian and torsion-free, and it is definable
in the structure `(ℝ, ≤, +, ·, exp, F a)` (`P0066.interp`). Its dimension is `2`.

Let `D` be an o-minimal structure on the real field in which the exponential function and `F a` are
definable. Then `(ℝ, ≤, +, ·, exp, F a)` is a reduct of `D`; so it is o-minimal
(`P0066.isOMinimal_str`).

* A subgroup of `Gr a` that is definable in `D` is trivial, or the subgroup `{0} × ℝ`, or the whole
  group, or the graph of a function `b` (`P0066.subgroup_cases`). This holds because `{0}` and `ℝ`
  are the only definable subgroups of `(ℝ, +)`.
* In the last case `b (x + y) = b x + b y + F a (x, y)`. So `b - B a` is additive, hence linear:
  `b x = B a x + c x`. Since `|B a x|` is at most a multiple of `x ^ 2` near `0`, the number `c` is
  the derivative of `b` at `0`, and `T a = B a 1 = b 1 - c`.
* Suppose that a definable subgroup is the graph of a function. Take a formula that defines this
  graph with some parameters. All parameters for which the formula defines a graph with the
  properties above give the same number `T a`. Hence the set `{T a}` is definable without parameters
  in `(ℝ, ≤, +, ·, exp, F a)` (`P0066.exists_formula_of_subgroup`).

So if the set `{T a}` is not definable without parameters, then `{0} × ℝ` is the only definable
subgroup of dimension one (`P0066.eq_vert_of_oDim_eq_one`), and `Gr a` is not the direct product of
two definable subgroups of dimension one (`P0066.not_isCompl_of_oDim_eq_one`). The subgroup
`{0} × ℝ` is always definable, and its dimension is one (`P0066.isDefinable_vert`,
`P0066.oDim_vert`).
-/

@[expose] public section

namespace P0066

open Set Real FirstOrder Language Real.OMinimalStructure

/-! ### The group -/

/-- The elements of the group: pairs of real numbers. -/
@[ext] structure Gr (a : Seq) where
  /-- The first coordinate. -/
  x : ℝ
  /-- The second coordinate. -/
  s : ℝ

namespace Gr

variable {a : Seq}

noncomputable instance : Mul (Gr a) := ⟨fun g h ↦ ⟨g.x + h.x, g.s + h.s + F a g.x h.x⟩⟩

instance : One (Gr a) := ⟨⟨0, 0⟩⟩

noncomputable instance : Inv (Gr a) := ⟨fun g ↦ ⟨-g.x, -g.s⟩⟩

@[simp] theorem mul_x (g h : Gr a) : (g * h).x = g.x + h.x := rfl

@[simp] theorem mul_s (g h : Gr a) : (g * h).s = g.s + h.s + F a g.x h.x := rfl

@[simp] theorem one_x : (1 : Gr a).x = 0 := rfl

@[simp] theorem one_s : (1 : Gr a).s = 0 := rfl

@[simp] theorem inv_x (g : Gr a) : g⁻¹.x = -g.x := rfl

@[simp] theorem inv_s (g : Gr a) : g⁻¹.s = -g.s := rfl

/-- The abelian group with the multiplication `(x, s) * (y, t) = (x + y, s + t + F a (x, y))`. -/
noncomputable instance : CommGroup (Gr a) :=
  { Group.ofLeftAxioms
      (fun g h k : Gr a ↦ by
        ext
        · simp [add_assoc]
        · have := F_cocycle a g.x h.x k.x
          simp only [mul_s, mul_x]
          linarith)
      (fun g ↦ by ext <;> simp [F_zero_left])
      (fun g ↦ by ext <;> simp [F_comm a (-g.x) g.x, F_neg_right]) with
    mul_comm := fun g h ↦ by
      ext
      · exact add_comm _ _
      · simp only [mul_s, F_comm a h.x g.x]
        ring }

theorem pow_x (g : Gr a) (k : ℕ) : (g ^ k).x = k * g.x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_x, ih]; push_cast; ring

/-- The map `(x, s) ↦ s - B a x` is a homomorphism to `(ℝ, +)`. So it maps the powers of an element
to multiples. -/
theorem pow_s (g : Gr a) (k : ℕ) : (g ^ k).s - B a (g ^ k).x = k * (g.s - B a g.x) := by
  induction k with
  | zero => simp [B_zero]
  | succ k ih =>
    rw [pow_succ, mul_s, mul_x, F]
    push_cast
    linarith

/-- The group is torsion-free. -/
theorem eq_one_of_pow (g : Gr a) (k : ℕ) (hk : k ≠ 0) (h : g ^ k = 1) : g = 1 := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have h1 : g.x = 0 := by simpa [h, hk'] using (pow_x g k).symm
  have h2 : g.s = 0 := by simpa [h, hk', h1, B_zero] using (pow_s g k).symm
  exact Gr.ext h1 h2

/-- The subgroup `{0} × ℝ`. -/
def vert (a : Seq) : Subgroup (Gr a) where
  carrier := {g | g.x = 0}
  mul_mem' {g h} hg hh := by simp_all
  one_mem' := rfl
  inv_mem' {g} hg := by simp_all

theorem mem_vert {g : Gr a} : g ∈ vert a ↔ g.x = 0 := Iff.rfl

theorem vert_ne_bot : vert a ≠ ⊥ := by
  intro h
  have h1 : (⟨0, 1⟩ : Gr a) ∈ vert a := rfl
  rw [h, Subgroup.mem_bot] at h1
  exact one_ne_zero (congrArg Gr.s h1)

/-- The numbers `s` such that `(0, s) ∈ H`. -/
def fib (H : Subgroup (Gr a)) : AddSubgroup ℝ where
  carrier := {s | (⟨0, s⟩ : Gr a) ∈ H}
  add_mem' {s t} hs ht := by
    have : (⟨0, s⟩ * ⟨0, t⟩ : Gr a) = ⟨0, s + t⟩ := by ext <;> simp [F_zero_left]
    exact (this ▸ H.mul_mem hs ht : (⟨0, s + t⟩ : Gr a) ∈ H)
  zero_mem' := H.one_mem
  neg_mem' {s} hs := by
    have : (⟨0, s⟩ : Gr a)⁻¹ = ⟨0, -s⟩ := by ext <;> simp
    exact (this ▸ H.inv_mem hs : (⟨0, -s⟩ : Gr a) ∈ H)

theorem mem_fib {H : Subgroup (Gr a)} {s : ℝ} : s ∈ fib H ↔ (⟨0, s⟩ : Gr a) ∈ H := Iff.rfl

/-- The projection of `H` to the first coordinate. -/
def fst (H : Subgroup (Gr a)) : AddSubgroup ℝ where
  carrier := {x | ∃ s, (⟨x, s⟩ : Gr a) ∈ H}
  add_mem' := by
    rintro x y ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨_, H.mul_mem hs ht⟩
  zero_mem' := ⟨0, H.one_mem⟩
  neg_mem' := by
    rintro x ⟨s, hs⟩
    exact ⟨_, H.inv_mem hs⟩

theorem mem_fst {H : Subgroup (Gr a)} {x : ℝ} : x ∈ fst H ↔ ∃ s, (⟨x, s⟩ : Gr a) ∈ H := Iff.rfl

theorem sub_mem_fib {H : Subgroup (Gr a)} {x s t : ℝ} (hs : (⟨x, s⟩ : Gr a) ∈ H)
    (ht : (⟨x, t⟩ : Gr a) ∈ H) : s - t ∈ fib H := by
  have : (⟨x, s⟩ * ⟨x, t⟩⁻¹ : Gr a) = ⟨0, s - t⟩ := by
    ext <;> simp [F_neg_right, sub_eq_add_neg]
  exact mem_fib.2 (this ▸ H.mul_mem hs (H.inv_mem ht))

theorem mk_mem_of_fib_eq_top {H : Subgroup (Gr a)} (h : fib H = ⊤) {x s : ℝ}
    (hs : (⟨x, s⟩ : Gr a) ∈ H) (t : ℝ) : (⟨x, t⟩ : Gr a) ∈ H := by
  have h1 : (⟨0, t - s⟩ : Gr a) ∈ H := mem_fib.1 (h ▸ AddSubgroup.mem_top _)
  have : (⟨x, s⟩ * ⟨0, t - s⟩ : Gr a) = ⟨x, t⟩ := by ext <;> simp [F_zero_right]
  exact this ▸ H.mul_mem hs h1

end Gr

open Gr

/-! ### The definable subgroups -/

section Subgroups

variable {D : Real.OMinimalStructure} {a : Seq}

/-- A definable subgroup of `Gr a` is trivial, or the subgroup `{0} × ℝ`, or the whole group, or
the graph of a function. -/
theorem subgroup_cases (H : Subgroup (Gr a))
    (hH : D.IsDefinable {w : Fin 2 → ℝ | (⟨w 0, w 1⟩ : Gr a) ∈ H}) :
    H = ⊥ ∨ H = vert a ∨ H = ⊤ ∨ ∃ b : ℝ → ℝ, ∀ x s, (⟨x, s⟩ : Gr a) ∈ H ↔ s = b x := by
  have h1 : fib H = ⊥ ∨ fib H = ⊤ := by
    refine addSubgroup_eq_bot_or_eq_top (D := D) _ ?_
    refine (isDefinable_preimage hH (g := fun x : Fin 1 → ℝ ↦ ![0, x 0]) fun i ↦ ?_).of_eq ?_
    · fin_cases i
      · exact isDefinableFun_const D 1 0
      · exact isDefinableFun_apply D 0
    · ext x
      exact Iff.rfl
  have h2 : fst H = ⊥ ∨ fst H = ⊤ :=
    addSubgroup_eq_bot_or_eq_top (D := D) _ (hH.exists_snoc.of_eq (by ext x; exact Iff.rfl))
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · refine .inl ((Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ ?_)
    have hx : g.x = 0 := by
      have : g.x ∈ fst H := ⟨g.s, hg⟩
      simpa [h2] using this
    have hs : g.s ∈ fib H := mem_fib.2 (by rwa [← hx])
    exact Gr.ext hx (by simpa [h1] using hs)
  · refine .inr (.inr (.inr ?_))
    have h3 (x : ℝ) : ∃ s, (⟨x, s⟩ : Gr a) ∈ H := mem_fst.1 (h2 ▸ AddSubgroup.mem_top x)
    choose b hb using h3
    refine ⟨b, fun x s ↦ ⟨fun hs ↦ ?_, fun hs ↦ hs ▸ hb x⟩⟩
    have := sub_mem_fib hs (hb x)
    rw [h1, AddSubgroup.mem_bot] at this
    linarith
  · refine .inr (.inl (Subgroup.ext fun g ↦ ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩))
    · have : g.x ∈ fst H := ⟨g.s, hg⟩
      simpa [h2, mem_vert] using this
    · have : (⟨0, 0⟩ : Gr a) ∈ H := H.one_mem
      have := mk_mem_of_fib_eq_top h1 this g.s
      rwa [← mem_vert.1 hg] at this
  · refine .inr (.inr (.inl ((Subgroup.eq_top_iff' _).2 fun g ↦ ?_)))
    obtain ⟨s, hs⟩ := mem_fst.1 (h2 ▸ AddSubgroup.mem_top g.x)
    exact mk_mem_of_fib_eq_top h1 hs g.s

/-- If the graph of `b` is a definable subgroup of `Gr a`, then `b x = B a x + c x`. -/
theorem eq_B_add_mul (hB : D.IsDefinableFun univ fun x : Fin 1 → ℝ ↦ B a (x 0))
    {b : ℝ → ℝ} (hb : D.IsDefinableFun univ fun x : Fin 1 → ℝ ↦ b (x 0))
    (hadd : ∀ x y, b (x + y) = b x + b y + F a x y) (x : ℝ) :
    b x = B a x + (b 1 - B a 1) * x := by
  have h := eq_mul_of_additive (D := D) (f := fun x ↦ b x - B a x) (hb.sub hB)
    (fun x y ↦ by simp only [hadd, F]; ring) x
  linarith

/-- An additive function that is quadratically small near `0` vanishes. -/
theorem eq_zero_of_additive_of_abs_le {f : ℝ → ℝ} (hadd : ∀ x y, f (x + y) = f x + f y) {K : ℝ}
    (hK : ∀ x, |x| ≤ 1 → |f x| ≤ K * x ^ 2) : f 1 = 0 := by
  have h0 : f 0 = 0 := by simpa using hadd 0 0
  have hmul (n : ℕ) (x : ℝ) : f (n * x) = n * f x := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hadd, ih]
      ring
  have h1 (n : ℕ) : |f 1| ≤ K / (n + 1) := by
    have hn : (0 : ℝ) < n + 1 := by positivity
    have h2 : f 1 = (n + 1 : ℕ) * f ((n + 1 : ℝ)⁻¹) := by
      rw [← hmul]
      congr 1
      push_cast
      field_simp
    have h3 : |((n : ℝ) + 1)⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.2 hn)]
      exact inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
    rw [h2, abs_mul, Nat.abs_cast]
    calc ((n + 1 : ℕ) : ℝ) * |f ((n + 1 : ℝ)⁻¹)| ≤ (n + 1 : ℕ) * (K * ((n + 1 : ℝ)⁻¹) ^ 2) := by
          gcongr
          exact hK _ h3
      _ = K / (n + 1) := by
          push_cast
          field_simp
  have h4 : Filter.Tendsto (fun n : ℕ ↦ K / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K
  exact abs_nonpos_iff.1 (ge_of_tendsto' h4 h1)

end Subgroups

/-! ### Definability without parameters in the structure `(ℝ, ≤, +, ·, exp, F a)` -/

section Dfn

variable {a : Seq} {α β : Type}

/-- The condition `p` on tuples of real numbers is definable without parameters in the structure
`(ℝ, ≤, +, ·, exp, F a)`. -/
def Dfn (a : Seq) (p : (α → ℝ) → Prop) : Prop :=
  letI := str a
  (∅ : Set ℝ).Definable Lc {v | p v}

/-- The function `f` is definable without parameters in the structure `(ℝ, ≤, +, ·, exp, F a)`. -/
def DfnFun (a : Seq) (f : (α → ℝ) → ℝ) : Prop :=
  letI := str a
  (∅ : Set ℝ).DefinableFun Lc f

theorem Dfn.congr {p q : (α → ℝ) → Prop} (hp : Dfn a p) (h : ∀ v, p v ↔ q v) : Dfn a q := by
  rwa [← funext fun v ↦ propext (h v)]

theorem Dfn.and {p q : (α → ℝ) → Prop} (hp : Dfn a p) (hq : Dfn a q) : Dfn a fun v ↦ p v ∧ q v :=
  letI := str a
  Definable.inter hp hq

theorem Dfn.not {p : (α → ℝ) → Prop} (hp : Dfn a p) : Dfn a fun v ↦ ¬ p v :=
  letI := str a
  Definable.compl hp

theorem Dfn.imp {p q : (α → ℝ) → Prop} (hp : Dfn a p) (hq : Dfn a q) :
    Dfn a fun v ↦ p v → q v :=
  (hp.and hq.not).not.congr fun v ↦ by tauto

theorem Dfn.ex [Finite β] {p : (α → ℝ) → (β → ℝ) → Prop}
    (h : Dfn a fun v : α ⊕ β → ℝ ↦ p (v ∘ Sum.inl) (v ∘ Sum.inr)) : Dfn a fun v ↦ ∃ w, p v w :=
  letI := str a
  Definable.exists_of_finite h

theorem Dfn.all [Finite β] {p : (α → ℝ) → (β → ℝ) → Prop}
    (h : Dfn a fun v : α ⊕ β → ℝ ↦ p (v ∘ Sum.inl) (v ∘ Sum.inr)) : Dfn a fun v ↦ ∀ w, p v w :=
  letI := str a
  Definable.forall_of_finite h

/-- Substitution of definable functions. -/
theorem Dfn.subst [Finite β] {p : (β → ℝ) → Prop} (h : Dfn a p) {f : (α → ℝ) → β → ℝ}
    (hf : ∀ i, DfnFun a fun v ↦ f v i) : Dfn a fun v ↦ p (f v) :=
  letI := str a
  Definable.preimage_map hf h

theorem dfn_rel {n : ℕ} (R : Rel n) : Dfn a fun v ↦ (str a).RelMap R v :=
  let := str a
  empty_definable_iff.2 ⟨Relations.formula (L := Lc) R Term.var, by
    ext v
    exact (Formula.realize_rel (L := Lc) (M := ℝ) (R := R) (ts := Term.var)).symm⟩

theorem DfnFun.var (i : α) : DfnFun a fun v : α → ℝ ↦ v i :=
  letI := str a
  DefinableFun.proj Lc

theorem DfnFun.comp [Finite β] {f : (β → ℝ) → ℝ} (hf : DfnFun a f) {g : (α → ℝ) → β → ℝ}
    (hg : ∀ i, DfnFun a fun v ↦ g v i) : DfnFun a fun v ↦ f (g v) :=
  letI := str a
  DefinableFun.comp hg hf

variable [Finite α] {f g : (α → ℝ) → ℝ}

/-- An operation with a definable graph can be applied to definable functions. -/
theorem DfnFun.op {op : ℝ → ℝ → ℝ} (h : Dfn a fun v : Fin 3 → ℝ ↦ op (v 0) (v 1) = v 2)
    (hf : DfnFun a f) (hg : DfnFun a g) : DfnFun a fun v ↦ op (f v) (g v) := by
  have hs (i : α) : DfnFun a fun v : Option α → ℝ ↦ v (some i) := .var _
  refine Dfn.subst (f := fun v : Option α → ℝ ↦ ![f (v ∘ some), g (v ∘ some), v none]) h fun i ↦ ?_
  fin_cases i
  · exact hf.comp hs
  · exact hg.comp hs
  · exact .var _

theorem DfnFun.add (hf : DfnFun a f) (hg : DfnFun a g) : DfnFun a fun v ↦ f v + g v :=
  .op (dfn_rel .add) hf hg

theorem DfnFun.mul (hf : DfnFun a f) (hg : DfnFun a g) : DfnFun a fun v ↦ f v * g v :=
  .op (dfn_rel .mul) hf hg

theorem DfnFun.cocycle (hf : DfnFun a f) (hg : DfnFun a g) : DfnFun a fun v ↦ F a (f v) (g v) :=
  .op (dfn_rel .cocycle) hf hg

omit [Finite α] in
theorem Dfn.eq (hf : DfnFun a f) (hg : DfnFun a g) : Dfn a fun v ↦ f v = g v :=
  letI := str a
  DefinableFun.ofPred_eq hf hg

omit [Finite α] in
theorem Dfn.le (hf : DfnFun a f) (hg : DfnFun a g) : Dfn a fun v ↦ f v ≤ g v := by
  refine Dfn.subst (f := fun v ↦ ![f v, g v]) (dfn_rel .le) fun i ↦ ?_
  fin_cases i
  · exact hf
  · exact hg

theorem DfnFun.one : DfnFun a fun _ : α → ℝ ↦ 1 := by
  have h : DfnFun a fun v : Option α → ℝ ↦ v none := .var _
  refine ((Dfn.eq (h.mul h) h).and (Dfn.eq (h.add h) h).not).congr fun v ↦ ?_
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : v none ≠ 0 := fun h ↦ h2 (by simp [h])
    exact (mul_left_cancel₀ h3 (by simpa using h1)).symm
  · intro h1
    have h1 : 1 = v none := h1
    simp [← h1]

omit [Finite α] in
/-- A condition on a single number that is definable without parameters is given by a formula of the
form that is used in `Sat`. -/
theorem Dfn.exists_sat {p : ℝ → Prop} (h : Dfn a fun w : Fin 1 → ℝ ↦ p (w 0)) :
    ∃ ψ : Lc.BoundedFormula Empty 1, Sat a ψ = {w | p (w 0)} := by
  let := str a
  obtain ⟨φ, hφ⟩ := empty_definable_iff.1 h
  refine ⟨BoundedFormula.relabel (n := 1) (k := 0) Sum.inr φ, ?_⟩
  rw [hφ]
  ext w
  exact Formula.realize_relabel_sumInr φ

end Dfn

/-! ### The group is definable -/

section Interp

variable {a : Seq}

/-- The group `Gr a` is given by the set `ℝ ^ 2`, and it is definable in the structure
`(ℝ, ≤, +, ·, exp, F a)`. -/
noncomputable def interp (a : Seq) : @InterpGroup Lc ℝ (str a) (Gr a) _ :=
  letI := str a
  { n := 2
    carrier := univ
    proj := fun w ↦ ⟨w 0, w 1⟩
    surjOn := fun g _ ↦ ⟨![g.x, g.s], trivial, rfl⟩
    definable_carrier := definable_univ
    definable_eq := by
      have h : Dfn a fun z : Fin 2 ⊕ Fin 2 → ℝ ↦
          z (.inl 0) = z (.inr 0) ∧ z (.inl 1) = z (.inr 1) :=
        (Dfn.eq (.var _) (.var _)).and (.eq (.var _) (.var _))
      refine (h.congr fun z ↦ ?_).mono (empty_subset _)
      simp [Gr.ext_iff]
    definable_mul := by
      have h : Dfn a fun z : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 → ℝ ↦
          z (.inl (.inl 0)) + z (.inl (.inr 0)) = z (.inr 0) ∧
            z (.inl (.inl 1)) + z (.inl (.inr 1)) + F a (z (.inl (.inl 0))) (z (.inl (.inr 0))) =
              z (.inr 1) :=
        (Dfn.eq (.add (.var _) (.var _)) (.var _)).and
          (.eq (.add (.add (.var _) (.var _)) (.cocycle (.var _) (.var _))) (.var _))
      refine (h.congr fun z ↦ ?_).mono (empty_subset _)
      simp [Gr.ext_iff] }

theorem isDefinableGroup_interp (a : Seq) :
    letI := str a
    (interp a).IsDefinableGroup := by
  intro v _ w _ h
  ext i
  fin_cases i
  · exact congrArg Gr.x h
  · exact congrArg Gr.s h

theorem oDim_interp (a : Seq) :
    letI := str a
    oDim (interp a).carrier = 2 := oDim_univ

/-- The subgroup `{0} × ℝ` is definable. -/
theorem isDefinable_vert (a : Seq) :
    letI := str a
    (interp a).IsDefinable (vert a : Set (Gr a)) := by
  let := str a
  have h : Dfn a fun w : Fin 2 → ℝ ↦ w 0 + w 0 = w 0 := .eq (.add (.var _) (.var _)) (.var _)
  have h' : Dfn a fun w : Fin 2 → ℝ ↦ w ∈ (interp a).carrier ∧ (interp a).proj w ∈ vert a :=
    h.congr fun w ↦ add_eq_left.trans (and_iff_right trivial).symm
  exact Definable.mono h' (empty_subset _)

/-- The subgroup `{0} × ℝ` has dimension one. -/
theorem oDim_vert (a : Seq) :
    letI := str a
    oDim {x | x ∈ (interp a).carrier ∧ (interp a).proj x ∈ vert a} = 1 := by
  have h : oDim {w : Fin 2 → ℝ | w 0 = 0} = 1 := by
    refine le_antisymm (oDim_le_of_forall fun d σ hσ ⟨x, hx⟩ ↦ ?_)
      (le_oDim (fun _ : Fin 1 ↦ 1) (Function.injective_of_subsingleton _) ?_)
    · by_contra! hd
      have h2 : d = 2 := by
        have := Fintype.card_le_of_injective σ hσ
        simp only [Fintype.card_fin] at this
        lia
      subst h2
      obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.1 hσ) 0
      have h3 : interior ((fun x : Fin 2 → ℝ ↦ x ∘ σ) '' {w | w 0 = 0}) ⊆
          interior ((fun y : Fin 2 → ℝ ↦ y j) ⁻¹' {0}) := by
        refine interior_mono ?_
        rintro _ ⟨w, hw, rfl⟩
        simpa [hj] using hw
      rw [← (isOpenMap_eval j).preimage_interior_eq_interior_preimage (continuous_apply j),
        interior_singleton, preimage_empty] at h3
      exact h3 hx
    · have h4 : (fun x : Fin 2 → ℝ ↦ x ∘ fun _ : Fin 1 ↦ (1 : Fin 2)) '' {w | w 0 = 0} = univ :=
        eq_univ_of_forall fun y ↦ ⟨![0, y 0], rfl, by ext i; simp [Subsingleton.elim i 0]⟩
      simp [h4]
  rw [← h]
  exact congrArg oDim (Set.ext fun _ ↦ and_iff_right trivial)

end Interp

/-! ### The structure is a reduct of `D` -/

section Reduct

variable {D : Real.OMinimalStructure} {a : Seq}
  (hexp : D.IsDefinableFun univ fun x : Fin 1 → ℝ ↦ exp (x 0))
  (han : ∀ c : Seq, Bdd c → D.IsDefinableFun {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1}
    fun x ↦ ∑' j, c j * (4⁻¹ : ℝ) ^ j * x 0 ^ j)

include hexp han

theorem isDefinable_relMap (ha : Bdd a) {n : ℕ} (R : Rel n) :
    D.IsDefinable {v | (str a).RelMap R v} := by
  have h {m : ℕ} (i : Fin m) := isDefinableFun_apply D i
  cases R with
  | le => exact isDefinable_setOf_le (h 0) (h 1)
  | add => exact isDefinable_setOf_eq ((h 0).add (h 1)) (h 2)
  | mul => exact isDefinable_setOf_eq ((h 0).mul (h 1)) (h 2)
  | exp => exact isDefinable_setOf_eq (hexp.comp_univ (g := fun v _ ↦ v 0) fun _ ↦ h 0) (h 1)
  | cocycle => exact isDefinable_setOf_eq (isDefinableFun_F hexp han ha (h 0) (h 1)) (h 2)

/-- The structure `(ℝ, ≤, +, ·, exp, F a)` is a reduct of `D`: a relation symbol is mapped to the
relation that it denotes. -/
theorem exists_isExpansionOn (ha : Bdd a) :
    letI := str a
    ∃ φ : Lc →ᴸ D.lang, φ.IsExpansionOn ℝ :=
  letI := str a
  ⟨⟨fun _ f ↦ isEmptyElim f, fun _ R ↦ ⟨_, isDefinable_relMap hexp han ha R⟩⟩,
    ⟨fun f ↦ isEmptyElim f, fun _ _ ↦ rfl⟩⟩

/-- Sets that are definable with parameters in `(ℝ, ≤, +, ·, exp, F a)` are definable in `D`. -/
theorem isDefinable_of_definable (ha : Bdd a) {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : letI := str a; (univ : Set ℝ).Definable Lc S) : D.IsDefinable S := by
  let := str a
  obtain ⟨φ, hφ⟩ := exists_isExpansionOn hexp han ha
  exact definable_lang_iff.1 (hS.map_expansion φ)

/-- The structure `(ℝ, ≤, +, ·, exp, F a)` is o-minimal. -/
theorem isOMinimal_str (ha : Bdd a) : @IsOMinimal Lc ℝ _ (str a) := by
  let := str a
  obtain ⟨φ, hφ⟩ := exists_isExpansionOn hexp han ha
  exact φ.isOMinimal_of_isExpansionOn

end Reduct

/-! ### The number `T a` is definable if the group splits -/

section Split

variable {a : Seq}

/-- Suppose that the graph of the function `b x = B a x + c x` is definable with parameters in the
structure `(ℝ, ≤, +, ·, exp, F a)`. Then the set `{T a}` is definable without parameters. -/
theorem exists_formula_of_graph (ha : Bdd a) {b : ℝ → ℝ} {c : ℝ} (hb : ∀ x, b x = B a x + c * x)
    (hdef : letI := str a; (univ : Set ℝ).Definable Lc {w : Fin 2 → ℝ | w 1 = b (w 0)}) :
    ∃ ψ : Lc.BoundedFormula Empty 1, Sat a ψ = {w | w 0 = T a} := by
  let := str a
  obtain ⟨P, -, hP⟩ := definable_iff_finitely_definable.1 hdef
  obtain ⟨φ, hφ⟩ := definable_iff_exists_formula_sum.1 hP
  -- `R p x s` is the definition of the graph with the parameters `p`
  let R (p : P → ℝ) (x s : ℝ) : Prop := φ.Realize (Sum.elim p ![x, s])
  have hR {α : Type} [Finite α] {p : (α → ℝ) → P → ℝ} {f g : (α → ℝ) → ℝ}
      (hp : ∀ i, DfnFun a fun v ↦ p v i) (hf : DfnFun a f) (hg : DfnFun a g) :
      Dfn a fun v ↦ R (p v) (f v) (g v) := by
    have h : Dfn a fun v : (P : Set ℝ) ⊕ Fin 2 → ℝ ↦ φ.Realize v :=
      empty_definable_iff.2 ⟨φ, rfl⟩
    refine h.subst (f := fun v ↦ Sum.elim (p v) ![f v, g v]) ?_
    rintro (i | i)
    · exact hp i
    · fin_cases i
      · exact hf
      · exact hg
  have hRb (x s : ℝ) : R (↑) x s ↔ s = b x := (Set.ext_iff.1 hφ ![x, s]).symm
  obtain ⟨K, hK⟩ := exists_abs_B_le ha
  -- the set of the parameters `p` that define the graph of a function `b'` with
  -- `b' (x + y) = b' x + b' y + F a (x, y)` and `|b' x - d x| ≤ C x ^ 2` near `0`, and with
  -- `b' 1 = t + d`
  let Good (p : P → ℝ) (d C t : ℝ) : Prop :=
    (∀ w : Fin 1 → ℝ, ∃ s : Fin 1 → ℝ, R p (w 0) (s 0)) ∧
    (∀ w : Fin 3 → ℝ, R p (w 0) (w 1) → R p (w 0) (w 2) → w 1 = w 2) ∧
    (∀ w : Fin 4 → ℝ, R p (w 0) (w 1) → R p (w 2) (w 3) →
      R p (w 0 + w 2) (w 1 + w 3 + F a (w 0) (w 2))) ∧
    (∀ w : Fin 2 → ℝ, w 0 * w 0 ≤ 1 → R p (w 0) (w 1) →
      w 1 ≤ d * w 0 + C * (w 0 * w 0) ∧ d * w 0 ≤ w 1 + C * (w 0 * w 0)) ∧
    R p 1 (t + d)
  have hdfn : Dfn a fun w : Fin 1 → ℝ ↦
      ∃ v : P ⊕ Fin 2 → ℝ, Good (v ∘ Sum.inl) (v (.inr 0)) (v (.inr 1)) (w 0) := by
    refine .ex (.and (.all (.ex ?_)) (.and (.all ?_) (.and (.all ?_) (.and (.all ?_) ?_))))
    · exact hR (fun i ↦ .var _) (.var _) (.var _)
    · exact .imp (hR (fun i ↦ .var _) (.var _) (.var _))
        (.imp (hR (fun i ↦ .var _) (.var _) (.var _)) (.eq (.var _) (.var _)))
    · exact .imp (hR (fun i ↦ .var _) (.var _) (.var _))
        (.imp (hR (fun i ↦ .var _) (.var _) (.var _)) (hR (fun i ↦ .var _) (.add (.var _) (.var _))
          (.add (.add (.var _) (.var _)) (.cocycle (.var _) (.var _)))))
    · exact .imp (.le (.mul (.var _) (.var _)) .one)
        (.imp (hR (fun i ↦ .var _) (.var _) (.var _))
          (.and
            (.le (.var _)
              (.add (.mul (.var _) (.var _)) (.mul (.var _) (.mul (.var _) (.var _)))))
            (.le (.mul (.var _) (.var _))
              (.add (.var _) (.mul (.var _) (.mul (.var _) (.var _)))))))
    · exact hR (fun i ↦ .var _) .one (.add (.var _) (.var _))
  obtain ⟨ψ, hψ⟩ := hdfn.exists_sat
    (p := fun t ↦ ∃ v : P ⊕ Fin 2 → ℝ, Good (v ∘ Sum.inl) (v (.inr 0)) (v (.inr 1)) t)
  refine ⟨ψ, hψ.trans (Set.ext fun w ↦ ?_)⟩
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨v, h1, h2, h3, h4, h5⟩
    have h1 (x : ℝ) : ∃ s, R (v ∘ Sum.inl) x s := by
      obtain ⟨s, hs⟩ := h1 fun _ ↦ x
      exact ⟨_, hs⟩
    choose b' hb' using h1
    have huniq {x s : ℝ} (hs : R (v ∘ Sum.inl) x s) : s = b' x := h2 ![x, s, b' x] hs (hb' x)
    have hadd (x y : ℝ) : b' (x + y) = b' x + b' y + F a x y :=
      (huniq (h3 ![x, b' x, y, b' y] (hb' x) (hb' y))).symm
    have h6 := eq_zero_of_additive_of_abs_le (f := fun x ↦ b' x - B a x - v (.inr 0) * x)
      (fun x y ↦ by simp only [hadd, F]; ring) (K := v (.inr 1) + K) fun x hx ↦ by
        have h7 := h4 ![x, b' x] (abs_le_one_iff_mul_self_le_one.1 hx) (hb' x)
        have h8 := abs_le.1 (hK x hx)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h7
        rw [abs_le]
        constructor <;> nlinarith
    have h9 := huniq h5
    simp only [mul_one] at h6
    rw [T]
    linarith
  · intro hw
    refine ⟨Sum.elim (↑) ![c, K], fun x ↦ ⟨fun _ ↦ b (x 0), (hRb _ _).2 rfl⟩, fun x h h' ↦ ?_,
      fun x h h' ↦ ?_, fun x hx h ↦ ?_, ?_⟩
    · exact ((hRb _ _).1 h).trans ((hRb _ _).1 h').symm
    · refine (hRb _ _).2 ?_
      rw [(hRb _ _).1 h, (hRb _ _).1 h']
      simp only [hb, F]
      ring
    · have h8 := abs_le.1 (hK (x 0) (abs_le_one_iff_mul_self_le_one.2 hx))
      have h9 := (hRb _ _).1 h
      rw [hb] at h9
      simp only [Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> nlinarith
    · refine (hRb _ _).2 ?_
      simp only [Sum.elim_inr, Matrix.cons_val_zero, hb, hw, T, mul_one]

/-- A subgroup of dimension one is not trivial. -/
theorem ne_bot_of_oDim_eq_one {H : Subgroup (Gr a)}
    (hH : letI := str a; oDim {x | x ∈ (interp a).carrier ∧ (interp a).proj x ∈ H} = 1) :
    H ≠ ⊥ := by
  rintro rfl
  let := str a
  have h : {x | x ∈ (interp a).carrier ∧ (interp a).proj x ∈ (⊥ : Subgroup (Gr a))}.Finite := by
    refine (finite_singleton (0 : Fin 2 → ℝ)).subset fun x hx ↦ ?_
    have h1 : (⟨x 0, x 1⟩ : Gr a) = 1 := Subgroup.mem_bot.1 hx.2
    ext i
    fin_cases i
    · exact congrArg Gr.x h1
    · exact congrArg Gr.s h1
  rw [oDim_eq_zero_of_finite h] at hH
  exact zero_ne_one hH

/-- A subgroup of dimension one is not the whole group. -/
theorem ne_top_of_oDim_eq_one {H : Subgroup (Gr a)}
    (hH : letI := str a; oDim {x | x ∈ (interp a).carrier ∧ (interp a).proj x ∈ H} = 1) :
    H ≠ ⊤ := by
  rintro rfl
  let := str a
  have h : {x | x ∈ (interp a).carrier ∧ (interp a).proj x ∈ (⊤ : Subgroup (Gr a))} = univ :=
    eq_univ_of_forall fun _ ↦ ⟨trivial, Subgroup.mem_top _⟩
  rw [h, oDim_univ] at hH
  exact absurd (show 2 = 1 from hH) (by decide)

variable {D : Real.OMinimalStructure}
  (hexp : D.IsDefinableFun univ fun x : Fin 1 → ℝ ↦ exp (x 0))
  (han : ∀ c : Seq, Bdd c → D.IsDefinableFun {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1}
    fun x ↦ ∑' j, c j * (4⁻¹ : ℝ) ^ j * x 0 ^ j)

include hexp han

/-- If a definable subgroup of `Gr a` is the graph of a function, then the set `{T a}` is definable
without parameters in the structure `(ℝ, ≤, +, ·, exp, F a)`. -/
theorem exists_formula_of_subgroup (ha : Bdd a) {H : Subgroup (Gr a)}
    (hH : letI := str a; (univ : Set ℝ).Definable Lc {w : Fin 2 → ℝ | (⟨w 0, w 1⟩ : Gr a) ∈ H})
    {b : ℝ → ℝ} (hb : ∀ x s, (⟨x, s⟩ : Gr a) ∈ H ↔ s = b x) :
    ∃ ψ : Lc.BoundedFormula Empty 1, Sat a ψ = {w | w 0 = T a} := by
  let := str a
  simp only [hb] at hH
  have hbD : D.IsDefinableFun univ fun x : Fin 1 → ℝ ↦ b (x 0) :=
    isDefinableFun_univ_iff.2 (isDefinable_of_definable hexp han ha hH)
  have hadd (x y : ℝ) : b (x + y) = b x + b y + F a x y :=
    ((hb _ _).1 (H.mul_mem ((hb x _).2 rfl) ((hb y _).2 rfl))).symm
  exact exists_formula_of_graph ha
    (eq_B_add_mul (isDefinableFun_B hexp han ha (isDefinableFun_apply D 0)) hbD hadd) hH

/-- Suppose that the set `{T a}` is not definable without parameters in the structure
`(ℝ, ≤, +, ·, exp, F a)`. Then `{0} × ℝ` is the only definable subgroup of `Gr a` of dimension
one. -/
theorem eq_vert_of_oDim_eq_one (ha : Bdd a)
    (hT : ∀ ψ : Lc.BoundedFormula Empty 1, Sat a ψ ≠ {w | w 0 = T a}) {H : Subgroup (Gr a)}
    (hH : letI := str a; (interp a).IsDefinable (H : Set (Gr a)))
    (hH1 : letI := str a; oDim {x | x ∈ (interp a).carrier ∧ (interp a).proj x ∈ H} = 1) :
    H = vert a := by
  let := str a
  have hdef : (univ : Set ℝ).Definable Lc {w : Fin 2 → ℝ | (⟨w 0, w 1⟩ : Gr a) ∈ H} := by
    have h1 : {w : Fin 2 → ℝ | (⟨w 0, w 1⟩ : Gr a) ∈ H} =
        {x | x ∈ (interp a).carrier ∧ (interp a).proj x ∈ (H : Set (Gr a))} :=
      Set.ext fun _ ↦ (and_iff_right trivial).symm
    rw [h1]
    exact hH
  rcases subgroup_cases H (isDefinable_of_definable hexp han ha hdef) with h | h | h | ⟨b, hb⟩
  · exact absurd h (ne_bot_of_oDim_eq_one hH1)
  · exact h
  · exact absurd h (ne_top_of_oDim_eq_one hH1)
  · obtain ⟨ψ, hψ⟩ := exists_formula_of_subgroup hexp han ha hdef hb
    exact absurd hψ (hT ψ)

/-- Suppose that the set `{T a}` is not definable without parameters in the structure
`(ℝ, ≤, +, ·, exp, F a)`. Then `Gr a` is not the direct product of two definable subgroups of
dimension one. -/
theorem not_isCompl_of_oDim_eq_one (ha : Bdd a)
    (hT : ∀ ψ : Lc.BoundedFormula Empty 1, Sat a ψ ≠ {w | w 0 = T a}) {H A : Subgroup (Gr a)}
    (hH : letI := str a; (interp a).IsDefinable (H : Set (Gr a)))
    (hA : letI := str a; (interp a).IsDefinable (A : Set (Gr a)))
    (hH1 : letI := str a; oDim {x | x ∈ (interp a).carrier ∧ (interp a).proj x ∈ H} = 1)
    (hA1 : letI := str a; oDim {x | x ∈ (interp a).carrier ∧ (interp a).proj x ∈ A} = 1) :
    ¬ IsCompl H A := by
  rw [eq_vert_of_oDim_eq_one hexp han ha hT hH hH1, eq_vert_of_oDim_eq_one hexp han ha hT hA hA1]
  exact fun h ↦ vert_ne_bot (by simpa using h.inf_eq_bot)

end Split

end P0066
