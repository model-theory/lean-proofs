module

public import Formalized.P0055.Cyclic
public import Formalized.P0055.Elimination
import TauCeti.ModelTheory.Definability.Basic

/-!
# P0055: comparisons are definable

Let `L` be a language, and consider a structure for `L` on `ℚ²` in which the addition, the order
`λ(v) < λ(w)` and the set of all `v` with `θ(v) < 1/2` are definable without parameters
(`P0055.IsExpansion`). Then every Boolean combination of comparisons is definable without parameters
(`P0055.Cmp.definable`). This is Lemma 4.2 of the paper.

The main point are the comparisons between values of `θ`. By `P0055.th_add_eq`, the number
`θ(v) + θ(w)` is `θ(v + w)` or `θ(v + w) + 1`, and the second case holds if and only if
`θ(v + w) < θ(w)`. This is a definable condition. So a sum of values of `θ` is of the form
`θ(t) + e`, where `t` is a definable function and `e` is an integer that depends on the variables in
a definable way (`P0055.Wraps`). The sign of such a number depends only on `e` and on whether `t` is
`0`.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Set

namespace P0055

/-- A structure for the language `L` on the set `ℚ²` is an **expansion** of the structure `P0055.V`
if the addition, the linear order `λ(v) < λ(w)` and the set of all `v` with `θ(v) < 1/2` are
definable without parameters. -/
structure IsExpansion (L : Language.{u, v}) [L.Structure V] : Prop where
  definable_add : (∅ : Set V).Definable L {x : Fin 3 → V | x 0 + x 1 = x 2}
  definable_lt : (∅ : Set V).Definable L {x : Fin 2 → V | lam (x 0) < lam (x 1)}
  definable_half : (∅ : Set V).Definable L {x : Fin 1 → V | th (x 0) < 1 / 2}

variable {L : Language.{u, v}} [L.Structure V] {α : Type*}

/-! ### Definable functions -/

namespace IsExpansion

variable (h : IsExpansion L) {f g : (α → V) → V}

include h

theorem definableFun_add (hf : (∅ : Set V).DefinableFun L f) (hg : (∅ : Set V).DefinableFun L g) :
    (∅ : Set V).DefinableFun L fun v => f v + g v := by
  have h₀ : (∅ : Set V).DefinableFun L fun x : Fin 2 → V => x 0 + x 1 := by
    have := h.definable_add.preimage_comp (![some 0, some 1, none] : Fin 3 → Option (Fin 2))
    exact this
  exact h₀.comp (g := fun v => ![f v, g v]) fun i => by
    match i with
    | 0 => exact hf
    | 1 => exact hg

theorem definableFun_zero : (∅ : Set V).DefinableFun L fun _ : α → V => (0 : V) := by
  have := (h.definableFun_add (f := fun v : Option α → V => v none) (g := fun v => v none)
    (L.definableFun_var none) (L.definableFun_var none)).ofPred_eq
      (g := fun v => v none) (L.definableFun_var none)
  change (∅ : Set V).Definable L _
  refine (congrArg _ ?_).mp this
  ext v
  simp [Function.tupleGraph, eq_comm]

/-- A function `f` is definable if the relation `n * f(v) = g(v)` holds for a positive integer `n`
and a definable function `g`. -/
theorem definableFun_of_nsmul {n : ℕ} (hn : n ≠ 0) (hg : (∅ : Set V).DefinableFun L g)
    (hfg : ∀ v, n • f v = g v) : (∅ : Set V).DefinableFun L f := by
  have hsmul (m : ℕ) : (∅ : Set V).DefinableFun L fun v : Option α → V => m • v none := by
    induction m with
    | zero => simpa using h.definableFun_zero
    | succ m ih => simpa only [succ_nsmul] using h.definableFun_add ih (L.definableFun_var none)
  have hg' : (∅ : Set V).DefinableFun L fun v : Option α → V => g fun i => v (some i) := by
    have := Definable.preimage_comp (Option.map some : Option α → Option (Option α)) hg
    exact this
  change (∅ : Set V).Definable L _
  refine (congrArg _ ?_).mp ((hsmul n).ofPred_eq hg')
  ext v
  change n • v none = g (v ∘ some) ↔ f (v ∘ some) = v none
  rw [← hfg, smul_right_inj hn, eq_comm]

theorem definableFun_neg (hf : (∅ : Set V).DefinableFun L f) :
    (∅ : Set V).DefinableFun L fun v => -f v := by
  have hf' : (∅ : Set V).DefinableFun L fun v : Option α → V => f fun i => v (some i) := by
    have := Definable.preimage_comp (Option.map some : Option α → Option (Option α)) hf
    exact this
  change (∅ : Set V).Definable L _
  refine (congrArg _ ?_).mp ((h.definableFun_add hf' (L.definableFun_var none)).ofPred_eq
    h.definableFun_zero)
  ext v
  change f (v ∘ some) + v none = 0 ↔ -f (v ∘ some) = v none
  rw [neg_eq_iff_add_eq_zero]

theorem definableFun_nsmul (n : ℕ) (hf : (∅ : Set V).DefinableFun L f) :
    (∅ : Set V).DefinableFun L fun v => n • f v := by
  induction n with
  | zero => simpa using h.definableFun_zero
  | succ n ih => simpa only [succ_nsmul] using h.definableFun_add ih hf

theorem definableFun_zsmul (n : ℤ) (hf : (∅ : Set V).DefinableFun L f) :
    (∅ : Set V).DefinableFun L fun v => n • f v := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using h.definableFun_nsmul n hf
  · simpa using h.definableFun_neg (h.definableFun_nsmul n hf)

/-- Rational linear forms are definable functions. -/
theorem definableFun_of_mem_Fm {α : Type} {ℓ : (α → V) → V} (hℓ : ℓ ∈ Fm α) :
    (∅ : Set V).DefinableFun L ℓ := by
  induction hℓ using Submodule.span_induction with
  | mem ℓ hℓ =>
    obtain ⟨i, rfl⟩ := hℓ
    exact L.definableFun_var i
  | zero => exact h.definableFun_zero
  | add f g _ _ hf hg => exact h.definableFun_add hf hg
  | smul q f _ hf =>
    refine h.definableFun_of_nsmul q.den_ne_zero (h.definableFun_zsmul q.num hf) fun v => ?_
    rw [Pi.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul,
      mul_comm, Rat.mul_den_eq_num]

end IsExpansion

/-! ### Functions with finitely many values -/

variable (L) in
/-- The function `e` on tuples has only finitely many values, and each value is taken on a set that
is definable without parameters. -/
def IsColoring {X : Type*} (e : (α → V) → X) : Prop :=
  (range e).Finite ∧ ∀ x, (∅ : Set V).Definable L {v | e v = x}

namespace IsColoring

variable {X Y : Type*} {e : (α → V) → X} {e' : (α → V) → Y}

theorem definable_mem (he : IsColoring L e) (S : Set X) :
    (∅ : Set V).Definable L {v | e v ∈ S} := by
  have := (he.1.inter_of_left S).to_subtype
  convert definable_iUnion_of_finite fun x : ↥(range e ∩ S) => he.2 x.1 using 1
  ext v
  simp

theorem map (he : IsColoring L e) (F : X → Y) : IsColoring L fun v => F (e v) :=
  ⟨(he.1.image F).subset (by rintro _ ⟨v, rfl⟩; exact ⟨e v, ⟨v, rfl⟩, rfl⟩),
    fun y => he.definable_mem {x | F x = y}⟩

theorem prodMk (he : IsColoring L e) (he' : IsColoring L e') : IsColoring L fun v => (e v, e' v) :=
  ⟨(he.1.prod he'.1).subset (by rintro _ ⟨v, rfl⟩; exact ⟨⟨v, rfl⟩, ⟨v, rfl⟩⟩), fun x => by
    convert (he.2 x.1).inter (he'.2 x.2) using 1
    ext v
    simp [Prod.ext_iff]⟩

theorem const (x : X) : IsColoring L fun _ : α → V => x :=
  ⟨(finite_singleton x).subset (by rintro _ ⟨v, rfl⟩; rfl), fun y => by
    by_cases h : x = y
    · simp [h]
    · simp [h]⟩

theorem of_definable {p : (α → V) → Prop} (hp : (∅ : Set V).Definable L {v | p v}) :
    IsColoring L p :=
  ⟨toFinite _, fun q => by
    by_cases hq : q
    · simpa [hq] using hp
    · convert hp.compl using 1
      ext v
      simp [hq]⟩

end IsColoring

/-! ### Values of `θ` -/

namespace IsExpansion

variable (h : IsExpansion L) {f g : (α → V) → V}

include h

theorem definable_half_comp (hf : (∅ : Set V).DefinableFun L f) :
    (∅ : Set V).Definable L {v | th (f v) < 1 / 2} :=
  h.definable_half.preimage_map (F := fun v _ => f v) fun _ => hf

theorem definable_eq_zero (hf : (∅ : Set V).DefinableFun L f) :
    (∅ : Set V).Definable L {v | f v = 0} :=
  hf.ofPred_eq h.definableFun_zero

/-- The relation `θ(v) < θ(w)` is definable. -/
theorem definable_th_lt (hf : (∅ : Set V).DefinableFun L f) (hg : (∅ : Set V).DefinableFun L g) :
    (∅ : Set V).Definable L {v | th (f v) < th (g v)} := by
  have h₁ := IsColoring.of_definable (h.definable_half_comp hg)
  have h₂ := IsColoring.of_definable (h.definable_half_comp hf)
  have h₃ := IsColoring.of_definable (h.definable_half_comp
    (h.definableFun_add hf (h.definableFun_neg hg)))
  convert (h₁.prodMk (h₂.prodMk h₃)).definable_mem
    {x | ¬ ((x.1 ∧ ¬ x.2.1) ∨ ((x.1 ↔ x.2.1) ∧ x.2.2))} using 1
  ext v
  rw [mem_ofPred_eq, ← not_le, th_le_iff]
  rfl

end IsExpansion

variable (L) in
/-- The values of the function `g` have the form `θ(t) + e`. Here `t` is a definable function, and
`e` is an integer that takes only finitely many values, each of them on a definable set. -/
def Wraps (g : (α → V) → ℝ) : Prop :=
  ∃ (t : (α → V) → V) (e : (α → V) → ℤ), (∅ : Set V).DefinableFun L t ∧ IsColoring L e ∧
    ∀ v, g v = th (t v) + e v

namespace Wraps

variable (h : IsExpansion L) {g g' : (α → V) → ℝ}

include h

theorem intCast (n : ℤ) : Wraps L fun _ : α → V => (n : ℝ) :=
  ⟨fun _ => 0, fun _ => n, h.definableFun_zero, .const n, fun v => by simp [th]⟩

omit h in
theorem th_comp {f : (α → V) → V} (hf : (∅ : Set V).DefinableFun L f) :
    Wraps L fun v => th (f v) :=
  ⟨f, fun _ => 0, hf, .const 0, fun v => by simp⟩

theorem add (hg : Wraps L g) (hg' : Wraps L g') : Wraps L fun v => g v + g' v := by
  classical
  obtain ⟨t, e, ht, he, hg⟩ := hg
  obtain ⟨t', e', ht', he', hg'⟩ := hg'
  have hadd := h.definableFun_add ht ht'
  have hc := IsColoring.of_definable (h.definable_th_lt hadd ht')
  refine ⟨_, _, hadd, (he.prodMk (he'.prodMk hc)).map
    fun x => x.1 + x.2.1 + if x.2.2 then 1 else 0, fun v => ?_⟩
  have h₁ := th_lt_one (t v)
  have h₂ := th_nonneg (t v)
  dsimp only
  rw [hg, hg']
  rcases th_add_eq (t v) (t' v) with h | h
  · rw [ite_eq_right (by rw [h]; linarith), h]
    push_cast
    ring
  · rw [ite_eq_left (by rw [h]; linarith), h]
    push_cast
    ring

theorem neg (hg : Wraps L g) : Wraps L fun v => -g v := by
  classical
  obtain ⟨t, e, ht, he, hg⟩ := hg
  have hc := IsColoring.of_definable (h.definable_eq_zero ht)
  refine ⟨_, _, h.definableFun_neg ht, (he.prodMk hc).map
    fun x => -x.1 - if x.2 then 0 else 1, fun v => ?_⟩
  dsimp only
  rw [hg]
  by_cases h₀ : t v = 0
  · simp [h₀, th]
  · have h₁ := th_add_eq (-t v) (t v)
    have h₂ : th 0 = 0 := by simp [th]
    have h₃ := (th_nonneg (t v)).lt_of_ne' (th_ne_zero h₀)
    have h₄ := th_nonneg (-t v)
    rw [neg_add_cancel, h₂] at h₁
    rw [ite_eq_right h₀]
    push_cast
    rcases h₁ with h₁ | h₁ <;> linarith

theorem nsmul (n : ℕ) (hg : Wraps L g) : Wraps L fun v => n * g v := by
  induction n with
  | zero => simpa using intCast h 0
  | succ n ih => simpa [add_mul] using ih.add h hg

theorem zsmul (n : ℤ) (hg : Wraps L g) : Wraps L fun v => n * g v := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using hg.nsmul h n
  · simpa using (hg.nsmul h n).neg h

/-- The sign of a number of the form `θ(t) + e` is determined by `e` and by whether `t` is `0`. -/
theorem definable_sign (hg : Wraps L g) (τ : SignType) :
    (∅ : Set V).Definable L {v | SignType.sign (g v) = τ} := by
  classical
  obtain ⟨t, e, ht, he, hg⟩ := hg
  have hc := IsColoring.of_definable (h.definable_eq_zero ht)
  convert ((he.prodMk hc).map fun x : ℤ × Prop => if 0 < x.1 ∨ x.1 = 0 ∧ ¬ x.2 then (1 : SignType)
    else if x.1 = 0 then 0 else -1).2 τ using 1
  ext v
  rw [mem_ofPred_eq, mem_ofPred_eq, hg]
  refine Eq.congr ?_ rfl
  have h₁ := th_nonneg (t v)
  have h₂ := th_lt_one (t v)
  rcases lt_trichotomy (e v) 0 with h₀ | h₀ | h₀
  · have : (e v : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h₀
    simp [h₀.not_gt, h₀.ne, sign_neg (show th (t v) + e v < 0 by linarith)]
  · by_cases hz : t v = 0
    · simp [h₀, hz, th]
    · have := h₁.lt_of_ne' (th_ne_zero hz)
      simp [h₀, hz, sign_pos this]
  · have : (1 : ℝ) ≤ e v := by exact_mod_cast h₀
    simp [h₀, sign_pos (show 0 < th (t v) + e v by linarith)]

end Wraps

/-! ### Comparisons -/

section Comparisons

variable {α : Type} (h : IsExpansion L)

include h

/-- For every function `f` in the span of `1` and the functions `θ(ℓ(x))` there is a positive
integer `n` such that the values of `n * f` have the form `θ(t) + e`. -/
theorem exists_wraps {f : (α → V) → ℝ} (hf : f ∈ Th α) :
    ∃ n : ℕ, 0 < n ∧ Wraps L fun v => n * f v := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    refine ⟨1, one_pos, ?_⟩
    obtain rfl | ⟨ℓ, hℓ, rfl⟩ := hf
    · simpa using Wraps.intCast h 1
    · simpa using Wraps.th_comp (h.definableFun_of_mem_Fm hℓ)
  | zero => exact ⟨1, one_pos, by simpa using Wraps.intCast h 0⟩
  | add f g _ _ hf hg =>
    obtain ⟨m, hm, hf⟩ := hf
    obtain ⟨n, hn, hg⟩ := hg
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    convert (hf.nsmul h n).add h (hg.nsmul h m) using 2 with v
    rw [Pi.add_apply]
    push_cast
    ring
  | smul q f _ hf =>
    obtain ⟨m, hm, hf⟩ := hf
    refine ⟨q.den * m, Nat.mul_pos q.den_pos hm, ?_⟩
    convert hf.zsmul h q.num using 2 with v
    have hq : (q.den : ℝ) * q = q.num := by exact_mod_cast Rat.den_mul_eq_num q
    rw [Pi.smul_apply, Rat.smul_def, ← hq]
    push_cast
    ring

/-- The sign of a function in `La α` or in `Th α` is a definable condition. -/
theorem definable_sign {f : (α → V) → ℝ} (hf : f ∈ La α ∨ f ∈ Th α) (τ : SignType) :
    (∅ : Set V).Definable L {v | SignType.sign (f v) = τ} := by
  classical
  rcases hf with ⟨ℓ, hℓ, rfl⟩ | hf
  · have hℓ' := h.definableFun_of_mem_Fm hℓ
    have hlt {f g : (α → V) → V} (hf : (∅ : Set V).DefinableFun L f)
        (hg : (∅ : Set V).DefinableFun L g) :
        (∅ : Set V).Definable L {v | lam (f v) < lam (g v)} :=
      h.definable_lt.preimage_map (F := fun v => ![f v, g v]) fun i => by
        match i with
        | 0 => exact hf
        | 1 => exact hg
    have h₁ := IsColoring.of_definable (hlt h.definableFun_zero hℓ')
    have h₂ := IsColoring.of_definable (hlt hℓ' h.definableFun_zero)
    convert ((h₁.prodMk h₂).map fun x : Prop × Prop => if x.1 then (1 : SignType)
      else if x.2 then -1 else 0).2 τ using 1
    ext v
    refine Eq.congr ?_ rfl
    change SignType.sign (lam (ℓ v)) = _
    simp only [map_zero, sign_apply]
  · obtain ⟨n, hn, hf⟩ := exists_wraps h hf
    convert hf.definable_sign h τ using 1
    ext v
    have hn : (0 : ℝ) < n := by exact_mod_cast hn
    rw [mem_ofPred_eq, mem_ofPred_eq, sign_mul, sign_pos hn, one_mul]

/-- **Comparisons are definable.** In every expansion of the structure `P0055.V`, each Boolean
combination of comparisons is definable without parameters. -/
theorem Cmp.definable {P : (α → V) → Prop} (hP : Cmp P) : (∅ : Set V).Definable L {v | P v} := by
  obtain ⟨κ, _, g, B, hg, hB⟩ := hP
  have hfib (τ : κ → SignType) :
      (∅ : Set V).Definable L {v | ∀ k, SignType.sign (g k v) = τ k} := by
    convert definable_iInter_of_finite fun k => definable_sign h (hg k) (τ k) using 1
    ext v
    simp
  convert definable_iUnion_of_finite fun τ : {τ : κ → SignType // B τ} => hfib τ using 1
  ext v
  simp only [mem_ofPred_eq, hB, mem_iUnion, Subtype.exists, exists_prop]
  exact ⟨fun h => ⟨_, h, fun _ => rfl⟩, fun ⟨τ, hτ, h⟩ => by rwa [funext h]⟩

end Comparisons

end P0055
