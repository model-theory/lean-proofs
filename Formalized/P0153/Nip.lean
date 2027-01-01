module

public import Formalized.P0153.Compression
public import Formalized.P0153.Uniform
public import Mathlib.Data.Fintype.Option
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# P0153: formulas on tuples have bounded VC-dimension in monadically dependent classes

Let `C` be a monadically dependent class of structures. By definition, no formula `θ(x, y)` with
colours defines all finite graphs in the structures of `C`. Here `x` and `y` are single elements.
This file shows that formulas with more variables are tame as well: for every uniform property
`P(x; y)` of two finite tuples there is a number `d` such that the family of the sets
`{y | P(x; y)}` has VC-dimension at most `d` in every structure of `C` and for all interpretations
of the colours (`P0153.Tame`, `P0153.Uniform.tame`).

This is a theorem of Baldwin and Shelah (*Second-order quantifiers and the complexity of theories*,
Notre Dame J. Formal Logic 26 (1985), Theorem 8.1.8). The proof given here is a counting argument
on finite sets. It uses that a member of a family of bounded VC-dimension is described on a finite
set by boundedly many points of this set and boundedly many bits (`P0153.exists_decode`), and that
parameters can be named by colours (`P0153.Uniform.exists_named`).

* **Elements** (`P0153.allTame_unit`). Let `P(x; y)` be a property of two elements that shatters
  the points `y₁, …, y_m`. If `F` is a graph with the vertices `1, …, m`, then for every edge
  `{i, j}` there is an element `x` such that `P(x; y_l)` is true for `l = i` and `l = j` only. Let
  `Q` be a new colour for these elements. Then `∃ x ∈ Q, P(x; y) ∧ P(x; y')` defines the graph `F`
  on the elements `y_i`. So the number `m` is bounded.
* **More variables on the left** (`P0153.AllTame.sum`). Consider `P(u, x; y)`, where `u`, `x` and
  `y` are tuples. For a fixed `u`, the VC-dimension of the property `P(u, x; y)` of `x` and `y` has
  a bound that does not depend on `u`, because `u` can be named by colours. So for a finite set `Y`
  of tuples the set `{y ∈ Y | P(u, x; y)}` has a code, which consists of bits `b` and of points `z`
  of `Y`. It is the trace of `u` on `Y` for the relation "`y` is in the set with the code `b`, `z`"
  between `u` and `y`. For fixed `b` and `z` this relation has bounded VC-dimension, because `z` can
  be named by colours. Hence the number of the traces of the pairs `(u, x)` on `Y` is bounded by a
  polynomial in the size of `Y`.
* **More variables on the right.** Exchange the two sides (`P0153.AllTame.flip`).
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language

namespace P0153

variable {L : Language.{u, v}} {κ α β γ δ ρ : Type}

/-! ### Two constructions with uniform properties -/

/-- The set with a given code is defined uniformly: let `R(u; x; y)` be a uniform property of three
tuples. Then the property that `y` belongs to the set with the code `b`, `z` for the relation
`R(u; ·; ·)` is a uniform property of `u`, `y` and `z`. -/
theorem Uniform.decode [Finite α] {k K : ℕ}
    {R : ∀ (M : Type w) [L.Structure M], (κ → Set M) → (γ → M) → (α → M) → (ρ → M) → Prop}
    (h : Uniform (L := L) fun M _ σ (x : (γ ⊕ α) ⊕ ρ → M) =>
      R M σ (x ∘ Sum.inl ∘ Sum.inl) (x ∘ Sum.inl ∘ Sum.inr) (x ∘ Sum.inr))
    (b : Fin k → Fin K → Bool) :
    Uniform (L := L) fun M _ σ (x : (γ ⊕ ρ) ⊕ (Fin k × Fin K × ρ) → M) =>
      P0153.decode (R M σ (x ∘ Sum.inl ∘ Sum.inl)) b (fun i j r => x (Sum.inr (i, j, r)))
        (x ∘ Sum.inl ∘ Sum.inr) := by
  refine truthFunction (P := fun i M _ σ x => ∃ u : α → M,
    (∀ j, R M σ (x ∘ Sum.inl ∘ Sum.inl) u (fun r => x (Sum.inr (i, j, r))) ↔ b i j = true) ∧
      R M σ (x ∘ Sum.inl ∘ Sum.inl) u (x ∘ Sum.inl ∘ Sum.inr)) (fun i => ?_)
    (fun q => k < 2 * {i | q i}.ncard)
  exact exists_tuple (P := fun M _ σ x =>
    (∀ j, R M σ (x ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl) (x ∘ Sum.inr)
      (fun r => x (Sum.inl (Sum.inr (i, j, r)))) ↔ b i j = true) ∧
      R M σ (x ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl) (x ∘ Sum.inr) (x ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr))
    ((forall_finite fun j => (h.relabel (Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr)
      fun r => Sum.inl (Sum.inr (i, j, r)))).iff (const _)).and
      (h.relabel (Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr)
        (Sum.inl ∘ Sum.inl ∘ Sum.inr))))

/-- Parameters can be named by colours: for every uniform property `P(u, x)` there is a uniform
property `P'(x)` with one more colour for every entry of the tuple `u`, such that `P'(x)` has the
same meaning as `P(u, x)` if the new colours are interpreted by the sets `{u c}`. -/
theorem Uniform.exists_named [Finite γ] {P : Rel.{u, v, w} L κ (γ ⊕ δ)} (h : Uniform P) :
    ∃ P' : Rel.{u, v, w} L (κ ⊕ γ) δ, Uniform P' ∧
      ∀ (M : Type w) [L.Structure M] (σ : κ → Set M) (u : γ → M) (x : δ → M),
        P' M (Sum.elim σ fun c => {u c}) x ↔ P M σ (Sum.elim u x) := by
  refine ⟨fun M _ σ x => ∃ u : γ → M, (∀ c, u c ∈ σ (Sum.inr c)) ∧
    P M (σ ∘ Sum.inl) (Sum.elim u x), ?_, fun M _ σ u x => ⟨?_, fun hP => ⟨u, fun c => rfl, hP⟩⟩⟩
  · refine (exists_tuple (P := fun M _ σ x => (∀ c, x (Sum.inr c) ∈ σ (Sum.inr c)) ∧
      P M (σ ∘ Sum.inl) (x ∘ Sum.swap)) ((forall_finite fun c => colour _ _).and
        ((h.recolour Sum.inl).relabel Sum.swap))).congr fun M _ σ x => ?_
    refine exists_congr fun u => and_congr Iff.rfl ?_
    rw [show Sum.elim x u ∘ Sum.swap = Sum.elim u x from by ext (_ | _) <;> rfl]
  · rintro ⟨u', hu', hP⟩
    obtain rfl : u' = u := funext hu'
    exact hP

/-! ### Tame properties -/

/-- The relation `P(x; y)` between tuples has bounded VC-dimension in the structures of `C`: one
number `d` works for all structures of the class and all interpretations of the colours. -/
def Tame (C : Set (CategoryTheory.Bundled.{w} L.Structure)) (P : Rel.{u, v, w} L κ (α ⊕ ρ)) :
    Prop :=
  ∃ d, ∀ M ∈ C, ∀ σ : κ → Set M,
    VCDimLE (fun (x : α → M) (y : ρ → M) => P M σ (Sum.elim x y)) d

/-- All uniform properties `P(x; y)` of an `α`-tuple `x` and a `ρ`-tuple `y`, with any finite number
of colours, have bounded VC-dimension in the structures of `C`. -/
def AllTame (C : Set (CategoryTheory.Bundled.{w} L.Structure)) (α ρ : Type) : Prop :=
  ∀ (κ : Type) [Finite κ] (P : Rel.{u, v, w} L κ (α ⊕ ρ)), Uniform P → Tame C P

variable {C : Set (CategoryTheory.Bundled.{w} L.Structure)}

/-- Uniform properties of two elements have bounded VC-dimension in a monadically dependent
class. -/
theorem allTame_unit (hC : MonadicallyDependent C) : AllTame C Unit Unit := by
  intro κ _ P hP
  have h (i : Fin 2) : Uniform (L := L) fun M _ (σ : Option κ → Set M) (x : Fin 2 ⊕ Unit → M) =>
      P M (σ ∘ some) (Sum.elim (fun _ => x (.inr ())) fun _ => x (.inl i)) :=
    ((hP.recolour some).relabel (Sum.elim (fun _ => .inr ()) fun _ => .inl i)).congr
      fun M _ σ x => by rw [Sum.comp_elim]; rfl
  -- Some graph `F` is never defined by `∃ x ∈ Q, P(x; y) ∧ P(x; y')`, where `Q` is a new colour.
  obtain ⟨m, F, hF⟩ := hC.exists_graph (κ := Option κ) (P := fun M _ σ x => ∃ u, u ∈ σ none ∧
    P M (σ ∘ some) (Sum.elim (fun _ => u) fun _ => x 0) ∧
      P M (σ ∘ some) (Sum.elim (fun _ => u) fun _ => x 1))
    (.exists_elem ((Uniform.colour none (.inr ())).and ((h 0).and (h 1))))
  refine ⟨m, fun M hM σ y hy => ?_⟩
  have hinj : Function.Injective fun i : Fin m => y i.castSucc () := by
    intro i j hij
    obtain ⟨x, hx⟩ := hy {i.castSucc}
    have h₁ : y j.castSucc = y i.castSucc := funext fun _ => hij.symm
    have h₂ := (hx j.castSucc).1 (h₁ ▸ (hx i.castSucc).2 rfl)
    exact (Fin.castSucc_injective m h₂).symm
  let Q : Set M := {u | ∃ i j : Fin m, F.Adj i j ∧
    ∀ l, P M σ (Sum.elim (fun _ => u) (y l)) ↔ l = i.castSucc ∨ l = j.castSucc}
  refine hF M hM (fun c => c.elim Q σ) ⟨_, hinj⟩ fun i j hij => ⟨fun hadj => .inl ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hy {l | l = i.castSucc ∨ l = j.castSucc}
    exact ⟨x (), ⟨i, j, hadj, hx⟩, (hx _).2 (.inl rfl), (hx _).2 (.inr rfl)⟩
  · have key (i j : Fin m) (hij : i ≠ j) (u : M) (hu : u ∈ Q)
        (h₀ : P M σ (Sum.elim (fun _ => u) (y i.castSucc)))
        (h₁ : P M σ (Sum.elim (fun _ => u) (y j.castSucc))) : F.Adj i j := by
      obtain ⟨i', j', hadj, hu⟩ := hu
      simp only [hu, (Fin.castSucc_injective m).eq_iff] at h₀ h₁
      rcases h₀ with rfl | rfl <;> rcases h₁ with rfl | rfl
      exacts [absurd rfl hij, hadj, hadj.symm, absurd rfl hij]
    rintro (⟨u, hu, h₀, h₁⟩ | ⟨u, hu, h₀, h₁⟩)
    · exact key i j hij u hu h₀ h₁
    · exact (key j i hij.symm u hu h₀ h₁).symm

/-- An exponential function grows faster than a polynomial. -/
theorem exists_mul_pow_lt_two_pow (d e : ℕ) :
    ∃ n : ℕ, (n + 2) ^ d * (2 * (n + 1)) ^ e < 2 ^ (n + 1) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt (d + e) (one_lt_two (α := ℝ))
  obtain ⟨m, hm, hm₂⟩ := ((h.eventually_lt_const (by positivity : (0 : ℝ) < 1 / 2 ^ (e + 1))).and
    (Filter.eventually_ge_atTop 2)).exists
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm₂
  refine ⟨n, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hm
  have h₁ : (n + 2) ^ (d + e) * 2 ^ (e + 1) < 2 ^ (n + 2) := by exact_mod_cast hm
  have h₂ : (n + 2) ^ d * (2 * (n + 1)) ^ e ≤ (n + 2) ^ (d + e) * 2 ^ e := by
    calc _ ≤ (n + 2) ^ d * (2 * (n + 2)) ^ e := by gcongr; omega
      _ = _ := by rw [mul_pow, pow_add]; ring
  have h₃ : (n + 2) ^ (d + e) * 2 ^ (e + 1) = 2 * ((n + 2) ^ (d + e) * 2 ^ e) := by ring
  have h₄ : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
  omega

namespace AllTame

/-- More variables on the left: if the uniform properties of an `α`-tuple and a `ρ`-tuple and those
of a `β`-tuple and a `ρ`-tuple have bounded VC-dimension, then so do the uniform properties
`P(u, x; y)` of a `β`-tuple `u` together with an `α`-tuple `x`, and a `ρ`-tuple `y`. -/
theorem sum [Finite α] [Finite β] [Finite ρ] (hα : AllTame C α ρ) (hβ : AllTame C β ρ) :
    AllTame C (β ⊕ α) ρ := by
  classical
  intro κ _ P hP
  have := Fintype.ofFinite ρ
  -- For fixed `u` the relation `P(u, ·; ·)` has VC-dimension at most `d₁`.
  obtain ⟨P₁, hP₁, hP₁'⟩ := (hP.relabel (Equiv.sumAssoc β α ρ)).exists_named
  obtain ⟨d₁, hd₁⟩ := hα _ P₁ hP₁
  have hd₁' : ∀ M ∈ C, ∀ (σ : κ → Set M) (u : β → M),
      VCDimLE (fun (x : α → M) (y : ρ → M) => P M σ (Sum.elim (Sum.elim u x) y)) d₁ := by
    intro M hM σ u
    convert hd₁ M hM (Sum.elim σ fun c => {u c}) using 3 with x y
    rw [hP₁']
    congr! 1
    ext ((_ | _) | _) <;> rfl
  -- For a fixed code `b`, `z` the relation "`y` is in the set with this code for `P(u, ·; ·)`"
  -- between `u` and `y` has VC-dimension at most `d₂ b`.
  obtain ⟨k, K, hkK⟩ := exists_decode d₁
  have hdec (b : Fin k → Fin K → Bool) := Uniform.decode (γ := β) (α := α) (ρ := ρ)
    (R := fun M _ (σ : κ → Set M) u x y => P M σ (Sum.elim (Sum.elim u x) y))
    (hP.congr fun M _ σ x => by
      congr! 1
      ext ((_ | _) | _) <;> rfl) b
  choose Θ hΘ hΘ' using fun b => ((hdec b).relabel Sum.swap).exists_named
  choose d₂ hd₂ using fun b => hβ _ (Θ b) (hΘ b)
  -- Suppose that `P` shatters `n + 1` tuples `y i`. Every set `s` of indices is the trace of a pair
  -- `x s`, and `f s` is the code of this trace.
  obtain ⟨n, hn⟩ := exists_mul_pow_lt_two_pow (Finset.univ.sup d₂) (K * k)
  refine ⟨n, fun M hM σ y hy => ?_⟩
  choose x hx using hy
  choose b z hz hbz using fun s => hkK _ (hd₁' M hM σ (x s ∘ Sum.inl)) (Set.range y)
    (Set.finite_range y) (Set.range_nonempty y) (x s ∘ Sum.inr)
  choose ζ hζ using hz
  let f : Set (Fin (n + 1)) → Fin k → Fin K → Bool × Fin (n + 1) := fun s i j => (b s i j, ζ s i j)
  -- The sets with the same code are traces of tuples `u` for one relation with bounded
  -- VC-dimension.
  have hf (c : Fin k → Fin K → Bool × Fin (n + 1)) :
      (Finset.univ.filter fun s => f s = c).card ≤ (n + 2) ^ Finset.univ.sup d₂ := by
    have h := (hd₂ (fun i j => (c i j).1) M hM
      (Sum.elim σ fun t => {y (c t.1 t.2.1).2 t.2.2})).ncard_traces y
    rw [Fintype.card_fin] at h
    refine le_trans ?_ (h.trans (Nat.pow_le_pow_right (by omega)
      (Finset.le_sup (Finset.mem_univ _))))
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun s hs => ?_) (Set.toFinite _)
    obtain rfl : f s = c := by simpa using hs
    refine ⟨x s ∘ Sum.inl, Set.ext fun i => (hΘ' _ M σ _ _).trans ?_⟩
    have hz : z s = fun i j => y (ζ s i j) := funext₂ fun i j => (hζ s i j).symm
    have hi := hbz s (y i) (Set.mem_range_self i)
    rw [hz, Sum.elim_comp_inl_inr] at hi
    exact hi.symm.trans (hx s i)
  -- So there are fewer than `2 ^ (n + 1)` traces, a contradiction.
  have := Finset.card_le_mul_card_image_of_maps_to (f := f) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) _ fun c _ => hf c
  simp only [Finset.card_univ, Fintype.card_set, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_bool, ← pow_mul] at this
  exact absurd hn (not_lt.2 this)

/-- Only the number of the variables on the left matters. -/
theorem congr (e : α ≃ β) (h : AllTame C α ρ) : AllTame C β ρ := by
  intro κ _ P hP
  obtain ⟨d, hd⟩ := h κ _ (hP.relabel (Sum.map e.symm id))
  refine ⟨d, fun M hM σ => ?_⟩
  have h (x : β → M) (y : ρ → M) : Sum.elim (x ∘ e) y ∘ Sum.map e.symm id = Sum.elim x y := by
    ext (_ | _) <;> simp
  simpa only [id, h] using (hd M hM σ).comp (fun x : β → M => x ∘ e) id

/-- Exchange of the two sides. -/
theorem flip (h : AllTame C ρ α) : AllTame C α ρ := by
  intro κ _ P hP
  obtain ⟨d, hd⟩ := h κ _ (hP.relabel Sum.swap)
  refine ⟨2 ^ (d + 1) - 1, fun M hM σ => ?_⟩
  have h (x : α → M) (y : ρ → M) : Sum.elim y x ∘ Sum.swap = Sum.elim x y := by
    ext (_ | _) <;> rfl
  simpa only [h] using (hd M hM σ).flip

/-- Without variables on the left, every family of sets has at most one member. -/
theorem of_isEmpty [IsEmpty α] : AllTame C α ρ := by
  refine fun κ _ P _ => ⟨0, fun M hM σ y hy => ?_⟩
  obtain ⟨x, hx⟩ := hy Set.univ
  obtain ⟨x', hx'⟩ := hy ∅
  obtain rfl := Subsingleton.elim x x'
  exact ((hx' 0).1 ((hx 0).2 trivial)).elim

/-- It is enough to consider one variable on the left. -/
theorem of_unit [Finite α] [Finite ρ] (h : AllTame C Unit ρ) : AllTame C α ρ := by
  induction α using Finite.induction_empty_option with
  | of_equiv e ih => exact ih.congr e
  | h_empty => exact of_isEmpty
  | h_option ih => exact (sum h ih).congr (Equiv.optionEquivSumPUnit _).symm

end AllTame

/-- **Formulas on tuples have bounded VC-dimension in monadically dependent classes** (Baldwin and
Shelah): for every uniform property `P(x; y)` of finite tuples there is a number `d` such that the
sets `{y | P(x; y)}` have VC-dimension at most `d` in all structures of the class `C`, for all
interpretations of the colours. -/
theorem Uniform.tame {κ α ρ : Type} [Finite κ] [Finite α] [Finite ρ] (hC : MonadicallyDependent C)
    {P : Rel.{u, v, w} L κ (α ⊕ ρ)} (hP : Uniform P) : Tame C P :=
  AllTame.of_unit (.flip (.of_unit (allTame_unit hC))) κ P hP

end P0153
