module

public import Formalized.P0021.Subsets.Labels
public import Formalized.P0021.Subsets.Sorts
import Formalized.Common.EncardUnion

/-!
# Labels on the open unit ball

Let `M` be a strongly minimal structure with labels for the elements of small balls in the valued
field `K` (`P0021.Labels`). We move the balls to the open unit ball and use the relation for the
addition to simplify the labels (`P0021.BallLabels`, `P0021.Labels.nonempty_ballLabels`). We obtain
two maps `a` and `b` from `K` to `M` that are definable in `K` and injective on the open unit ball,
and two operations that are definable in `M` up to a bounded finite number of possibilities:

* a relation `R` that contains the triples `(b t, a x, a (x + t))` for all `x` and `t` in the ball.
  We regard `a x` as the label of the point `x`, and `b t` as the label of the translation by `t`;
* a family of relations `T c`, such that for infinitely many scalars `l` there is a member `T c` of
  the family that contains the triples `(a x, a (x + t), a (x + l * t))` for all `x` in the ball and
  all `t` in a neighbourhood of `0`.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u u' v' w'

namespace P0021

/-- If there are at most `a` elements `x` with `P x`, and for each of them at most `b` elements `y`
with `Q x y`, then there are at most `a * b` elements `y` that are obtained in this way. -/
theorem encard_exists_le {α β : Type*} {P : α → Prop} {Q : α → β → Prop} {a b : ℕ}
    (hP : {x | P x}.encard ≤ a) (hQ : ∀ x, {y | Q x y}.encard ≤ b) :
    {y | ∃ x, P x ∧ Q x y}.encard ≤ (a * b : ℕ) := by
  refine (encard_le_encard ?_).trans ((encard_biUnion_le_mul hP fun x _ => hQ x).trans ?_)
  · rintro y ⟨x, hx, hy⟩
    exact mem_biUnion (x := x) hx hy
  · exact_mod_cast le_rfl

/-- Labels in the strongly minimal structure `M` for the points `x` of the open unit ball of `K`
(`a x`) and for the translations by elements `t` of this ball (`b t`). The translations and the
multiplication by infinitely many scalars are given by relations that are definable in `M` and have
bounded finite fibres. -/
structure BallLabels (K : Type u) [Field K] [ValuedField K] (L' : Language.{u', v'}) (M : Type w')
    [L'.Structure M] [PlotSpace valLang K M] where
  /-- The label of a translation. -/
  b : K → M
  /-- The label of a point. -/
  a : K → M
  definable_b : Def[K] b
  definable_a : Def[K] a
  injOn_b : InjOn b {x | v x < 1}
  injOn_a : InjOn a {x | v x < 1}
  /-- A bound for the numbers of elements in the fibres of the relations. -/
  N : ℕ
  /-- The relation between a translation, a point and its image. -/
  R : Set ((M × M) × M)
  definable_R : L'.IsDefinableSetOver (univ : Set M) R
  encard_fst_le : ∀ s t, {r | ((r, s), t) ∈ R}.encard ≤ N
  encard_snd_le : ∀ r t, {s | ((r, s), t) ∈ R}.encard ≤ N
  encard_add_le : ∀ r s, {t | ((r, s), t) ∈ R}.encard ≤ N
  add_mem : ∀ t x, v t < 1 → v x < 1 → ((b t, a x), a (x + t)) ∈ R
  /-- The number of the parameters of the relations for the multiplication. -/
  m : ℕ
  /-- The relations between the points `x`, `x + t` and `x + l * t`. -/
  T : (Fin m → M) → Set ((M × M) × M)
  definable_T : L'.DefinableOver (univ : Set M) T
  encard_mul_le : ∀ c r s, {t | ((r, s), t) ∈ T c}.encard ≤ N
  infinite_mul : {l : K | l ≠ 0 ∧ ∃ (c : Fin m → M) (δ : Γ K), δ ≠ 0 ∧ ∀ t, v t < δ →
    ∀ x, v x < 1 → ((a x, a (x + t)), a (x + l * t)) ∈ T c}.Infinite
  /-- The structure `M` has dimension one in `K`. -/
  not_hasPattern : ¬ HasPattern K (univ : Set M) 2

variable {K : Type u} [Field K] [ValuedField K] {L' : Language.{u', v'}} {M : Type w'}
  [L'.Structure M] [PlotSpace valLang K M]

/-- Labels for small balls give labels for the open unit ball. -/
theorem Labels.nonempty_ballLabels (G : Labels K L' M) : Nonempty (BallLabels K L' M) := by
  obtain ⟨c₀, hc₀⟩ := v_surjective G.ρ
  have hρ := G.ρ_ne_zero
  have hc : c₀ ≠ 0 := fun h => hρ (by rw [← hc₀, h, map_zero])
  have hlab := G.definable_lab
  have hR := G.definable_R
  have hS := G.definable_S
  -- the point `ξ + c₀ x` belongs to the ball around `ξ` if `x` belongs to the unit ball
  have hball (ζ x : K) : v (ζ + c₀ * x - ζ) < G.ρ ↔ v x < 1 := by
    rw [add_sub_cancel_left, map_mul, hc₀]
    exact mul_lt_iff_lt_one_right (pos_iff_ne_zero.2 hρ)
  have hinj {ζ : K} (h : InjOn G.lab {x | v (x - ζ) < G.ρ}) :
      InjOn (fun x => G.lab (ζ + c₀ * x)) {x | v x < 1} := fun x hx y hy hxy =>
    mul_left_cancel₀ hc (add_left_cancel (h ((hball ζ x).2 hx) ((hball ζ y).2 hy) hxy))
  -- the relation between `t`, `x` and `x + t`
  let R : Set ((M × M) × M) := {p | ∃ t', (p.1, t') ∈ G.R ∧ ((G.lab G.ξ, p.2), t') ∈ G.R}
  have hu (x : M) : x ∈ L'.dcl M (univ : Set M) := (L'.dcl M).le_closure _ (mem_univ x)
  have hR' : L'.IsDefinableSetOver (univ : Set M) R := by
    refine .exists_elem (.and ?_ ?_)
    · exact DefinableOver.comp hR (g := fun p : ((M × M) × M) × M => (p.1.1, p.2)) (by fun_prop)
    · exact DefinableOver.comp hR (g := fun p : ((M × M) × M) × M => ((G.lab G.ξ, p.1.2), p.2))
        (by fun_prop (disch := apply hu))
  have hfst (s t : M) : {r | ((r, s), t) ∈ R}.encard ≤ (G.N * G.N : ℕ) := by
    refine (encard_le_encard ?_).trans (encard_exists_le (G.encard_add_le (G.lab G.ξ) t)
      fun t' => G.encard_fst_le s t')
    rintro r ⟨t', h, h'⟩
    exact ⟨t', h', h⟩
  have hsnd (r t : M) : {s | ((r, s), t) ∈ R}.encard ≤ (G.N * G.N : ℕ) := by
    refine (encard_le_encard ?_).trans (encard_exists_le (G.encard_add_le (G.lab G.ξ) t)
      fun t' => G.encard_snd_le r t')
    rintro s ⟨t', h, h'⟩
    exact ⟨t', h', h⟩
  have hadd (r s : M) : {t | ((r, s), t) ∈ R}.encard ≤ (G.N * G.N : ℕ) :=
    encard_exists_le (G.encard_add_le r s) fun t' => G.encard_snd_le (G.lab G.ξ) t'
  let b (t : K) : M := G.lab (G.ξ + c₀ * t)
  let a (x : K) : M := G.lab (G.η + c₀ * x)
  have hadd_mem (t x : K) (ht : v t < 1) (hx : v x < 1) : ((b t, a x), a (x + t)) ∈ R := by
    have h₁ : v (x + t) < 1 := v.map_add_lt hx ht
    refine ⟨G.lab (G.ξ + G.η + c₀ * (x + t)), ?_, ?_⟩
    · have h := G.add_mem _ _ ((hball G.ξ t).2 ht) ((hball G.η x).2 hx)
      rwa [show G.ξ + c₀ * t + (G.η + c₀ * x) = G.ξ + G.η + c₀ * (x + t) by ring] at h
    · have h := G.add_mem G.ξ _ (by simpa [pos_iff_ne_zero] using hρ) ((hball G.η (x + t)).2 h₁)
      rwa [← add_assoc] at h
  -- the relation between `x`, `x + t` and `x + l t`
  let T (c : Fin (G.m + 2) → M) : Set ((M × M) × M) := {p | ∃ s₁, ((c 0, p.1.2), s₁) ∈ R ∧
    ∃ u₁, ((u₁, p.1.1), s₁) ∈ R ∧ ∃ u₂, (u₁, u₂) ∈ G.S (fun i => c i.succ.succ) ∧
      ∃ s₂, ((u₂, p.1.1), s₂) ∈ R ∧ ((c 1, p.2), s₂) ∈ R}
  have hT : L'.DefinableOver (univ : Set M) T := by
    refine .ofPred ?_
    refine .exists_elem (.and ?_ (.exists_elem (.and ?_ (.exists_elem (.and ?_
      (.exists_elem (.and ?_ ?_)))))))
    · exact DefinableOver.comp hR' (by fun_prop)
    · exact DefinableOver.comp hR' (by fun_prop)
    · exact .mem (hS.comp (by fun_prop)) (by fun_prop)
    · exact DefinableOver.comp hR' (by fun_prop)
    · exact DefinableOver.comp hR' (by fun_prop)
  let N₁ := G.N * G.N
  refine ⟨{
    b := b
    a := a
    definable_b := hlab.comp (by fun_prop)
    definable_a := hlab.comp (by fun_prop)
    injOn_b := hinj G.injOn_fst
    injOn_a := hinj G.injOn_snd
    N := N₁ + N₁ * (N₁ * (G.N * (N₁ * N₁)))
    R := R
    definable_R := hR'
    encard_fst_le := fun s t => (hfst s t).trans (by exact_mod_cast Nat.le_add_right _ _)
    encard_snd_le := fun r t => (hsnd r t).trans (by exact_mod_cast Nat.le_add_right _ _)
    encard_add_le := fun r s => (hadd r s).trans (by exact_mod_cast Nat.le_add_right _ _)
    add_mem := hadd_mem
    m := G.m + 2
    T := T
    definable_T := hT
    encard_mul_le := fun c r s => by
      refine (encard_exists_le (hadd _ _) fun s₁ => encard_exists_le (hfst _ _) fun u₁ =>
        encard_exists_le (G.encard_mul_le _ _) fun u₂ => encard_exists_le (hadd _ _) fun s₂ =>
          hsnd _ _).trans ?_
      exact_mod_cast Nat.le_add_left _ _
    infinite_mul := ?_
    not_hasPattern := G.not_hasPattern }⟩
  refine (G.infinite_mul.sdiff (finite_singleton 0)).mono ?_
  rintro l ⟨⟨c, ζ, θ, δ, hζ, hθ, hδ, h⟩, hl⟩
  have hl : l ≠ 0 := hl
  -- the base points in the unit ball
  obtain ⟨t₁, rfl⟩ : ∃ t₁, G.ξ + c₀ * t₁ = ζ := ⟨c₀⁻¹ * (ζ - G.ξ), by field_simp; ring⟩
  obtain ⟨t₂, rfl⟩ : ∃ t₂, G.ξ + c₀ * t₂ = θ := ⟨c₀⁻¹ * (θ - G.ξ), by field_simp; ring⟩
  rw [hball] at hζ hθ
  obtain ⟨δ', hδ', hle⟩ := exists_ne_zero_forall_le (K := K) (s := {1, δ * G.ρ⁻¹, (v l)⁻¹})
    (by simp) (by simp [hδ, hρ, hl])
  refine ⟨hl, Fin.cons (b t₁) (Fin.cons (b t₂) c), δ', hδ', fun t ht x hx => ?_⟩
  have ht₁ : v t < 1 := ht.trans_le (hle _ (by simp))
  have ht₂ : v (c₀ * t) < δ := by
    have h₁ := ht.trans_le (hle (δ * G.ρ⁻¹) (by simp))
    rw [map_mul, hc₀, mul_comm]
    rwa [← div_eq_mul_inv, lt_div_iff₀ (pos_iff_ne_zero.2 hρ)] at h₁
  have ht₃ : v (l * t) < 1 := by
    have h₁ := ht.trans_le (hle (v l)⁻¹ (by simp))
    rw [map_mul, mul_comm]
    rwa [← one_div, lt_div_iff₀ (v_pos hl)] at h₁
  have h₁ := h (c₀ * t) ht₂
  rw [show G.ξ + c₀ * t₁ + c₀ * t = G.ξ + c₀ * (t₁ + t) by ring,
    show G.ξ + c₀ * t₂ + l * (c₀ * t) = G.ξ + c₀ * (t₂ + l * t) by ring] at h₁
  refine ⟨a (x + t + t₁), hadd_mem t₁ (x + t) hζ (v.map_add_lt hx ht₁), b (t₁ + t), ?_,
    b (t₂ + l * t), h₁, a (x + (t₂ + l * t)), hadd_mem _ x (v.map_add_lt hθ ht₃) hx, ?_⟩
  · have h₂ := hadd_mem (t₁ + t) x (v.map_add_lt hζ ht₁) hx
    rwa [show x + (t₁ + t) = x + t + t₁ by ring] at h₂
  · have h₂ := hadd_mem t₂ (x + l * t) hθ (v.map_add_lt hx ht₃)
    rwa [show x + l * t + t₂ = x + (t₂ + l * t) by ring] at h₂

end P0021
