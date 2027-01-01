module

public import Formalized.P0147.Defs
public import Formalized.P0147.Guess
public import Formalized.P0147.Round
import Mathlib.Data.Set.Finite.List

/-!
# The classes of functions

This file iterates the rounds of the construction, combines the stages to one class of functions,
and proves the two properties that are needed: its VC-dimension, and the lower bound for proper
compression schemes. (S. Hanneke and A. Shaeiri, *Proper sample compression requires exponential
size*, arXiv:2612.44200, Section 2.2.)

* After `j ≤ k` rounds the list has `P0147.slots j` slots, a number that does not depend on the
  number `q` of letters. Rules that see fewer than `j` of them guess the target with probability at
  most `2 ^ j / q` (`P0147.guess_stage`). There are at most `1 + j * added` patterns
  (`P0147.fewPatterns_stage`).
* Let `S i` be a family of stages, and let `d` be a natural number. The domain of the class consists
  of the tests of all stages `S i` and of `d` further points. The members of the class are given by
  the concepts of all stages and by all functions from the `d` further points to `{0, 1}`. Each of
  them has the value `1` outside its own part of the domain. A concept has the value `1` at the
  tests of its stage that reject it, and also at those elements of the set of tests that do not
  occur in any list (`P0147.Pass`, `P0147.val`, `P0147.unionClass`).
* The VC-dimension of this class is `d`, if the concepts of each stage give fewer than `2 ^ m - 1`
  patterns on `m ≤ d` tests (`P0147.vcDim_unionClass`).
* For an outcome of the stage `S i`, consider the sample that consists of the tests in the list, all
  with the label `0`. The function of the target is the only member of the class that agrees with it
  (`P0147.agrees_listSample`). So a proper scheme has to find the target. A scheme that keeps fewer
  than `k` points and uses a set `I` of extra information gives finitely many rules for guessing the
  target, one for each sequence of fewer than `k` slots and each element of `I`. Their number does
  not depend on `q`. For large `q` this is impossible (`P0147.le_of_compressesProperly`).
-/

@[expose] public section

universe u v

open Finset

namespace P0147

/-! ### All rounds -/

/-- If there is a letter, then there are outcomes. -/
theorem nonempty_stage_Ω {k q : ℕ} (hq : 0 < q) : ∀ j, Nonempty (stage k q j).Ω
  | 0 => inferInstanceAs (Nonempty Unit)
  | j + 1 => by
    have h1 := nonempty_stage_Ω (k := k) hq j
    have h2 := nonempty_seed (X := (stage k q j).X)
    have h3 : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    exact inferInstanceAs (Nonempty ((stage k q j).NextΩ k q))

/-- After the first round, the list is not empty. -/
theorem nonempty_stage_T (k q j : ℕ) : Nonempty (stage k q (j + 1)).T :=
  inferInstanceAs (Nonempty (Option ((stage k q j).T × Fin 4)))

/-- The number of slots after `j` rounds. It does not depend on the number of letters. -/
def slots : ℕ → ℕ
  | 0 => 0
  | j + 1 => slots j * 4 + 1

/-- After `j` rounds there are `slots j` slots. -/
theorem card_stage_T (k q : ℕ) : ∀ j, Nat.card (stage k q j).T = slots j
  | 0 => by
    change Nat.card Empty = 0
    simp
  | j + 1 => by
    change Nat.card (Option ((stage k q j).T × Fin 4)) = slots j * 4 + 1
    rw [Finite.card_option, Nat.card_prod, card_stage_T k q j, Nat.card_fin]

/-- **The target is hard to guess.** A rule that sees the tests in fewer than `j` slots after `j`
rounds is right for at most the fraction `2 ^ j / q` of all outcomes. -/
theorem guess_stage (k q : ℕ) : ∀ j, j ≤ k → (stage k q j).Guess j (2 ^ j) q
  | 0, _ => fun _ hR => absurd hR (Nat.not_lt_zero _)
  | j + 1, hj => by
    have h := (guess_stage k q j (by omega)).next (k := k) (by omega)
    rwa [max_eq_right (by have := Nat.one_le_two_pow (n := j); omega), ← pow_succ'] at h

/-- The number of patterns that one round may add, if `ι` has `n = 12 μ` elements. -/
def added (k μ n : ℕ) : ℕ :=
  (n * (1 + n * k * (1 + n * (n + 1) ^ 4)) + n * n * (k * (n + 1))) * 2 ^ (n - μ) + 2 * 3456 ^ μ

/-- **There are few patterns.** The bound does not depend on the number `q` of letters. -/
theorem fewPatterns_stage {ι : Type*} [Fintype ι] (k q : ℕ) {μ : ℕ} (hμ : 0 < μ)
    (hι : Fintype.card ι = 12 * μ) :
    ∀ j, (stage k q j).FewPatterns ι k (1 + j * added k μ (Fintype.card ι))
  | 0 => fun ω R _ => by
    classical
    refine le_trans ?_ (Nat.le_add_right 1 _)
    refine (Set.ncard_le_one (Set.toFinite _)).2 ?_
    rintro _ ⟨h, rfl⟩ _ ⟨h', rfl⟩
    rfl
  | j + 1 => by
    classical
    have h := (fewPatterns_stage k q hμ hι j).next (q := q) (exact_stage k q j) hμ hι
    rw [Nat.succ_mul, ← add_assoc]
    exact h

/-! ### The union of several stages and of a cube -/

section Union

variable {ι : Type} (S : ι → Stage) (d : ℕ)

/-- The domain: the tests of all stages `S i`, and `d` further points. -/
abbrev Dom : Type u := ULift.{u} ((Σ i, (S i).X) ⊕ Fin d)

/-- The members of the class are given by the concepts of all stages and by all functions on the `d`
further points. -/
abbrev Con : Type := (Σ i, (S i).H) ⊕ (Fin d → Bool)

variable {S d}

/-- The test `x` of the stage `S i` as a point of the domain. -/
def tpt (i : ι) (x : (S i).X) : Dom.{u} S d := ⟨Sum.inl ⟨i, x⟩⟩

/-- One of the `d` further points. -/
def fpt (y : Fin d) : Dom.{u} S d := ⟨Sum.inr y⟩

/-- The points at which a member of the class has the value `0`. A concept of a stage has the value
`0` at those tests of this stage that occur in some list and that do not reject it. -/
inductive Pass : Con S d → Dom.{u} S d → Prop
  | test (i : ι) (h : (S i).H) (ω : (S i).Ω) (t : (S i).T) :
      ¬ (S i).rej ((S i).test ω t) h → Pass (Sum.inl ⟨i, h⟩) (tpt i ((S i).test ω t))
  | free (f : Fin d → Bool) (y : Fin d) : f y = false → Pass (Sum.inr f) (fpt y)

open Classical in
/-- The members of the class. -/
noncomputable def val (c : Con S d) (x : Dom.{u} S d) : Bool := decide (¬ Pass c x)

theorem val_eq_false {c : Con S d} {x : Dom.{u} S d} : val c x = false ↔ Pass c x := by
  simp [val]

variable (S d) in
/-- The class. -/
noncomputable def unionClass : Set (Dom.{u} S d → Bool) := Set.range val

/-- The members of the class that have the value `0` at a test of the stage `S i`. -/
theorem pass_tpt {c : Con S d} {i : ι} {ω : (S i).Ω} {t : (S i).T} :
    Pass.{u} c (tpt i ((S i).test ω t)) ↔
      ∃ h, c = Sum.inl ⟨i, h⟩ ∧ ¬ (S i).rej ((S i).test ω t) h := by
  constructor
  · generalize hx : tpt.{u} (d := d) i ((S i).test ω t) = x
    rintro (⟨i', h, ω', t', H⟩ | ⟨f, y, -⟩)
    · simp only [tpt, ULift.up.injEq, Sum.inl.injEq, Sigma.mk.injEq] at hx
      obtain ⟨rfl, hx⟩ := hx
      exact ⟨h, rfl, by rwa [eq_of_heq hx]⟩
    · simp [tpt, fpt] at hx
  · rintro ⟨h, rfl, H⟩
    exact Pass.test i h ω t H

/-- The members of the class that are given by functions on the further points. -/
theorem pass_fpt {f : Fin d → Bool} {y : Fin d} :
    Pass.{u} (S := S) (Sum.inr f) (fpt y) ↔ f y = false := by
  refine ⟨fun h => ?_, Pass.free f y⟩
  generalize hx : fpt.{u} (S := S) y = x at h
  obtain _ | ⟨_, y', H⟩ := h
  simp only [fpt, ULift.up.injEq, Sum.inr.injEq] at hx
  rwa [hx]

/-! ### The VC-dimension of the union -/

/-- The set of the `d` further points is shattered. -/
theorem shatters_free [DecidableEq (Dom.{u} S d)] :
    Shatters (unionClass.{u} S d) (univ.image fpt) := by
  intro l
  refine ⟨_, ⟨Sum.inr fun y => l (fpt y), rfl⟩, fun x hx => ?_⟩
  obtain ⟨y, -, rfl⟩ := mem_image.1 hx
  rcases h : l (fpt y) with _ | _
  · exact val_eq_false.2 (pass_fpt.2 h)
  · refine Bool.eq_true_of_not_eq_false fun h' => ?_
    exact Bool.false_ne_true ((pass_fpt.1 (val_eq_false.1 h')).symm.trans h)

/-- **The VC-dimension of the class is `d`.** If a set is shattered, then some member of the class
has the value `0` at all its points. So all points are tests of one and the same stage, or all are
further points. In the first case, the concepts of this stage give all subsets, except perhaps the
whole set, which is given by all other members of the class. -/
theorem vcDim_unionClass {m k E : ℕ} (hm : m ≤ d) (hk : 1 ≤ k) (hE : E + 1 < 2 ^ m)
    (hS : ∀ i, (S i).FewPatterns (Fin m) k E) : vcDim (unionClass.{u} S d) = d := by
  classical
  have hinj : Function.Injective (fpt.{u} (S := S) (d := d)) := fun y y' h => by
    simpa [fpt] using h
  refine vcDim_eq (fun B hB => ?_) _ shatters_free (by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin])
  by_contra hBd
  push Not at hBd
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := hB fun _ => false
  rcases c with ⟨i, h⟩ | f
  · -- all points are tests of the stage `S i`
    obtain ⟨B', hB', hcard⟩ := exists_subset_card_eq (hm.trans hBd.le)
    let φ : Fin m ≃ B' := (B'.equivFinOfCardEq hcard).symm
    have H : ∀ a : Fin m, ∃ ω t, (φ a : Dom.{u} S d) = tpt i ((S i).test ω t) := fun a => by
      have h1 := val_eq_false.1 (hc _ (hB' (φ a).2))
      generalize ((φ a : B') : Dom.{u} S d) = x at h1
      obtain ⟨_, _, ω, t, -⟩ | _ := h1
      exact ⟨ω, t, rfl⟩
    choose ω t hωt using H
    have h1 := hS i ω (fun a => {t a}) fun a => by simpa using hk
    have h2 : (Set.univ : Set (Finset (Fin m))) ⊆ (Set.range fun h : (S i).H =>
        ({a | (S i).Hit (ω a) {t a} h} : Finset (Fin m))) ∪ {univ} := by
      intro D _
      obtain ⟨_, ⟨c', rfl⟩, hc'⟩ := hB fun x => decide (∃ a ∈ D, (φ a : Dom.{u} S d) = x)
      have h3 : ∀ a, a ∈ D ↔ ¬ Pass c' (tpt i ((S i).test (ω a) (t a))) := fun a => by
        have h4 := hc' _ (hB' (φ a).2)
        rw [← hωt, ← val_eq_false, h4]
        simp only [decide_eq_false_iff_not, not_not]
        refine ⟨fun h => ⟨a, h, rfl⟩, fun ⟨a', ha', h⟩ => ?_⟩
        rwa [← φ.injective (Subtype.ext h)]
      by_cases hc : ∃ h', c' = Sum.inl ⟨i, h'⟩
      · obtain ⟨h', rfl⟩ := hc
        refine Or.inl ⟨h', ?_⟩
        ext a
        rw [h3, pass_tpt]
        simp [Stage.Hit]
      · refine Or.inr (eq_univ_of_forall fun a => (h3 a).2 fun h => hc ?_)
        obtain ⟨h', hh', -⟩ := pass_tpt.1 h
        exact ⟨h', hh'⟩
    have h3 := (Set.ncard_le_ncard h2 (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin,
      Set.ncard_singleton] at h3
    omega
  · -- all points are further points
    have h1 : B ⊆ univ.image fpt := fun x hx => by
      have h2 := val_eq_false.1 (hc x hx)
      obtain _ | ⟨_, y, -⟩ := h2
      exact mem_image_of_mem _ (mem_univ y)
    have h2 := (card_le_card h1).trans card_image_le
    rw [card_univ, Fintype.card_fin] at h2
    omega

/-! ### The lower bound -/

/-- The sample that consists of the tests in the list for the outcome `ω`, all with the label
`0`. -/
noncomputable def listSample (i : ι) (ω : (S i).Ω) : Finset (Dom.{u} S d × Bool) :=
  (Set.toFinite (Set.range fun t : (S i).T =>
    ((tpt i ((S i).test ω t), false) : Dom.{u} S d × Bool))).toFinset

theorem mem_listSample {i : ι} {ω : (S i).Ω} {p : Dom.{u} S d × Bool} :
    p ∈ listSample i ω ↔ ∃ t, (tpt i ((S i).test ω t), false) = p := by
  simp [listSample]

/-- Exactly one member of the class agrees with this sample, the one of the target. -/
theorem agrees_listSample {i : ι} (hs : (S i).Exact) [Nonempty (S i).T] {ω : (S i).Ω}
    {c : Con S d} :
    Agrees (val.{u} c) (listSample i ω) ↔ c = Sum.inl ⟨i, (S i).target ω⟩ := by
  constructor
  · intro H
    have h1 : ∀ t, ∃ h, c = Sum.inl ⟨i, h⟩ ∧ ¬ (S i).rej ((S i).test ω t) h := fun t =>
      pass_tpt.1 (val_eq_false.1 (H _ (mem_listSample.2 ⟨t, rfl⟩)))
    obtain ⟨h, rfl, -⟩ := h1 (Classical.arbitrary _)
    by_contra hne
    obtain ⟨t, ht, -⟩ := hs.existsUnique ω h fun h' => hne (by rw [h'])
    obtain ⟨h', hh', h2⟩ := h1 t
    simp only [Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hh'
    exact h2 (hh' ▸ ht)
  · rintro rfl p hp
    obtain ⟨t, rfl⟩ := mem_listSample.1 hp
    exact val_eq_false.2 (pass_tpt.2 ⟨_, rfl, hs.not_rej_target ω t⟩)

/-- If `q` is large in comparison with the number of sequences of fewer than `k` slots and with the
number of elements of `I`, then a proper scheme has to keep at least `k` points, already for the
samples with all labels `0` that agree with exactly one member of the class. Otherwise one of the
finitely many rules "look at the tests in these slots, and apply the reconstruction map" would be
right too often. -/
theorem le_of_compressesProperly {i : ι} (hs : (S i).Exact) [Nonempty (S i).T]
    [Nonempty (S i).Ω] {k C q n : ℕ} (hG : (S i).Guess k C q) (hn : Nat.card (S i).T = n)
    {I : Type v} [Finite I] (hq : Nat.card ({l : List (Fin n) // l.length < k} × I) * C < q)
    {K : ℕ} {κ : Finset (Dom.{u} S d × Bool) → List (Dom.{u} S d × Bool) × I}
    {ρ : List (Dom.{u} S d × Bool) → I → Dom.{u} S d → Bool}
    (h : ∀ B, (∀ p ∈ B, p.2 = false) → (∃! c, c ∈ unionClass S d ∧ Agrees c B) →
      CompressesProperly (unionClass S d) K κ ρ B) : k ≤ K := by
  classical
  by_contra hK
  push Not at hK
  have hfin : Finite {l : List (Fin n) // l.length < k} := (List.finite_length_lt _ k).to_subtype
  let e : (S i).T ≃ Fin n := Finite.equivFinOfCardEq hn
  let ω₀ : (S i).Ω := Classical.arbitrary _
  -- the rules
  let lst (l : List (Fin n)) (ω : (S i).Ω) : List (Dom.{u} S d × Bool) :=
    l.map fun a => (tpt i ((S i).test ω (e.symm a)), false)
  let g (c : {l : List (Fin n) // l.length < k} × I) (ω : (S i).Ω) : (S i).H :=
    if h : ∃ h, ρ (lst c.1.1 ω) c.2 = val (Sum.inl ⟨i, h⟩) then h.choose else (S i).target ω₀
  have hg : ∀ c, q * {ω | g c ω = (S i).target ω}.ncard ≤ C * Nat.card (S i).Ω := by
    refine fun c => hG (c.1.1.map e.symm).toFinset ((List.toFinset_card_le _).trans_lt
      (by simpa using c.1.2)) (g c) fun ω ω' h => ?_
    have : lst c.1.1 ω = lst c.1.1 ω' := List.map_congr_left fun a ha => by
      rw [h _ (List.mem_toFinset.2 (List.mem_map_of_mem ha))]
    simp only [g, this]
  -- one of them is right
  have hright : ∀ ω, ∃ c, g c ω = (S i).target ω := by
    intro ω
    have h0 : Agrees (val.{u} (d := d) (Sum.inl ⟨i, (S i).target ω⟩)) (listSample i ω) :=
      (agrees_listSample hs).2 rfl
    have huniq : ∃! c, c ∈ unionClass.{u} S d ∧ Agrees c (listSample i ω) := by
      refine ⟨_, ⟨⟨_, rfl⟩, h0⟩, ?_⟩
      rintro _ ⟨⟨c, rfl⟩, hc⟩
      rw [(agrees_listSample hs).1 hc]
    obtain ⟨h1, h2, h3, h4⟩ := h (listSample i ω) (fun p hp => by
      obtain ⟨t, rfl⟩ := mem_listSample.1 hp; rfl) huniq
    have h5 := huniq.unique ⟨h3, h4⟩ ⟨⟨_, rfl⟩, h0⟩
    obtain ⟨l, hl⟩ : (κ (listSample i ω)).1 ∈ Set.range (List.map fun t : (S i).T =>
        ((tpt i ((S i).test ω t), false) : Dom.{u} S d × Bool)) := by
      rw [Set.range_list_map]
      exact fun p hp => mem_listSample.1 (h1 p hp)
    have h6 : lst (l.map e) ω = (κ (listSample i ω)).1 := by
      rw [← hl]; simp [lst, Function.comp_def]
    have h7 : ∃ h, ρ (lst (l.map e) ω) (κ (listSample i ω)).2 = val (Sum.inl ⟨i, h⟩) :=
      ⟨(S i).target ω, by rw [h6, h5]⟩
    refine ⟨(⟨l.map e, ?_⟩, (κ (listSample i ω)).2), ?_⟩
    · have := congrArg List.length hl
      rw [List.length_map] at this ⊢
      omega
    · simp only [g, dite_eq_left h7]
      have h8 := h7.choose_spec
      generalize h7.choose = h' at h8 ⊢
      rw [h6, h5] at h8
      have h9 := (agrees_listSample hs).1 (h8 ▸ h0)
      simpa using h9
  choose c hc using hright
  have h1 : Nat.card (S i).Ω ≤ {p : ({l : List (Fin n) // l.length < k} × I) × (S i).Ω |
      g p.1 p.2 = (S i).target p.2}.ncard := by
    rw [← Set.ncard_univ]
    exact Set.ncard_le_ncard_of_injOn (fun ω => (c ω, ω)) (fun ω _ => hc ω)
      (fun _ _ _ _ h => (Prod.mk.inj h).2) (Set.toFinite _)
  have h2 := mul_ncard_le_of_left (P := {p : ({l : List (Fin n) // l.length < k} × I) × (S i).Ω |
      g p.1 p.2 = (S i).target p.2}) hg
  rw [Nat.card_prod _ (S i).Ω] at h2
  have h3 : 0 < Nat.card (S i).Ω := Nat.card_pos
  have h4 := (Nat.mul_le_mul_left q h1).trans h2
  rw [← mul_assoc, mul_comm C] at h4
  exact absurd (Nat.le_of_mul_le_mul_right h4 h3) (not_le.2 hq)

end Union

end P0147
