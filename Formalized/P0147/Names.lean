module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Names and displays

This file contains the combinatorial idea by which the tests are hidden. (S. Hanneke and A. Shaeiri,
*Proper sample compression requires exponential size*, arXiv:2612.44200, Section 2.1.)

Let `X` be a finite set with a group structure and a linear order. In the application, `X` is the
set of the tests of one stage of the construction, see `Formalized.P0147.Stage`.

* A *path* `(u, v, r)` consists of two functions `u` and `v` from `X` to `X` and of a marked index
  `r`. The *name* with index `i` on this path shows the index `i`, the values of `v` up to `i`, and
  the values of `u` from `i` on (`P0147.pt`). Its *colour* is the element `v i + u i` of `X`
  (`P0147.col`).
* Let `f` be a name that is different from the name with the marked index. Then exactly one of the
  following holds: `f` lies on the path and has a smaller index, `f` lies on the path and has a
  larger index, or `f` does not lie on the path. Each of these three properties of `f` depends only
  on a part of the path, the *displays* `1`, `2` and `3` (`P0147.disp`, `P0147.kind`,
  `P0147.kind_congr`).
* A *seed* is a path whose marked index is the first one with the colour `0`. A seed and an element
  `x` of `X` give a path whose marked index is the first one with the colour `x` (`P0147.shift`). If
  the seed is chosen at random, then each of the displays `1`, `2` and `3` alone says little about
  `x`: every set of displays is at most twice as likely as for a random path
  (`P0147.card_disp_le`; this is Lemma 3 of the source).
* Finitely many paths divide the names into few classes: `m` paths give at most
  `1 + m (m + 1) ^ 4` classes (`P0147.ncard_kinds_le`). This is used for the bound of the
  VC-dimension.
-/

@[expose] public section

namespace P0147

/-! ### Two elementary lemmas on finite sets -/

/-- If the values of `F` are determined by a code in a finite type, then `F` has at most as many
values as there are codes. -/
theorem ncard_range_le_of_code {α β γ : Type*} [Fintype γ] (F : α → β) (c : α → γ)
    (h : ∀ a a', c a = c a' → F a = F a') : (Set.range F).ncard ≤ Fintype.card γ := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective (fun b : Set.range F => c b.2.choose) fun b b' hb => ?_
  have := h _ _ hb
  rw [b.2.choose_spec, b'.2.choose_spec] at this
  exact Subtype.ext this

/-- A monotone family of finite sets, indexed by a linear order, is determined by the
cardinalities. -/
theorem eq_of_card_eq_of_monotone {α ι : Type*} [LinearOrder α] {F : α → Finset ι}
    (hF : Monotone F) {a b : α} (h : (F a).card = (F b).card) : F a = F b := by
  rcases le_total a b with hab | hab
  · exact Finset.eq_of_subset_of_card_le (hF hab) h.ge
  · exact (Finset.eq_of_subset_of_card_le (hF hab) h.le).symm

/-- The same for an antitone family. -/
theorem eq_of_card_eq_of_antitone {α ι : Type*} [LinearOrder α] {F : α → Finset ι}
    (hF : Antitone F) {a b : α} (h : (F a).card = (F b).card) : F a = F b := by
  rcases le_total a b with hab | hab
  · exact (Finset.eq_of_subset_of_card_le (hF hab) h.le).symm
  · exact Finset.eq_of_subset_of_card_le (hF hab) h.ge

/-! ### Names and displays -/

/-- An index in `X` and two functions from `X` to `X`. The names and the displays are of this
form. -/
abbrev Datum (X : Type) : Type := X × (X → X) × (X → X)

/-- A *path* `(u, v, r)` consists of two functions `u` and `v` from `X` to `X` and of a marked index
`r`. -/
abbrev Path (X : Type) : Type := (X → X) × (X → X) × X

variable {X : Type} [AddCommGroup X] [LinearOrder X]

/-- The *name* with index `i` on the path of `u` and `v`. It shows the values of `v` up to `i` and
the values of `u` from `i` on. -/
def pt (u v : X → X) (i : X) : Datum X :=
  (i, fun l => if l ≤ i then v l else 0, fun l => if i ≤ l then u l else 0)

/-- The *colour* `v i + u i` of a name with index `i`. -/
def col (f : Datum X) : X := f.2.1 f.1 + f.2.2 f.1

/-- The four *displays* of the path `(u, v, r)`. The display `0` is the name with the marked index
`r`. The displays `1` and `2` show `r` and the names with a smaller and with a larger index,
respectively. The display `3` shows all names of the path, but not `r`. A part that is not shown is
replaced by `0`. So the display `1` does not show `v r`, and the display `2` does not show `u r`. -/
def disp (κ : Fin 4) (p : Path X) : Datum X :=
  match κ with
  | 0 => pt p.1 p.2.1 p.2.2
  | 1 => (p.2.2, fun l => if l < p.2.2 then p.2.1 l else 0, p.1)
  | 2 => (p.2.2, p.2.1, fun l => if p.2.2 < l then p.1 l else 0)
  | 3 => (0, p.2.1, p.1)

open Classical in
/-- The *kind* of a name `f` with respect to the path `(u, v, r)`. It is `0` if `f` is the name with
the marked index `r`, it is `1` or `2` if `f` is a name on the path with a smaller or with a larger
index, and it is `3` if `f` does not lie on the path. -/
noncomputable def kind (p : Path X) (f : Datum X) : Fin 4 :=
  if f = pt p.1 p.2.1 f.1 then if f.1 = p.2.2 then 0 else if f.1 < p.2.2 then 1 else 2 else 3

theorem kind_eq_zero_iff {p : Path X} {f : Datum X} : kind p f = 0 ↔ f = disp 0 p := by
  unfold kind
  constructor
  · intro h
    split_ifs at h with h1 h2 h3
    · rw [h1, h2]; rfl
    all_goals exact absurd h (by decide)
  · rintro rfl
    simp [disp, pt]

theorem kind_eq_one_iff {p : Path X} {f : Datum X} :
    kind p f = 1 ↔ f = pt p.1 p.2.1 f.1 ∧ f.1 < p.2.2 := by
  unfold kind
  constructor
  · intro h
    split_ifs at h with h1 h2 h3
    · exact absurd h (by decide)
    · exact ⟨h1, h3⟩
    all_goals exact absurd h (by decide)
  · rintro ⟨h1, h2⟩
    rw [ite_eq_left h1, ite_eq_right h2.ne, ite_eq_left h2]

theorem kind_eq_two_iff {p : Path X} {f : Datum X} :
    kind p f = 2 ↔ f = pt p.1 p.2.1 f.1 ∧ p.2.2 < f.1 := by
  unfold kind
  constructor
  · intro h
    split_ifs at h with h1 h2 h3
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact ⟨h1, lt_of_le_of_ne (not_lt.1 h3) (Ne.symm h2)⟩
    · exact absurd h (by decide)
  · rintro ⟨h1, h2⟩
    rw [ite_eq_left h1, ite_eq_right h2.ne', ite_eq_right h2.not_gt]

theorem kind_eq_three_iff {p : Path X} {f : Datum X} :
    kind p f = 3 ↔ f ≠ pt p.1 p.2.1 f.1 := by
  unfold kind
  constructor
  · intro h
    split_ifs at h with h1 h2 h3
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact h1
  · intro h1
    rw [ite_eq_right h1]

/-- The name with index `i` depends only on the values of `v` up to `i` and on the values of `u`
from `i` on. -/
theorem pt_eq_pt_iff {u v u' v' : X → X} {i : X} :
    pt u v i = pt u' v' i ↔ (∀ l ≤ i, v l = v' l) ∧ ∀ l, i ≤ l → u l = u' l := by
  simp only [pt, Prod.mk.injEq, true_and, funext_iff]
  refine and_congr (forall_congr' fun l => ?_) (forall_congr' fun l => ?_)
  · by_cases h : l ≤ i <;> simp [h]
  · by_cases h : i ≤ l <;> simp [h]

/-- The display of kind `κ` determines which names have the kind `κ`. -/
theorem kind_congr {κ : Fin 4} {p p' : Path X} (h : disp κ p = disp κ p') (f : Datum X) :
    kind p f = κ ↔ kind p' f = κ := by
  obtain ⟨u, v, r⟩ := p
  obtain ⟨u', v', r'⟩ := p'
  fin_cases κ
  · refine kind_eq_zero_iff.trans (Iff.trans ?_ kind_eq_zero_iff.symm)
    rw [show disp 0 _ = disp 0 _ from h]
  · obtain ⟨rfl, hv, rfl⟩ : r = r' ∧ _ ∧ u = u' := by simpa [disp] using h
    refine kind_eq_one_iff.trans (Iff.trans ?_ kind_eq_one_iff.symm)
    refine and_congr_left fun hf => ?_
    rw [pt_eq_pt_iff.2 ⟨fun l hl => ?_, fun _ _ => rfl⟩]
    simpa [hl.trans_lt hf] using congrFun hv l
  · obtain ⟨rfl, rfl, hu⟩ : r = r' ∧ v = v' ∧ _ := by simpa [disp] using h
    refine kind_eq_two_iff.trans (Iff.trans ?_ kind_eq_two_iff.symm)
    refine and_congr_left fun hf => ?_
    rw [pt_eq_pt_iff.2 ⟨fun _ _ => rfl, fun l hl => ?_⟩]
    simpa [lt_of_lt_of_le hf hl] using congrFun hu l
  · obtain ⟨rfl, rfl⟩ : v = v' ∧ u = u' := by simpa [disp] using h
    exact kind_eq_three_iff.trans (kind_eq_three_iff (p := (u, v, r'))).symm

/-! ### Seeds -/

/-- A path is a *seed* if the marked index is the first one with the colour `0`. -/
def IsSeed (p : Path X) : Prop :=
  p.2.1 p.2.2 + p.1 p.2.2 = 0 ∧ ∀ i < p.2.2, p.2.1 i + p.1 i ≠ 0

/-- The type of all seeds. -/
abbrev Seed (X : Type) [AddCommGroup X] [LinearOrder X] : Type := {p : Path X // IsSeed p}

/-- A seed gives for every colour `x` a path whose marked index is the first one with the
colour `x`. -/
def shift (x : X) (θ : Seed X) : Path X := (θ.1.1, fun i => θ.1.2.1 i + x, θ.1.2.2)

/-- The colour of the name with the marked index is `x`. -/
theorem col_disp_zero (x : X) (θ : Seed X) : col (disp 0 (shift x θ)) = x := by
  have := θ.2.1
  simp only [col, disp, pt, shift, le_refl, ↓reduceIte]
  rw [add_right_comm, this, zero_add]

/-- No smaller index has the colour `x`. -/
theorem shift_first (x : X) (θ : Seed X) {i : X} (hi : i < (shift x θ).2.2) :
    (shift x θ).2.1 i + (shift x θ).1 i ≠ x := by
  have := θ.2.2 i hi
  simp only [shift]
  rwa [add_right_comm, Ne, add_eq_right]

theorem shift_color (x : X) (θ : Seed X) :
    (shift x θ).2.1 (shift x θ).2.2 + (shift x θ).1 (shift x θ).2.2 = x := by
  have := θ.2.1
  simp only [shift]
  rw [add_right_comm, this, zero_add]

theorem shift_injective (x : X) : Function.Injective (shift x) := by
  rintro ⟨⟨u, v, r⟩, h⟩ ⟨⟨u', v', r'⟩, h'⟩ H
  simp only [shift, Prod.mk.injEq, funext_iff, add_left_inj] at H
  simp only [Subtype.mk.injEq, Prod.mk.injEq, funext_iff]
  exact H

/-- A change of a path which the display `κ` does not show. In the display `1`, the value `v r` can
be replaced, in the display `2` the value `u r`, and in the display `3` the marked index. -/
def rep (κ : Fin 4) (g : X) (p : Path X) : Path X :=
  match κ with
  | 0 => p
  | 1 => (p.1, Function.update p.2.1 p.2.2 g, p.2.2)
  | 2 => (Function.update p.1 p.2.2 g, p.2.1, p.2.2)
  | 3 => (p.1, p.2.1, g)

theorem disp_rep {κ : Fin 4} (hκ : κ ≠ 0) (g : X) (p : Path X) :
    disp κ (rep κ g p) = disp κ p := by
  fin_cases κ
  · exact absurd rfl hκ
  · refine Prod.ext rfl (Prod.ext (_root_.funext fun l => ?_) rfl)
    change (if l < p.2.2 then Function.update p.2.1 p.2.2 g l else 0) =
      if l < p.2.2 then p.2.1 l else 0
    split_ifs with h
    · exact Function.update_of_ne h.ne _ _
    · rfl
  · refine Prod.ext rfl (Prod.ext rfl (_root_.funext fun l => ?_))
    change (if p.2.2 < l then Function.update p.1 p.2.2 g l else 0) =
      if p.2.2 < l then p.1 l else 0
    split_ifs with h
    · exact Function.update_of_ne h.ne' _ _
    · rfl
  · rfl

/-- The colour of the marked name determines the values that were replaced. In the case `κ = 3` we
use that the marked index is the first one with this colour. -/
theorem rep_injective {κ : Fin 4} (hκ : κ ≠ 0) (x : X) :
    Function.Injective fun q : X × Seed X => rep κ q.1 (shift x q.2) := by
  rintro ⟨g, θ⟩ ⟨g', θ'⟩ (h : rep κ g (shift x θ) = rep κ g' (shift x θ'))
  suffices H : g = g' ∧ shift x θ = shift x θ' by
    rw [H.1, shift_injective x H.2]
  have h1 := shift_color x θ
  have h2 := shift_color x θ'
  have h3 := fun i => shift_first x θ (i := i)
  have h4 := fun i => shift_first x θ' (i := i)
  generalize shift x θ = p at *
  generalize shift x θ' = p' at *
  obtain ⟨u, v, r⟩ := p
  obtain ⟨u', v', r'⟩ := p'
  dsimp only at h1 h2 h3 h4
  fin_cases κ
  · exact absurd rfl hκ
  · obtain ⟨rfl, hv, rfl⟩ : u = u' ∧ Function.update v r g = Function.update v' r' g' ∧ r = r' := by
      simpa [rep] using h
    refine ⟨by simpa using congrFun hv r, ?_⟩
    have : v = v' := _root_.funext fun l => by
      by_cases hl : l = r
      · rw [hl, eq_sub_of_add_eq h1, eq_sub_of_add_eq h2]
      · simpa [hl] using congrFun hv l
    rw [this]
  · obtain ⟨hu, rfl, rfl⟩ : Function.update u r g = Function.update u' r' g' ∧ v = v' ∧ r = r' := by
      simpa [rep] using h
    refine ⟨by simpa using congrFun hu r, ?_⟩
    have : u = u' := _root_.funext fun l => by
      by_cases hl : l = r
      · rw [hl, eq_sub_of_add_eq' h1, eq_sub_of_add_eq' h2]
      · simpa [hl] using congrFun hu l
    rw [this]
  · obtain ⟨rfl, rfl, rfl⟩ : u = u' ∧ v = v' ∧ g = g' := by simpa [rep] using h
    rcases lt_trichotomy r r' with hr | rfl | hr
    · exact absurd h1 (h4 r hr)
    · exact ⟨rfl, rfl⟩
    · exact absurd h2 (h3 r' hr)

theorem two_mul_pow_le (n : ℕ) : 2 * n ^ (n + 1) ≤ (n + 1) ^ (n + 1) := by
  have key : ∀ a : ℕ, n ^ a * (n + a) ≤ n * (n + 1) ^ a := fun a => by
    induction a with
    | zero => simp
    | succ a ih =>
      calc n ^ (a + 1) * (n + (a + 1)) = n ^ a * (n * (n + a + 1)) := by ring
        _ ≤ n ^ a * ((n + a) * (n + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
        _ = n ^ a * (n + a) * (n + 1) := by ring
        _ ≤ n * (n + 1) ^ a * (n + 1) := by gcongr
        _ = n * (n + 1) ^ (a + 1) := by ring
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine Nat.le_of_mul_le_mul_left ((?_ : _ ≤ _).trans (key (n + 1))) hn
    calc n * (2 * n ^ (n + 1)) = n ^ (n + 1) * (n + n) := by ring
      _ ≤ n ^ (n + 1) * (n + (n + 1)) := by gcongr; omega

/-- For at least half of all pairs `(u, v)`, some index has the colour `0`. So there are at least
half as many seeds as pairs. -/
theorem card_path_le [Fintype X] [Fintype (Seed X)] :
    Fintype.card (Path X) ≤ 2 * Fintype.card X * Fintype.card (Seed X) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card X = n + 1 :=
    ⟨Fintype.card X - 1, by have := Fintype.card_pos (α := X); omega⟩
  -- the pairs with and without an index of colour `0`
  let A : Finset ((X → X) × (X → X)) := Finset.univ.filter fun q => ∃ i, q.2 i + q.1 i = 0
  let B : Finset ((X → X) × (X → X)) := Finset.univ.filter fun q => ¬ ∃ i, q.2 i + q.1 i = 0
  have hAB : A.card + B.card = Fintype.card ((X → X) × (X → X)) :=
    Finset.card_filter_add_card_filter_not _
  have hA : A.card ≤ Fintype.card (Seed X) := by
    have H : ∀ q : A, ∃ r, IsSeed (q.1.1, q.1.2, r) := fun q => by
      obtain ⟨i, hi⟩ := (Finset.mem_filter.1 q.2).2
      obtain ⟨r, hr, hr'⟩ := Finset.exists_min_image
        (Finset.univ.filter fun i => q.1.2 i + q.1.1 i = 0) id ⟨i, by simpa using hi⟩
      refine ⟨r, (Finset.mem_filter.1 hr).2, fun j hj hj' => ?_⟩
      exact absurd (hr' j (by simpa using hj')) (not_le.2 hj)
    choose r hr using H
    rw [← Fintype.card_coe A]
    refine Fintype.card_le_of_injective (fun q : A => (⟨(q.1.1, q.1.2, r q), hr q⟩ : Seed X)) ?_
    intro q q' h
    have h' := congrArg Subtype.val h
    simp only [Prod.mk.injEq] at h'
    exact Subtype.ext (Prod.ext h'.1 h'.2.1)
  have hB : B.card ≤ (n + 1) ^ (n + 1) * n ^ (n + 1) := by
    have : B ⊆ Finset.univ.biUnion fun u : X → X =>
        (Fintype.piFinset fun i => Finset.univ.erase (-u i)).image (Prod.mk u) := by
      rintro ⟨u, v⟩ h
      refine Finset.mem_biUnion.2 ⟨u, Finset.mem_univ _, Finset.mem_image.2 ⟨v, ?_, rfl⟩⟩
      refine Fintype.mem_piFinset.2 fun i => Finset.mem_erase.2 ⟨fun hi => ?_, Finset.mem_univ _⟩
      exact (Finset.mem_filter.1 h).2 ⟨i, by simp [hi]⟩
    refine (Finset.card_le_card this).trans ((Finset.card_biUnion_le_card_mul _ _ (n ^ (n + 1))
      fun u _ => Finset.card_image_le.trans ?_).trans ?_)
    · simp [Fintype.card_piFinset, Finset.card_erase_of_mem, hn]
    · simp [hn]
  have h1 := two_mul_pow_le n
  have h2 : Fintype.card ((X → X) × (X → X)) = (n + 1) ^ (n + 1) * (n + 1) ^ (n + 1) := by
    simp [hn]
  have h3 : Fintype.card (Path X) = (n + 1) ^ (n + 1) * (n + 1) ^ (n + 1) * (n + 1) := by
    simp [hn, mul_assoc]
  have h4 : (n + 1) ^ (n + 1) * (n + 1) ^ (n + 1) ≤ 2 * Fintype.card (Seed X) := by
    have : 2 * ((n + 1) ^ (n + 1) * n ^ (n + 1)) ≤ (n + 1) ^ (n + 1) * (n + 1) ^ (n + 1) := by
      calc _ = (n + 1) ^ (n + 1) * (2 * n ^ (n + 1)) := by ring
        _ ≤ _ := by gcongr
    omega
  rw [h3, hn]
  calc _ ≤ 2 * Fintype.card (Seed X) * (n + 1) := by gcongr
    _ = _ := by ring

theorem nonempty_seed [Finite X] : Nonempty (Seed X) := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite (Seed X)
  have h1 := card_path_le (X := X)
  have h2 : 0 < Fintype.card (Path X) := Fintype.card_pos
  rw [← Fintype.card_pos_iff]
  by_contra h
  rw [Nat.eq_zero_of_not_pos h, mul_zero] at h1
  omega

/-- Each of the displays `1`, `2` and `3` alone says little about the colour: for a path that comes
from a random seed and the colour `x`, every set of displays is at most twice as likely as for a
random path. -/
theorem card_disp_le [Finite X] {κ : Fin 4} (hκ : κ ≠ 0) (x : X) (Y : Datum X → Prop) :
    Nat.card (Path X) * {θ : Seed X | Y (disp κ (shift x θ))}.ncard ≤
      2 * Nat.card (Seed X) * {p : Path X | Y (disp κ p)}.ncard := by
  have h1 : Nat.card X * {θ : Seed X | Y (disp κ (shift x θ))}.ncard ≤
      {p : Path X | Y (disp κ p)}.ncard := by
    rw [← Set.ncard_univ, ← Set.ncard_prod]
    refine Set.ncard_le_ncard_of_injOn (fun q => rep κ q.1 (shift x q.2)) (fun q hq => ?_)
      (rep_injective hκ x).injOn (Set.toFinite _)
    have hq' : Y (disp κ (shift x q.2)) := hq.2
    simpa only [Set.mem_ofPred_eq, disp_rep hκ] using hq'
  have h2 : Nat.card (Path X) ≤ 2 * Nat.card X * Nat.card (Seed X) := by
    have := Fintype.ofFinite X
    have := Fintype.ofFinite (Seed X)
    simpa only [Nat.card_eq_fintype_card] using card_path_le (X := X)
  calc _ ≤ 2 * Nat.card X * Nat.card (Seed X) *
        {θ : Seed X | Y (disp κ (shift x θ))}.ncard := by gcongr
    _ = 2 * Nat.card (Seed X) *
        (Nat.card X * {θ : Seed X | Y (disp κ (shift x θ))}.ncard) := by ring
    _ ≤ _ := by gcongr

/-! ### Finitely many paths divide the names into few classes -/

/-- The kind of the name with index `l` on the path of `u` and `v`. -/
theorem kind_pt (p : Path X) (u v : X → X) (l : X) [Decidable ((∀ j ≤ l, p.2.1 j = v j) ∧
    ∀ j, l ≤ j → p.1 j = u j)] : kind p (pt u v l) =
      if (∀ j ≤ l, p.2.1 j = v j) ∧ ∀ j, l ≤ j → p.1 j = u j then
        if l ≤ p.2.2 then if l < p.2.2 then 1 else 0 else 2
      else 3 := by
  split_ifs with h1 h2 h3
  · exact kind_eq_one_iff.2 ⟨(pt_eq_pt_iff.2 h1).symm, h3⟩
  · obtain rfl := le_antisymm h2 (not_lt.1 h3)
    exact kind_eq_zero_iff.2 (pt_eq_pt_iff.2 h1).symm
  · exact kind_eq_two_iff.2 ⟨(pt_eq_pt_iff.2 h1).symm, not_le.1 h2⟩
  · exact kind_eq_three_iff.2 fun h => h1 (pt_eq_pt_iff.1 h.symm)

/-- Let `p i` be finitely many paths. Two names are in the same class if they have the same kind
with respect to each of these paths. The number of classes is bounded by a polynomial in the number
of paths. For a name with index `l` on the path `p i₀`, the class depends only on `i₀` and on four
sets of indices `i`, each of which is monotone or antitone in `l`. -/
theorem ncard_kinds_le {ι : Type*} [Fintype ι] (p : ι → Path X) :
    (Set.range fun (f : Datum X) (i : ι) => kind (p i) f).ncard ≤
      1 + Fintype.card ι * (Fintype.card ι + 1) ^ 4 := by
  classical
  let A (i₀ : ι) (l : X) : Finset ι :=
    Finset.univ.filter fun i => ∀ j ≤ l, (p i).2.1 j = (p i₀).2.1 j
  let A' (i₀ : ι) (l : X) : Finset ι :=
    Finset.univ.filter fun i => ∀ j, l ≤ j → (p i).1 j = (p i₀).1 j
  let R (l : X) : Finset ι := Finset.univ.filter fun i => l ≤ (p i).2.2
  let R' (l : X) : Finset ι := Finset.univ.filter fun i => l < (p i).2.2
  have hA : ∀ i₀, Antitone (A i₀) := fun i₀ l l' hl i hi => by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact fun j hj => hi j (hj.trans hl)
  have hA' : ∀ i₀, Monotone (A' i₀) := fun i₀ l l' hl i hi => by
    simp only [A', Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact fun j hj => hi j (hl.trans hj)
  have hR : Antitone R := fun l l' hl i hi => by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hl.trans hi
  have hR' : Antitone R' := fun l l' hl i hi => by
    simp only [R', Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hl.trans_lt hi
  have hlt : ∀ s : Finset ι, s.card < Fintype.card ι + 1 := fun s =>
    Nat.lt_succ_of_le (Finset.card_le_univ s)
  let N := Fintype.card ι + 1
  let c : Datum X → Option (ι × Fin N × Fin N × Fin N × Fin N) := fun f =>
    if h : ∃ i, kind (p i) f ≠ 3 then
      some (h.choose, ⟨_, hlt (A h.choose f.1)⟩, ⟨_, hlt (A' h.choose f.1)⟩, ⟨_, hlt (R f.1)⟩,
        ⟨_, hlt (R' f.1)⟩)
    else none
  have hcard : Fintype.card (Option (ι × Fin N × Fin N × Fin N × Fin N)) =
      1 + Fintype.card ι * (Fintype.card ι + 1) ^ 4 := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, N]; ring
  rw [← hcard]
  refine ncard_range_le_of_code _ c fun f f' hc => _root_.funext fun i => ?_
  by_cases h : ∃ i, kind (p i) f ≠ 3 <;> by_cases h' : ∃ i, kind (p i) f' ≠ 3
  · have hf : f = pt (p h.choose).1 (p h.choose).2.1 f.1 := by
      have := h.choose_spec; rwa [Ne, kind_eq_three_iff, not_not] at this
    have hf' : f' = pt (p h'.choose).1 (p h'.choose).2.1 f'.1 := by
      have := h'.choose_spec; rwa [Ne, kind_eq_three_iff, not_not] at this
    simp only [c, dite_eq_left h, dite_eq_left h', Option.some.injEq, Prod.mk.injEq,
      Fin.mk.injEq] at hc
    obtain ⟨h0, h1, h2, h3, h4⟩ := hc
    rw [← h0] at h1 h2 hf'
    generalize h.choose = i₀ at h1 h2 hf hf'
    replace h1 := eq_of_card_eq_of_antitone (hA i₀) h1
    replace h2 := eq_of_card_eq_of_monotone (hA' i₀) h2
    replace h3 := eq_of_card_eq_of_antitone hR h3
    replace h4 := eq_of_card_eq_of_antitone hR' h4
    have k1 := congrArg (i ∈ ·) h1
    have k2 := congrArg (i ∈ ·) h2
    have k3 := congrArg (i ∈ ·) h3
    have k4 := congrArg (i ∈ ·) h4
    simp only [A, A', R, R', Finset.mem_filter, Finset.mem_univ, true_and] at k1 k2 k3 k4
    change kind (p i) f = kind (p i) f'
    rw [hf, hf', kind_pt, kind_pt]
    simp only [k1, k2, k3, k4]
  · simp [c, h, h'] at hc
  · simp [c, h, h'] at hc
  · push Not at h h'
    rw [h i, h' i]

end P0147
