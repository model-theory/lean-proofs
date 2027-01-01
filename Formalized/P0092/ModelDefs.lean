module

public import Formalized.P0092.Basic
public import Formalized.P0092.TowerDef
public import Mathlib.ModelTheory.Ultraproducts

/-!
# P0092: the ultrapower, branches, generators and hulls

Let `𝒯` be a tower of stages (`P0092.Tower`). In this file we define the objects from which the
model in part (III) of the proof (`P0092.exists_model`) is made.

* `P0092.HyperNat`: the ultrapower of `ℕ` with respect to the ultrafilter `𝒰`. It satisfies the same
  sentences as `ℕ`. The element that is represented by the sequence `f` is `P0092.cls f`. The lemmas
  `cls_le_cls`, `cls_lt_cls`, `cls_add`, … say that the order and the operations are computed at
  almost all places.
* `P0092.Tower.Br`: the branches of the tower. A branch chooses one leaf at every level.
* `P0092.Tower.gen`: for every branch `i` a sequence of numbers. Its class in the ultrapower is the
  generator that belongs to `i`.
* `P0092.Tower.hull`: the set of all values of terms in `𝕋` at generators of branches in `J`.

The generators are defined directly as sequences of numbers. At the place `n` we take the highest
level that is at most `n` and such that the stages up to this level have the expected properties at
the place `n`, and we choose one tuple in the set `Γ n` of this level. The value of the generator of
the branch `i` is the entry of this tuple for the leaf of `i`. So no compactness argument is needed.
-/

@[expose] public section

open Filter FirstOrder FirstOrder.Language FirstOrder.Arithmetic

namespace P0092

set_option linter.concreteInstances false

variable [Index]

/-! ### The ultrapower -/

/-- The *hypernatural numbers*: the ultrapower of `ℕ` with respect to the ultrafilter `𝒰`. -/
def HyperNat : Type := (𝒰 : Filter ℕ).Product fun _ : ℕ => ℕ

/-- The class of a sequence of numbers in the ultrapower. -/
noncomputable def cls (f : ℕ → ℕ) : HyperNat :=
  @Quotient.mk' _ ((𝒰 : Filter ℕ).productSetoid fun _ : ℕ => ℕ) f

/-- The ultrapower is a structure in the language of arithmetic. -/
noncomputable instance : Lₐ.Structure HyperNat :=
  inferInstanceAs (Lₐ.Structure ((𝒰 : Filter ℕ).Product fun _ : ℕ => ℕ))

/-- Łoś's theorem for the ultrapower: a formula holds for the classes of finitely many sequences if
and only if it holds for the entries of these sequences at almost all places. -/
theorem realize_cls_iff {k : ℕ} (φ : Lₐ.BoundedFormula Empty k) (v : Fin k → ℕ → ℕ) :
    φ.Realize default (fun i => cls (v i)) ↔ ∀ᶠ n in 𝒰, φ.Realize default fun i => v i n := by
  have h := Ultraproduct.boundedFormula_realize_cast (u := 𝒰) (M := fun _ => ℕ) φ
    (fun i : Empty => i.elim) v
  have h₁ : ∀ n : ℕ, (fun i : Empty => (i.elim : ℕ → ℕ) n) = default :=
    fun _ => Subsingleton.elim _ _
  simp only [h₁] at h
  refine Iff.trans (Eq.to_iff ?_) h
  congr 1
  exact Subsingleton.elim _ _

/-- The ultrapower satisfies the same sentences as `ℕ`. -/
instance HyperNat.models_completeTheory : HyperNat ⊨ Lₐ.completeTheory ℕ :=
  (Theory.model_iff _).2 fun φ hφ => (Ultraproduct.sentence_realize (u := 𝒰)
    (M := fun _ => ℕ) φ).2 (Eventually.of_forall fun _ => hφ)

/-- The ultrapower is a model of Peano arithmetic. So it is an ordered commutative semiring by the
instances in `Formalized.P0092.Basic`. -/
instance HyperNat.models_peanoTheory : HyperNat ⊨ peanoTheory :=
  HyperNat.models_completeTheory.mono peanoTheory_subset_completeTheory

section cls

variable {f g : ℕ → ℕ}

theorem cls_surjective : Function.Surjective cls := Quotient.mk''_surjective

theorem cls_eq_cls : cls f = cls g ↔ ∀ᶠ n in 𝒰, f n = g n := Quotient.eq''

theorem cls_le_cls : cls f ≤ cls g ↔ ∀ᶠ n in 𝒰, f n ≤ g n := by
  simpa using realize_cls_iff ((&0 : Lₐ.Term (Empty ⊕ Fin 2)).le &1) ![f, g]

theorem cls_lt_cls : cls f < cls g ↔ ∀ᶠ n in 𝒰, f n < g n := by
  rw [← not_le, cls_le_cls, ← Ultrafilter.eventually_not]
  simp only [not_le]

theorem cls_add (f g : ℕ → ℕ) : cls (fun n => f n + g n) = cls f + cls g := by
  have h := realize_cls_iff ((&0 : Lₐ.Term (Empty ⊕ Fin 3)) =' (&1 + &2))
    ![fun n => f n + g n, f, g]
  simp only [BoundedFormula.realize_bdEqual, FirstOrder.Arithmetic.realize_add] at h
  exact h.2 (Eventually.of_forall fun n => rfl)

theorem cls_mul (f g : ℕ → ℕ) : cls (fun n => f n * g n) = cls f * cls g := by
  have h := realize_cls_iff ((&0 : Lₐ.Term (Empty ⊕ Fin 3)) =' (&1 * &2))
    ![fun n => f n * g n, f, g]
  simp only [BoundedFormula.realize_bdEqual, FirstOrder.Arithmetic.realize_mul] at h
  exact h.2 (Eventually.of_forall fun n => rfl)

theorem cls_pow (f : ℕ → ℕ) (k : ℕ) : cls (fun n => f n ^ k) = cls f ^ k := by
  have h := realize_cls_iff ((&0 : Lₐ.Term (Empty ⊕ Fin 2)) =' (&1 ^ k)) ![fun n => f n ^ k, f]
  simp only [BoundedFormula.realize_bdEqual, FirstOrder.Arithmetic.realize_pow] at h
  exact h.2 (Eventually.of_forall fun n => rfl)

theorem cls_natCast (k : ℕ) : cls (fun _ => k) = (k : HyperNat) := by
  have h := realize_cls_iff ((&0 : Lₐ.Term (Empty ⊕ Fin 1)) =' (k : Lₐ.Term (Empty ⊕ Fin 1)))
    ![fun _ => k]
  simp only [BoundedFormula.realize_bdEqual, FirstOrder.Arithmetic.realize_natCast] at h
  exact h.2 (Eventually.of_forall fun n => rfl)

end cls

namespace Tower

variable (𝒯 : Tower)

/-! ### Branches -/

/-- A *branch* of the tower chooses one leaf at every level, such that the leaf at the level `k + 1`
lies below the leaf at the level `k`. -/
abbrev Br : Type := {i : ℕ → ℕ // ∀ k, i k ∈ (𝒯.S k).E ∧ 𝒯.π k (i (k + 1)) = i k}

variable {𝒯}

/-- Two branches that meet at some level agree at all lower levels. -/
theorem eq_of_le {i j : 𝒯.Br} {k l : ℕ} (hkl : k ≤ l) (h : i.1 l = j.1 l) : i.1 k = j.1 k := by
  induction l, hkl using Nat.le_induction with
  | base => exact h
  | succ l _ ih => exact ih (by rw [← (i.2 l).2, ← (j.2 l).2, h])

/-- Every leaf lies on a branch. -/
theorem exists_branch {k e : ℕ} (he : e ∈ (𝒯.S k).E) : ∃ i : 𝒯.Br, i.1 k = e := by
  -- the part of the branch up to the level `k`
  obtain ⟨p, hpk, hpE, hpπ⟩ : ∃ p : ℕ → ℕ, p k = e ∧ (∀ j ≤ k, p j ∈ (𝒯.S j).E) ∧
      ∀ j < k, 𝒯.π j (p (j + 1)) = p j := by
    induction k generalizing e with
    | zero => exact ⟨fun _ => e, rfl, fun j hj => by rwa [Nat.le_zero.1 hj], by simp⟩
    | succ k ih =>
      obtain ⟨p, hpk, hpE, hpπ⟩ := ih ((𝒯.step k).maps e he)
      refine ⟨Function.update p (k + 1) e, Function.update_self .., fun j hj => ?_, fun j hj => ?_⟩
      · rcases hj.lt_or_eq with hj | rfl
        · rw [Function.update_of_ne hj.ne]
          exact hpE j (Nat.lt_succ_iff.1 hj)
        · rwa [Function.update_self]
      · rw [Function.update_of_ne hj.ne]
        rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hj | rfl
        · rw [Function.update_of_ne (Nat.succ_lt_succ hj).ne, hpπ j hj]
        · rw [Function.update_self, hpk]
  -- above the level `k` we choose one leaf after the other
  have hnext : ∀ m c, ∃ c', c ∈ (𝒯.S m).E → c' ∈ (𝒯.S (m + 1)).E ∧ 𝒯.π m c' = c := fun m c => by
    by_cases hc : c ∈ (𝒯.S m).E
    · obtain ⟨c', hc', h, -⟩ := (𝒯.step m).wide c hc
      exact ⟨c', fun _ => ⟨hc', h⟩⟩
    · exact ⟨0, fun h => (hc h).elim⟩
  choose next hnext using hnext
  let i : ℕ → ℕ := fun m => Nat.rec (p 0) (fun m im => if m + 1 ≤ k then p (m + 1) else next m im) m
  have hi : ∀ m, i (m + 1) = if m + 1 ≤ k then p (m + 1) else next m (i m) := fun _ => rfl
  have hip : ∀ m ≤ k, i m = p m := by
    rintro (_ | m) hm
    · rfl
    · rw [hi, ite_eq_left hm]
  have hE : ∀ m, i m ∈ (𝒯.S m).E := fun m => by
    induction m with
    | zero => exact hpE 0 (Nat.zero_le _)
    | succ m ih =>
      by_cases hm : m + 1 ≤ k
      · rw [hip _ hm]
        exact hpE _ hm
      · rw [hi, ite_eq_right hm]
        exact (hnext m (i m) ih).1
  refine ⟨⟨i, fun m => ⟨hE m, ?_⟩⟩, (hip k le_rfl).trans hpk⟩
  by_cases hm : m + 1 ≤ k
  · rw [hip _ hm, hip _ (Nat.le_of_succ_le hm)]
    exact hpπ m hm
  · rw [hi, ite_eq_right hm]
    exact (hnext m (i m) (hE m)).2

/-- The leaves of finitely many branches are distinct at all sufficiently high levels, as far as the
branches are distinct. -/
theorem exists_separated {ι : Type*} [Finite ι] (u : ι → 𝒯.Br) :
    ∃ k₀, ∀ k ≥ k₀, ∀ a b, (u a).1 k = (u b).1 k → u a = u b := by
  refine eventually_atTop.1 (eventually_all.2 fun a => eventually_all.2 fun b => ?_)
  by_cases h : u a = u b
  · exact Eventually.of_forall fun _ _ => h
  · obtain ⟨k₀, hk₀⟩ : ∃ k₀, (u a).1 k₀ ≠ (u b).1 k₀ := by
      by_contra! h'
      exact h (Subtype.ext (funext h'))
    exact (eventually_ge_atTop k₀).mono fun k hk h' => (hk₀ (eq_of_le hk h')).elim

/-- Limits of branches: if, for all `r`, the branch `b (r + 1)` passes through the leaf of `b r` at
the level `κ r`, then some branch passes through all these leaves. -/
theorem exists_limit (b : ℕ → 𝒯.Br) (κ : ℕ → ℕ) (hκ : StrictMono κ)
    (h : ∀ r, (b (r + 1)).1 (κ r) = (b r).1 (κ r)) :
    ∃ i : 𝒯.Br, ∀ r, i.1 (κ r) = (b r).1 (κ r) := by
  have h₁ : ∀ r r', r ≤ r' → (b r').1 (κ r) = (b r).1 (κ r) := fun r r' hr => by
    induction r', hr using Nat.le_induction with
    | base => rfl
    | succ r' hr' ih => exact (eq_of_le (hκ.monotone hr') (h r')).trans ih
  refine ⟨⟨fun k => (b k).1 k, fun k => ⟨((b k).2 k).1, ?_⟩⟩, fun r => h₁ r _ (hκ.le_apply)⟩
  exact (((b (k + 1)).2 k).2).trans (eq_of_le hκ.le_apply (h k))

/-! The first stage has only the leaf `0`, with the interval `[0, n²)` and the width `n`. -/

theorem E_zero : (𝒯.S 0).E = {0} := by rw [𝒯.zero, Stage.root_E]

theorem apply_zero (i : 𝒯.Br) : i.1 0 = 0 := by simpa [E_zero] using (i.2 0).1

theorem lo_zero (e : ℕ) : (𝒯.S 0).lo e = fun _ => 0 := by rw [𝒯.zero]; rfl

theorem hi_zero (e : ℕ) : (𝒯.S 0).hi e = fun n => n ^ 2 := by
  rw [𝒯.zero]; exact funext fun n => Stage.root_hi e n

theorem W_zero (e : ℕ) : (𝒯.S 0).W e = fun n => n := by rw [𝒯.zero]; rfl

variable (𝒯)

/-! ### Generators -/

/-- The tower is *regular* up to the level `k` at the place `n` if the set `Γ n` of the level `k` is
a nonempty set of tuples from the intervals of the leaves, and if the sets `Γ n` of the levels up
to `k` have the property in the definition of an extension (`P0092.Ext.sect`) at the place `n`. -/
def RegularAt (k n : ℕ) : Prop :=
  ((𝒯.S k).Γ n).Nonempty ∧ (𝒯.S k).Γ n ⊆ (𝒯.S k).box n ∧
    ∀ j < k, ∀ x ∈ (𝒯.S (j + 1)).Γ n, ∀ s : ℕ → ℕ,
      (∀ e ∈ (𝒯.S j).E, s e ∈ (𝒯.S (j + 1)).E ∧ 𝒯.π j (s e) = e) →
        Finsupp.indicator (𝒯.S j).E (fun e _ => x (s e)) ∈ (𝒯.S j).Γ n

open Classical in
/-- The greatest level `k ≤ n` such that the tower is regular up to the level `k` at the place `n`
(and `0` if there is none). -/
noncomputable def topLevel (n : ℕ) : ℕ := Nat.findGreatest (𝒯.RegularAt · n) n

open Classical in
/-- A tuple in the set `Γ n` of the level `topLevel n`, if this set is not empty. -/
noncomputable def pick (n : ℕ) : ℕ →₀ ℕ :=
  if h : ((𝒯.S (𝒯.topLevel n)).Γ n).Nonempty then h.choose else 0

/-- The *generator* that belongs to the branch `i`, as a function of the parameter `n`: the entry of
the tuple `pick n` for the leaf of `i` at the level `topLevel n`. -/
noncomputable def gen (i : 𝒯.Br) (n : ℕ) : ℕ := 𝒯.pick n (i.1 (𝒯.topLevel n))

/-- The value of a term `t` at the generators of the branches `u l`, as a function of the parameter
`n`. -/
noncomputable def ev {m : ℕ} (t : ℕ → (Fin m → ℕ) → ℕ) (u : Fin m → 𝒯.Br) (n : ℕ) : ℕ :=
  t n fun l => 𝒯.gen (u l) n

variable {𝒯}

theorem ev_cons {m : ℕ} (t : ℕ → (Fin (m + 1) → ℕ) → ℕ) (i : 𝒯.Br) (u : Fin m → 𝒯.Br) (n : ℕ) :
    𝒯.ev t (Fin.cons i u) n = t n (Fin.cons (𝒯.gen i n) fun l => 𝒯.gen (u l) n) := by
  rw [ev]
  congr 1
  funext l
  refine Fin.cases ?_ (fun l => ?_) l <;> simp

/-! ### Hulls -/

variable (𝒯)

/-- The *hull* of a set `J` of branches consists of the values of all terms in `𝕋` at generators of
branches in `J`. The elements of the hull that are smaller than `B²` are the elements below `B²` of
the model that is generated by `J`, see `P0092.Main.exists_emb_eq`. -/
def hull (J : Set 𝒯.Br) : Set HyperNat :=
  {a | ∃ t ∈ 𝒯.𝕋, ∃ u : Fin t.1 → 𝒯.Br, (∀ l, u l ∈ J) ∧ cls (𝒯.ev t.2 u) = a}

variable {𝒯} {J J' : Set 𝒯.Br} {a : HyperNat}

theorem hull_mono (h : J ⊆ J') : 𝒯.hull J ⊆ 𝒯.hull J' := by
  rintro a ⟨t, ht, u, hu, rfl⟩
  exact ⟨t, ht, u, fun l => h (hu l), rfl⟩

/-- Every element of a hull belongs to the hull of a finite set. -/
theorem exists_finset_of_mem_hull (ha : a ∈ 𝒯.hull J) :
    ∃ r : Finset 𝒯.Br, ↑r ⊆ J ∧ a ∈ 𝒯.hull ↑r := by
  classical
  obtain ⟨t, ht, u, hu, rfl⟩ := ha
  refine ⟨Finset.univ.image u, ?_, t, ht, u, fun l => by simp, rfl⟩
  rintro i hi
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hi)
  exact hu l

/-- The elements of the hull of the range of a family `w` of branches are the values of terms at
members of the family. -/
theorem mem_hull_range_iff {ι : Type*} (w : ι → 𝒯.Br) :
    a ∈ 𝒯.hull (Set.range w) ↔ ∃ t ∈ 𝒯.𝕋, ∃ ρ : Fin t.1 → ι, cls (𝒯.ev t.2 (w ∘ ρ)) = a := by
  constructor
  · rintro ⟨t, ht, u, hu, rfl⟩
    choose ρ hρ using hu
    exact ⟨t, ht, ρ, by rw [show w ∘ ρ = u from funext hρ]⟩
  · rintro ⟨t, ht, ρ, rfl⟩
    exact ⟨t, ht, w ∘ ρ, fun l => ⟨ρ l, rfl⟩, rfl⟩

/-- Every element of a hull is the value of a term at the generators of distinct branches. -/
theorem exists_injective_of_mem_hull (ha : a ∈ 𝒯.hull J) :
    ∃ (m : ℕ) (t : ℕ → (Fin m → ℕ) → ℕ) (u : Fin m → 𝒯.Br), (⟨m, t⟩ : Term) ∈ 𝒯.𝕋 ∧
      Function.Injective u ∧ (∀ l, u l ∈ J) ∧ cls (𝒯.ev t u) = a := by
  classical
  obtain ⟨t, ht, u, hu, rfl⟩ := ha
  let r : Finset 𝒯.Br := Finset.univ.image u
  have hr : ∀ l, u l ∈ r := fun l => Finset.mem_image_of_mem u (Finset.mem_univ l)
  refine ⟨r.card, _, fun j => (r.equivFin.symm j : 𝒯.Br),
    𝒯.rename t ht r.card fun l => r.equivFin ⟨u l, hr l⟩,
    Subtype.val_injective.comp r.equivFin.symm.injective, fun j => ?_, ?_⟩
  · obtain ⟨l, -, hl⟩ := Finset.mem_image.1 (r.equivFin.symm j).2
    exact Set.mem_of_eq_of_mem hl.symm (hu l)
  · congr 1
    funext n
    simp [ev, Function.comp_def]

/-- Every element of the hull of `J ∪ {i}` is the value of a term at the generators of `i` and of
distinct branches in `J`. -/
theorem exists_cons_of_mem_hull_insert {i : 𝒯.Br} (ha : a ∈ 𝒯.hull (insert i J)) :
    ∃ (m : ℕ) (t : ℕ → (Fin (m + 1) → ℕ) → ℕ) (u : Fin m → 𝒯.Br), (⟨m + 1, t⟩ : Term) ∈ 𝒯.𝕋 ∧
      Function.Injective u ∧ (∀ l, u l ∈ J) ∧ cls (𝒯.ev t (Fin.cons i u)) = a := by
  classical
  obtain ⟨t, ht, u, hu, rfl⟩ := ha
  let r : Finset 𝒯.Br := (Finset.univ.image u).erase i
  have hr : ∀ l, u l ≠ i → u l ∈ r := fun l hl =>
    Finset.mem_erase.2 ⟨hl, Finset.mem_image_of_mem u (Finset.mem_univ l)⟩
  let ρ : Fin t.1 → Fin (r.card + 1) := fun l =>
    if h : u l = i then 0 else (r.equivFin ⟨u l, hr l h⟩).succ
  let w : Fin r.card → 𝒯.Br := fun j => (r.equivFin.symm j : 𝒯.Br)
  have hρ : ∀ l, (Fin.cons i w : Fin (r.card + 1) → 𝒯.Br) (ρ l) = u l := fun l => by
    by_cases h : u l = i
    · simp only [ρ, dite_eq_left h, Fin.cons_zero, h]
    · simp only [ρ, dite_eq_right h, Fin.cons_succ, w, Equiv.symm_apply_apply]
  refine ⟨r.card, _, w, 𝒯.rename t ht (r.card + 1) ρ,
    Subtype.val_injective.comp r.equivFin.symm.injective, fun j => ?_, ?_⟩
  · obtain ⟨hne, h⟩ := Finset.mem_erase.1 (r.equivFin.symm j).2
    obtain ⟨l, -, hl⟩ := Finset.mem_image.1 h
    exact (hl ▸ hu l).resolve_left hne
  · congr 1
    funext n
    simp only [ev, Function.comp_def, hρ]

theorem cls_id_mem_hull : cls (fun n => n) ∈ 𝒯.hull J :=
  ⟨_, 𝒯.id_mem, fun l => l.elim0, fun l => l.elim0, rfl⟩

theorem cls_gen_mem_hull {i : 𝒯.Br} (hi : i ∈ J) : cls (𝒯.gen i) ∈ 𝒯.hull J :=
  ⟨_, 𝒯.var_mem, fun _ => i, fun _ => hi, rfl⟩

theorem cls_lo_mem_hull {k e : ℕ} (he : e ∈ (𝒯.S k).E) : cls ((𝒯.S k).lo e) ∈ 𝒯.hull J :=
  ⟨_, 𝒯.lo_mem k e he, fun l => l.elim0, fun l => l.elim0, rfl⟩

theorem cls_hi_mem_hull {k e : ℕ} (he : e ∈ (𝒯.S k).E) : cls ((𝒯.S k).hi e) ∈ 𝒯.hull J :=
  ⟨_, 𝒯.hi_mem k e he, fun l => l.elim0, fun l => l.elim0, rfl⟩

end Tower

end P0092
