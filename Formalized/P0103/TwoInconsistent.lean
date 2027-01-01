module

public import Formalized.Common.FiniteArrays
public import Formalized.Common.Indiscernible
import Formalized.Common.NSOP1.Sequences
import Formalized.Common.NTP2MutuallyIndiscernible
public import Formalized.P0103.Defs
import Mathlib.Data.Finset.Sort

/-!
# Arrays with inconsistent pairs

If a formula `φ(x; y)` has the tree property of the second kind, then a conjunction of instances of
`φ(x; y)` has it in the stronger form in which any two formulas in a row are inconsistent. See
A. Chernikov, *Theories without the tree property of the second kind*, Ann. Pure Appl. Logic 165
(2014), 695–723, Lemma 3.2.

* `FirstOrder.Language.Theory.HasTreePropertyTwo.exists_isArray_two`
-/

@[expose] public section

universe u v w

open Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {T : L.Theory}

/-- Let the rows of the array `b` be mutually indiscernible. Whether the formulas `φ(x; b i j)` for
the rows `i` in a finite set `F` and for `s` columns in each row have a common solution does not
depend on the choice of the columns. -/
theorem MutuallyIndiscernible.exists_forall_realize_iff {α β : Type} [Finite α]
    {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M] {b : ℕ → ℕ → β → M}
    (hb : L.MutuallyIndiscernible ∅ b) (F : Finset ℕ) {s : ℕ} {e e' : ℕ → Fin s → ℕ}
    (he : ∀ i, StrictMono (e i)) (he' : ∀ i, StrictMono (e' i)) :
    (∃ a : α → M, ∀ i ∈ F, ∀ j, φ.Realize (Sum.elim a (b i (e i j)))) ↔
      ∃ a : α → M, ∀ i ∈ F, ∀ j, φ.Realize (Sum.elim a (b i (e' i j))) := by
  have key (e : ℕ → Fin s → ℕ) : (∃ a : α → M, ∀ i ∈ F, ∀ j,
      φ.Realize (Sum.elim a (b i (e i j)))) ↔
        ((φ.commonSolution (F × Fin s)).relabel fun p => ((p.1.1 : ℕ), p.1.2, p.2)).Realize
          fun x : ℕ × Fin s × β => b x.1 (e x.1 x.2.1) x.2.2 := by
    rw [Formula.realize_relabel, Formula.realize_commonSolution]
    exact exists_congr fun a => ⟨fun h i => h i.1 i.1.2 i.2, fun h i hi j => h (⟨i, hi⟩, j)⟩
  rw [key, key]
  exact (hb.sameTypeOver (e := e) (e' := e') fun i j j' => (he i).lt_iff_lt.trans
    (he' i).lt_iff_lt.symm).realize_formula_iff _

/-- Numbers in groups of size `s`: the function that moves the group with the number `j` to the
group with the number `g j` is strictly increasing if `g` is. -/
theorem strictMono_groups {s : ℕ} (hs : 1 ≤ s) {g : ℕ → ℕ} (hg : StrictMono g) :
    StrictMono fun k => s * g (k / s) + k % s := by
  intro k k' h
  have h₁ : k / s ≤ k' / s := Nat.div_le_div_right h.le
  have h₂ := Nat.div_add_mod k s
  have h₃ := Nat.div_add_mod k' s
  have h₄ := Nat.mod_lt k hs
  rcases h₁.eq_or_lt with h₁ | h₁
  · have : k % s < k' % s := by
      rw [h₁] at h₂
      omega
    simp only [h₁]
    omega
  · have : s * (g (k / s) + 1) ≤ s * g (k' / s) := Nat.mul_le_mul_left s (hg h₁)
    have h₅ : s * (g (k / s) + 1) = s * g (k / s) + s := by ring
    simp only
    omega

/-- **Arrays with inconsistent pairs.** Suppose that `φ(x; y)` has the tree property of the second
kind in `T`. Then there is a formula `ψ(x; y')` with the same variables `x` such that for every `N`
there is an array for `ψ(x; y')` with `N` mutually indiscernible infinite rows in a model of `T`, in
which any two formulas in a row are inconsistent. -/
theorem Theory.HasTreePropertyTwo.exists_isArray_two {α β : Type} [Finite α] [Finite β]
    {φ : L.Formula (α ⊕ β)} (h : T.HasTreePropertyTwo φ) :
    ∃ (m : ℕ) (ψ : L.Formula (α ⊕ Fin m)), ∀ N : ℕ,
      ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T)
        (b : Fin N → ℕ → Fin m → M), L.MutuallyIndiscernible ∅ b ∧ ψ.IsArray 2 b := by
  classical
  obtain ⟨M₀, _, _, _, h⟩ := h
  obtain ⟨M, _, e₁, k, b, hb, hk, hpath⟩ := h.exists_mutuallyIndiscernible ℕ ℕ
  have : Nonempty M := Nonempty.map e₁ inferInstance
  have : M ⊨ T := e₁.elementarilyEquivalent.theory_model_iff.1 inferInstance
  -- the first `s` formulas in each of the rows in `F` have a common solution
  let Cons (F : Finset ℕ) (s : ℕ) : Prop :=
    ∃ a : α → M, ∀ i ∈ F, ∀ j : Fin s, φ.Realize (Sum.elim a (b i j))
  have hcons {F : Finset ℕ} {s : ℕ} {e : ℕ → Fin s → ℕ} (he : ∀ i, StrictMono (e i)) :
      (∃ a : α → M, ∀ i ∈ F, ∀ j, φ.Realize (Sum.elim a (b i (e i j)))) ↔ Cons F s :=
    hb.exists_forall_realize_iff F he fun _ => Fin.val_strictMono
  let Good (s : ℕ) : Prop := ∀ m, ∃ F : Finset ℕ, m ≤ F.card ∧ Cons F s
  have h₁ : Good 1 := fun m => by
    obtain ⟨a, ha⟩ := hpath fun _ => 0
    refine ⟨Finset.range m, (Finset.card_range m).ge, a, fun i _ j => ?_⟩
    rw [Subsingleton.elim j 0]
    exact ha i
  have hk₀ : 1 ≤ k := by
    by_contra! hk₀
    obtain rfl : k = 0 := by omega
    exact hk 0 ∅ rfl ⟨fun _ => Classical.arbitrary M, by simp⟩
  have h₂ : ¬ Good k := fun h => by
    obtain ⟨F, hF, a, ha⟩ := h 1
    obtain ⟨i, hi⟩ := Finset.card_pos.1 hF
    exact hk i (Finset.range k) (Finset.card_range k)
      ⟨a, fun j hj => ha i hi ⟨j, Finset.mem_range.1 hj⟩⟩
  -- the largest good number `s`
  obtain ⟨s, hs, hgood, hbad⟩ : ∃ s, 1 ≤ s ∧ Good s ∧ ¬ Good (s + 1) := by
    by_contra! H
    exact h₂ (Nat.le_induction h₁ H k hk₀)
  simp only [Good, not_forall, not_exists, not_and] at hbad
  obtain ⟨m₀, hm₀⟩ := hbad
  obtain ⟨m, ⟨e₀⟩⟩ := Finite.exists_equiv_fin ((Fin m₀ × Fin s) × β)
  refine ⟨m, (φ.conjCopies (Fin m₀ × Fin s)).relabel (Sum.map id e₀), fun N => ?_⟩
  -- the rows are divided into blocks of `m₀` rows, and the columns into groups of `s` columns
  obtain ⟨F, hF, hFs⟩ := hgood (N * m₀)
  let ρ (p : Fin N × Fin m₀) : ℕ := F.orderEmbOfCardLe hF (finProdFinEquiv p)
  have hρ : Function.Injective ρ :=
    (F.orderEmbOfCardLe hF).injective.comp finProdFinEquiv.injective
  have hρF (p : Fin N × Fin m₀) : ρ p ∈ F := F.orderEmbOfCardLe_mem hF _
  let d (r : Fin N) (j : ℕ) (l : Fin m) : M :=
    b (ρ (r, (e₀.symm l).1.1)) (s * j + (e₀.symm l).1.2) (e₀.symm l).2
  have hd (a : α → M) (r : Fin N) (j : ℕ) :
      ((φ.conjCopies (Fin m₀ × Fin s)).relabel (Sum.map id e₀)).Realize (Sum.elim a (d r j)) ↔
        ∀ (i : Fin m₀) (l : Fin s), φ.Realize (Sum.elim a (b (ρ (r, i)) (s * j + l))) := by
    rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id, Formula.realize_conjCopies,
      Prod.forall]
    simp [d]
  refine ⟨M, inferInstance, inferInstance, inferInstance, d, ?_, fun r t ht => ?_, fun f => ?_⟩
  · -- the rows are mutually indiscernible
    intro r
    refine isIndiscernibleSeq_iff_sameTypeOver.2 fun n f f' hf hf' => ?_
    obtain ⟨g, hg, hgf⟩ := exists_strictMono_extend hf
    obtain ⟨g', hg', hgf'⟩ := exists_strictMono_extend hf'
    -- in the rows of the block with the number `r` the groups of columns are moved
    let e (g : ℕ → ℕ) (i k : ℕ) : ℕ :=
      if ∃ i₀, ρ (r, i₀) = i then s * g (k / s) + k % s else k
    have he {g : ℕ → ℕ} (hg : StrictMono g) (i : ℕ) : StrictMono (e g i) := by
      by_cases hi : ∃ i₀, ρ (r, i₀) = i
      · simpa only [e, hi, ite_true] using strictMono_groups hs hg
      · intro k k' h
        simpa only [e, hi, ite_false] using h
    have he₁ (g : ℕ → ℕ) (i₀ : Fin m₀) (j : ℕ) (l : Fin s) :
        e g (ρ (r, i₀)) (s * j + l) = s * g j + l := by
      have h₁ : (s * j + l) / s = j := by
        rw [Nat.mul_add_div hs, Nat.div_eq_of_lt l.2, add_zero]
      have h₂ : (s * j + l) % s = l := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt l.2]
      have h₃ : ∃ i₁, ρ (r, i₁) = ρ (r, i₀) := ⟨i₀, rfl⟩
      simp only [e, h₃, ite_true, h₁, h₂]
    have he₂ (g : ℕ → ℕ) {r' : Fin N} (hr' : r' ≠ r) (i₀ : Fin m₀) (j : ℕ) :
        e g (ρ (r', i₀)) j = j := by
      have h₃ : ¬ ∃ i₁, ρ (r, i₁) = ρ (r', i₀) := by
        rintro ⟨i₁, hi₁⟩
        exact hr' (congrArg Prod.fst (hρ hi₁)).symm
      simp only [e, h₃, ite_false]
    refine (hb.sameTypeOver (e := e g) (e' := e g') fun i k k' =>
      (he hg i).lt_iff_lt.trans (he hg' i).lt_iff_lt.symm).of_forall_exists (fun x => .inl ?_) ?_
    · refine ⟨(ρ (r, (e₀.symm x.2).1.1), s * (x.1 : ℕ) + (e₀.symm x.2).1.2, (e₀.symm x.2).2),
        ?_, ?_⟩
      · simp only [he₁, hgf, d]
      · simp only [he₁, hgf', d]
    · rintro _ (h | ⟨r', hr', j, l, rfl⟩)
      · exact h.elim
      · refine .inl ⟨(ρ (r', (e₀.symm l).1.1), s * j + (e₀.symm l).1.2, (e₀.symm l).2), ?_, ?_⟩
        · simp only [he₂ _ hr', d]
        · simp only [he₂ _ hr', d]
  · -- two formulas in one row are inconsistent
    obtain ⟨j, j', hj, rfl⟩ : ∃ j j', j < j' ∧ t = {j, j'} := by
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 ht
      rcases lt_or_gt_of_ne hxy with h | h
      · exact ⟨x, y, h, rfl⟩
      · exact ⟨y, x, h, Finset.pair_comm x y⟩
    rintro ⟨a, ha⟩
    have h₃ := (hd a r j).1 (ha j (by simp))
    have h₄ := (hd a r j').1 (ha j' (by simp))
    have h₅ : s * j + s ≤ s * j' := by
      have := Nat.mul_le_mul_left s hj
      rwa [Nat.succ_eq_add_one, mul_add, mul_one] at this
    refine hm₀ (Finset.univ.image fun i => ρ (r, i)) ?_ ((hcons (s := s + 1)
      (e := fun _ l => if (l : ℕ) < s then s * j + l else s * j') fun _ l l' hl => ?_).1
        ⟨a, fun i hi l => ?_⟩)
    · rw [Finset.card_image_of_injective _ fun i i' h => congrArg Prod.snd (hρ h)]
      simp
    · have := l'.2
      have : (l : ℕ) < l' := hl
      simp only
      split_ifs <;> omega
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hi
      by_cases hl : (l : ℕ) < s
      · simpa only [hl, ite_true] using h₃ i ⟨l, hl⟩
      · simpa only [hl, ite_false, add_zero] using h₄ i ⟨0, hs⟩
  · -- the paths are consistent
    obtain ⟨a, ha⟩ := (hcons (F := F) (s := s)
      (e := fun i l => s * Function.extend ρ (fun p => f p.1) 0 i + l)
        fun _ l l' hl => Nat.add_lt_add_left hl _).2 hFs
    refine ⟨a, fun r => (hd a r _).2 fun i l => ?_⟩
    have := ha (ρ (r, i)) (hρF _) l
    rwa [hρ.extend_apply] at this

end FirstOrder.Language
