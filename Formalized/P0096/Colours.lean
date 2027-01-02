module

public import Formalized.P0096.ColourStatement
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Function.Basic

/-!
# P0096: the combinatorial lemma

Lemma 7.1 of the paper on P0096: for every type `N` of colours there are a type `I` and a relation
`R` between `n` elements of `I` that is not determined by colours which depend on fewer than `n`
indices. The proof uses no cardinal arithmetic: a type with more than `X × I` elements is the type
of all subsets of `X × I`.

## Main statements

* `P0096.exists_colours`: the lemma, with the same index type for all coordinates.
* `P0096.colourStatement`: the lemma as it is stated in the paper.
-/

@[expose] public section

namespace P0096

/-- There is a type `T` such that every map from `T` to `X` is constant on a copy of `I`. -/
theorem exists_large (X I : Type) : ∃ T : Type, ∀ f : T → X, ∃ (x : X) (π : I → T),
    Function.Injective π ∧ ∀ i, f (π i) = x := by
  refine ⟨Set (X × I), fun f ↦ ?_⟩
  by_contra h
  push Not at h
  have h1 : ∀ x : X, Nonempty ({t // f t = x} ↪ I) := by
    intro x
    rcases Function.Embedding.total I {t // f t = x} with ⟨⟨e⟩⟩ | he
    · obtain ⟨i, hi⟩ := h x (fun i ↦ (e i : Set (X × I))) (Subtype.val_injective.comp e.injective)
      exact absurd (e i).2 hi
    · exact he
  have e := fun x ↦ (h1 x).some
  refine Function.cantor_injective (fun t ↦ (f t, e (f t) ⟨t, rfl⟩)) fun t t' ht ↦ ?_
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 ht
  have h4 : ∀ (x x' : X) (s : {t // f t = x}) (s' : {t // f t = x'}), x = x' →
      e x s = e x' s' → s.1 = s'.1 := by
    rintro x _ s s' rfl hs
    exact congrArg Subtype.val ((e x).injective hs)
  exact h4 _ _ ⟨t, rfl⟩ ⟨t', rfl⟩ h2 h3

/-- There is a type `I'` such that every colouring of the `n`-tuples of elements of `I'` is constant
on a product of copies of `I`. -/
theorem exists_constant (N I : Type) (n : ℕ) : ∃ I' : Type, ∀ h : (Fin n → I') → N,
    ∃ π : Fin n → I → I', (∀ l, Function.Injective (π l)) ∧
      ∀ i j : Fin n → I, h (fun l ↦ π l (i l)) = h (fun l ↦ π l (j l)) := by
  induction n with
  | zero =>
    exact ⟨Unit, fun h ↦ ⟨fun l ↦ l.elim0, fun l ↦ l.elim0, fun i j ↦
      congrArg h (funext fun l ↦ l.elim0)⟩⟩
  | succ n ih =>
    obtain ⟨I₁, hI₁⟩ := ih
    obtain ⟨T, hT⟩ := exists_large ((Fin n → I → I₁) × ((Fin n → I) → N)) I
    refine ⟨I₁ ⊕ T, fun h ↦ ?_⟩
    let g : T → (Fin n → I₁) → N := fun t j ↦
      h (Fin.snoc (fun l ↦ (Sum.inl (j l) : I₁ ⊕ T)) (Sum.inr t))
    choose π hπ hπc using fun t ↦ hI₁ (g t)
    obtain ⟨⟨π₀, c⟩, ρ, hρ, hρc⟩ := hT fun t ↦ (π t, fun i ↦ g t fun l ↦ π t l (i l))
    have h1 : ∀ i, π (ρ i) = π₀ := fun i ↦ congrArg Prod.fst (hρc i)
    have h2 : ∀ (i : I) (j : Fin n → I), g (ρ i) (fun l ↦ π₀ l (j l)) = c j := by
      intro i j
      have h3 := congrFun (congrArg Prod.snd (hρc i)) j
      rw [← h1 i]
      exact h3
    let π' : Fin (n + 1) → I → I₁ ⊕ T := Fin.snoc (fun l x ↦ Sum.inl (π₀ l x)) fun x ↦ Sum.inr (ρ x)
    have h3 : ∀ i : Fin (n + 1) → I, (fun l ↦ π' l (i l)) =
        Fin.snoc (fun l ↦ (Sum.inl (π₀ l (i l.castSucc)) : I₁ ⊕ T))
          (Sum.inr (ρ (i (Fin.last n)))) := by
      intro i
      funext l
      refine Fin.lastCases ?_ (fun l ↦ ?_) l <;> simp [π']
    refine ⟨π', fun l ↦ ?_, fun i j ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun l ↦ ?_) l
      · intro x y hxy
        simp only [π', Fin.snoc_last] at hxy
        exact hρ (Sum.inr_injective hxy)
      · intro x y hxy
        simp only [π', Fin.snoc_castSucc] at hxy
        have h4 := hπ (ρ x) l
        rw [h1] at h4
        exact h4 (Sum.inl_injective hxy)
    · rw [h3, h3]
      have h4 := h2 (i (Fin.last n)) fun l ↦ i l.castSucc
      have h5 := h2 (j (Fin.last n)) fun l ↦ j l.castSucc
      refine h4.trans (Eq.trans ?_ h5.symm)
      rw [← h2 (i (Fin.last n)), ← h2 (i (Fin.last n))]
      have h6 := hπc (ρ (i (Fin.last n)))
      rw [h1] at h6
      exact h6 _ _

/-- Lemma 7.1 of the paper, with the same index type for all coordinates: the relation `R` is not
determined by colours such that the `l`-th colour does not depend on the `l`-th index. -/
theorem exists_colours (N : Type) [Nonempty N] (n : ℕ) :
    ∃ (I : Type) (R : Set (Fin (n + 1) → I)), ∀ h : Fin (n + 1) → (Fin (n + 1) → I) → N,
      (∀ l i j, (∀ r, r ≠ l → i r = j r) → h l i = h l j) →
        ∃ i ∈ R, ∃ j ∉ R, ∀ l, h l i = h l j := by
  induction n with
  | zero =>
    refine ⟨Bool, {i | i 0 = true}, fun h hh ↦
      ⟨fun _ ↦ true, rfl, fun _ ↦ false, by simp, fun l ↦ hh l _ _ fun r hr ↦ ?_⟩⟩
    exact absurd (Fin.ext (by omega)) hr
  | succ n ih =>
    obtain ⟨I, R, hR⟩ := ih
    obtain ⟨I₁, hI₁⟩ := exists_constant N I (n + 1)
    let H := (Fin (n + 1) → I₁) → N
    choose π hπ hπc using hI₁
    -- the tuple in the new index type that belongs to a colouring and a tuple
    let tup : H → (Fin (n + 1) → I) → Fin (n + 2) → I₁ ⊕ H := fun h i ↦
      Fin.snoc (fun l ↦ (Sum.inl (π h l (i l)) : I₁ ⊕ H)) (Sum.inr h)
    refine ⟨I₁ ⊕ H, {i' | ∃ h, ∃ i ∈ R, i' = tup h i}, fun h hh ↦ ?_⟩
    let c₀ : H := fun _ ↦ Classical.arbitrary N
    let g : H := fun j ↦ h (Fin.last _) (Fin.snoc (fun l ↦ (Sum.inl (j l) : I₁ ⊕ H)) (Sum.inr c₀))
    obtain ⟨i, hi, j, hj, hij⟩ := hR (fun l i ↦ h l.castSucc (tup g i)) fun l i j hlij ↦ by
      refine hh _ _ _ fun r ↦ ?_
      refine Fin.lastCases (fun _ ↦ ?_) (fun r hr ↦ ?_) r
      · simp [tup]
      · have h1 : r ≠ l := fun h1 ↦ hr (by rw [h1])
        simp [tup, hlij r h1]
    refine ⟨tup g i, ⟨g, i, hi, rfl⟩, tup g j, ?_, fun l ↦ ?_⟩
    · rintro ⟨g', j', hj', h1⟩
      have h2 := congrFun h1 (Fin.last _)
      simp only [tup, Fin.snoc_last] at h2
      obtain rfl := Sum.inr_injective h2
      refine hj ?_
      have h3 : j = j' := by
        funext l
        have h4 := congrFun h1 l.castSucc
        simp only [tup, Fin.snoc_castSucc] at h4
        exact hπ g l (Sum.inl_injective h4)
      rw [h3]
      exact hj'
    · refine Fin.lastCases ?_ (fun l ↦ hij l) l
      have h1 : ∀ i, h (Fin.last _) (tup g i) = g fun l ↦ π g l (i l) := by
        intro i
        refine hh _ _ _ fun r ↦ ?_
        refine Fin.lastCases (fun hr ↦ absurd rfl hr) (fun r _ ↦ ?_) r
        simp [tup]
      rw [h1, h1]
      exact hπc g i j

open Cardinal in
/-- Lemma 7.1 of the paper. -/
theorem colourStatement : ColourStatement := by
  intro ν hν n hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hn)
  have hN : Nonempty ν.out := by
    rw [← mk_ne_zero_iff, mk_out]
    exact (aleph0_pos.trans_le hν).ne'
  obtain ⟨I, R, hR⟩ := exists_colours ν.out n
  refine ⟨fun _ ↦ I, R, fun C hC h ↦ ?_⟩
  have e : ∀ l, C l ↪ ν.out := fun l ↦ by
    have h1 : #(C l) ≤ #ν.out := by
      rw [mk_out]
      exact hC l
    exact (Cardinal.le_def _ _).1 h1 |>.some
  obtain ⟨i, hi, j, hj, hij⟩ := hR (fun l i ↦ e l (h l fun r ↦ i r)) fun l i j hlij ↦ by
    congr 2
    funext r
    exact hlij r r.2
  exact ⟨i, hi, j, hj, fun l ↦ (e l).injective (hij l)⟩

end P0096
