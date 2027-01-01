module

public import Formalized.Common.OMinimalOfLanguage
import Formalized.Vendor.TauCeti.ModelTheory.OMinimal.OneVariable

/-!
# Definable choice from finite sets in o-minimal structures

An o-minimal expansion of a dense linear order need not have definable choice functions. But one can
choose an element from the members of a definable family of finite sets. This is also true for
finite subsets of a sort `Y`, that is, of a quotient of a power of the structure by a definable
equivalence relation. In other words: if a definable equivalence relation on a definable set has
only finitely many classes, then one can choose one of the classes, uniformly in all parameters.

* `FirstOrder.Language.DefinableOver.exists_choice_of_finite`: let `E x` be a definable family of
  finite nonempty subsets of a sort. There is a definable map `s` with `s x ∈ E x` for all `x`, and
  `s x` depends only on the set `E x`.

The proof is an induction on the number of coordinates. For one coordinate one takes the class that
contains all elements of the set near its lower end.
-/

@[expose] public section

open Set

universe w w'

namespace FirstOrder.Language

variable {L : Language} {M : Type w} [LinearOrder M] [L.IsOrdered] [L.Structure M]
  [L.OrderedStructure M] [L.IsOMinimal M]

/-- Let `D` be a nonempty definable subset of the line, and let `g` be a definable function on `D`
with finitely many values. Then `g` is constant near the lower end of `D`. -/
theorem exists_forall_le_eq {Y : Type*} [PlotSpace L M Y] [IsSort L M Y] {D : Set M}
    (hD : L.IsDefinableSetOver (univ : Set M) D) (hne : D.Nonempty) {g : M → Y}
    (hg : L.DefinableOver (univ : Set M) g) (hfin : (g '' D).Finite) :
    ∃ t ∈ D, ∀ t' ∈ D, t' ≤ t → g t' = g t := by
  classical
  by_cases hmin : ∃ t ∈ D, ∀ t' ∈ D, t ≤ t'
  · obtain ⟨t, ht, hmin⟩ := hmin
    exact ⟨t, ht, fun t' ht' h => by rw [le_antisymm h (hmin t' ht')]⟩
  push Not at hmin
  -- A finite set `F` such that an interval that avoids `F` lies in one of the sets on which `g` is
  -- constant or avoids it.
  have hF (z : Y) : ∃ F : Finset M, ∀ I : Set M, I.OrdConnected → Disjoint I F →
      I ⊆ {t | t ∈ D ∧ g t = z} ∨ Disjoint I {t | t ∈ D ∧ g t = z} := by
    refine TauCeti.OMinimalStructure.Definable.exists_finset_forall_subset_or_disjoint
      (S := L.oMinimalStructure M) (A := {t | t ∈ D ∧ g t = z}) ?_
    refine DefinableOver.definable_oMinimalStructure ?_
    simp only [mem_ofPred_eq]
    fun_prop (disch := assumption)
  choose F hF using hF
  let F' : Finset M := hfin.toFinset.biUnion F
  -- A point `t` of `D` below all elements of `F'` that are not lower bounds of `D`.
  obtain ⟨t, ht, htF⟩ : ∃ t ∈ D, ∀ q ∈ F', (∃ r ∈ D, r < q) → t < q := by
    have h₁ (q : M) (hq : ∃ r ∈ D, r < q) : ∃ r ∈ D, r < q := hq
    choose! r hr hr' using h₁
    let G : Finset M := insert hne.some ((F'.filter fun q => ∃ r ∈ D, r < q).image r)
    have hG : G.Nonempty := Finset.insert_nonempty _ _
    have hGD : ∀ q ∈ G, q ∈ D := by
      intro q hq
      obtain rfl | hq := Finset.mem_insert.1 hq
      · exact hne.some_mem
      · obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
        exact hr q' (Finset.mem_filter.1 hq').2
    refine ⟨G.min' hG, hGD _ (G.min'_mem hG), fun q hq hq' => ?_⟩
    refine (G.min'_le (r q) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r ?_))).trans_lt
      (hr' q hq')
    exact Finset.mem_filter.2 ⟨hq, hq'⟩
  let I : Set M := {s | s ≤ t ∧ ∀ q ∈ F', (∀ r ∈ D, q ≤ r) → q < s}
  have hI : I.OrdConnected := ⟨fun a ha b hb c hc =>
    ⟨hc.2.trans hb.1, fun q hq hq' => (ha.2 q hq hq').trans_le hc.1⟩⟩
  have hIF (z : Y) (hz : z ∈ g '' D) : Disjoint I (F z : Set M) := by
    refine disjoint_left.2 fun q hqI hqF => ?_
    have hq : q ∈ F' := Finset.mem_biUnion.2 ⟨z, hfin.mem_toFinset.2 hz, hqF⟩
    by_cases h : ∀ r ∈ D, q ≤ r
    · exact lt_irrefl q (hqI.2 q hq h)
    · push Not at h
      exact (htF q hq h).not_ge hqI.1
  have hDI : ∀ t' ∈ D, t' ≤ t → t' ∈ I := fun t' ht' h => ⟨h, fun q hq hq' => by
    refine lt_of_le_of_ne (hq' t' ht') ?_
    rintro rfl
    obtain ⟨r, hr, hrq⟩ := hmin q ht'
    exact (hq' r hr).not_gt hrq⟩
  refine ⟨t, ht, fun t' ht' h => ?_⟩
  have h₁ := (hF (g t) I hI (hIF _ (mem_image_of_mem g ht))).resolve_right
    fun h => disjoint_left.1 h (hDI t ht le_rfl) ⟨ht, rfl⟩
  exact (h₁ (hDI t' ht' h)).2

/-- The induction for `DefinableOver.exists_choice_of_finite`: we choose an element of the image of
a subset of a power of `M`. -/
theorem DefinableOver.exists_choice_aux {Y : Type*} [PlotSpace L M Y] [IsSort L M Y] [Nonempty Y]
    (n : ℕ) : ∀ {X : Type w} [PlotSpace L M X] [IsSort L M X] {A : X → Set (Fin n → M)}
      {f : X → (Fin n → M) → Y},
      L.DefinableOver (univ : Set M) A →
      L.DefinableOver (univ : Set M) (fun p : X × (Fin n → M) => f p.1 p.2) →
      (∀ x, (f x '' A x).Finite) →
      ∃ s : X → Y, L.DefinableOver (univ : Set M) s ∧ (∀ x, (A x).Nonempty → s x ∈ f x '' A x) ∧
        ∀ x x', A x = A x' → f x = f x' → s x = s x' := by
  classical
  induction n with
  | zero =>
    intro X _ _ A f hA hf _
    refine ⟨fun x => f x ![], hf.comp (g := fun x => (x, (![] : Fin 0 → M))) (by fun_prop),
      fun x hx => ?_, fun x x' _ h => congrFun h _⟩
    obtain ⟨u, hu⟩ := hx
    exact ⟨u, hu, congrArg (f x) (Subsingleton.elim u _)⟩
  | succ n ih =>
    intro X _ _ A f hA hf hfin
    -- Choose an element for fixed `x` and fixed first coordinate `t`.
    obtain ⟨g, hg, hg', hg''⟩ := ih (X := X × M)
      (A := fun p => {u | (Fin.cons p.2 u : Fin (n + 1) → M) ∈ A p.1})
      (f := fun p u => f p.1 (Fin.cons p.2 u)) (by fun_prop)
      (hf.comp (g := fun q : (X × M) × (Fin n → M) =>
        (q.1.1, (Fin.cons q.1.2 q.2 : Fin (n + 1) → M))) (by fun_prop))
      (fun p => (hfin p.1).subset (by
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨_, hu, rfl⟩))
    -- The set of all first coordinates, and the value of `g` near its lower end.
    let D (x : X) : Set M := {t | ∃ u : Fin n → M, (Fin.cons t u : Fin (n + 1) → M) ∈ A x}
    have hD : L.DefinableOver (univ : Set M) D := by fun_prop
    let Γ (x : X) (y : Y) : Prop := ∃ t ∈ D x, ∀ t' ∈ D x, t' ≤ t → g (x, t') = y
    have hΓ : L.DefinableOver (univ : Set M) fun p : X × Y => Γ p.1 p.2 := by fun_prop
    have huniq (x : X) (y y' : Y) (h : Γ x y) (h' : Γ x y') : y = y' := by
      obtain ⟨t, ht, h⟩ := h
      obtain ⟨t', ht', h'⟩ := h'
      obtain h₁ | h₁ := le_total t t'
      · exact (h t ht le_rfl).symm.trans (h' t ht h₁)
      · exact (h t' ht' h₁).symm.trans (h' t' ht' le_rfl)
    let y₀ : Y := Classical.arbitrary Y
    let sel (P : Y → Prop) : Y := if h : ∃ y, P y then h.choose else y₀
    have hsel (x : X) (y : Y) : sel (Γ x) = y ↔ Γ x y ∨ (¬ ∃ y', Γ x y') ∧ y₀ = y := by
      by_cases h : ∃ y, Γ x y
      · have h₁ : sel (Γ x) = h.choose := dite_eq_left h
        rw [h₁]
        simp only [h, not_true_eq_false, false_and, or_false]
        exact ⟨fun h₂ => h₂ ▸ h.choose_spec, fun h₂ => huniq x _ _ h.choose_spec h₂⟩
      · have h₁ : sel (Γ x) = y₀ := dite_eq_right h
        rw [h₁]
        simp only [h, not_false_eq_true, true_and]
        exact ⟨.inr, fun h₂ => h₂.resolve_left fun h₃ => h ⟨y, h₃⟩⟩
    refine ⟨fun x => sel (Γ x), ?_, fun x hx => ?_, fun x x' h₁ h₂ => ?_⟩
    · refine .of_graph_sort ?_
      simp only [hsel]
      fun_prop
    · have hDx : (D x).Nonempty := by
        obtain ⟨u, hu⟩ := hx
        exact ⟨u 0, Fin.tail u, by rwa [Fin.cons_self_tail]⟩
      have hgx (t : M) (ht : t ∈ D x) : g (x, t) ∈ f x '' A x := by
        obtain ⟨u, hu, h⟩ := hg' (x, t) ht
        exact ⟨_, hu, h⟩
      obtain ⟨t, ht, h⟩ := exists_forall_le_eq (D := D x) (g := fun t => g (x, t))
        (hD.isDefinableSetOver (.const_sort x)) hDx
        (hg.comp (g := fun t : M => (x, t)) (by fun_prop))
        ((hfin x).subset (image_subset_iff.2 hgx))
      have h₁ : sel (Γ x) = g (x, t) := (hsel x _).2 (.inl ⟨t, ht, h⟩)
      change sel (Γ x) ∈ f x '' A x
      rw [h₁]
      exact hgx t ht
    · have h₃ : Γ x = Γ x' := by
        have h₄ : D x = D x' := by simp only [D, h₁]
        have h₅ (t : M) : g (x, t) = g (x', t) := hg'' _ _ (by simp only [h₁]) (by simp only [h₂])
        simp only [Γ, h₄, h₅]
      simp only [h₃]

/-- **Definable choice from finite sets.** Let `E x` be a definable family of finite nonempty
subsets of a sort. There is a definable map `s` with `s x ∈ E x` for all `x`, and `s x` depends only
on the set `E x`. -/
theorem DefinableOver.exists_choice_of_finite {X : Type w} {Y : Type w'} [PlotSpace L M X]
    [IsSort L M X] [PlotSpace L M Y] [IsSort L M Y] {E : X → Set Y}
    (hE : L.DefinableOver (univ : Set M) E)
    (hfin : ∀ x, (E x).Finite) (hne : ∀ x, (E x).Nonempty) :
    ∃ s : X → Y, L.DefinableOver (univ : Set M) s ∧ (∀ x, s x ∈ E x) ∧
      ∀ x x', E x = E x' → s x = s x' := by
  cases isEmpty_or_nonempty Y with
  | inl hY =>
    have hX : IsEmpty X := ⟨fun x => hY.elim (hne x).some⟩
    refine ⟨fun x => (hX.false x).elim, ?_, fun x => (hX.false x).elim, fun x => (hX.false x).elim⟩
    refine .of_graph_sort ((congrArg _ (funext fun p => ?_)).mp (.const_prop True))
    exact (hX.false p.1).elim
  | inr hY =>
    obtain ⟨n, π, hπ, hπ'⟩ := IsSort.exists_param L M Y
    obtain ⟨s, hs, hs', hs''⟩ := exists_choice_aux n (X := X) (A := fun x => {u | π u ∈ E x})
      (f := fun _ => π) (by fun_prop) (by fun_prop)
      (fun x => (hfin x).subset (by rintro _ ⟨u, hu, rfl⟩; exact hu))
    refine ⟨s, hs, fun x => ?_, fun x x' h => hs'' x x' (by rw [h]) rfl⟩
    obtain ⟨y, hy⟩ := hne x
    obtain ⟨u, rfl⟩ := hπ y
    obtain ⟨v, hv, h⟩ := hs' x ⟨u, hy⟩
    exact h ▸ hv

end FirstOrder.Language
