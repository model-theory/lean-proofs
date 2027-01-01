module

public import Formalized.Common.GenericallyStable.Commute
public import Formalized.Common.NSOP1.Sequences

/-!
# Morley sequences of commuting types are mutually indiscernible

Let `q` be a global type that is generically stable over a small set `A`, and let `r` be a global
type that is invariant over `A`, in a saturated structure without the independence property.

* `FirstOrder.Language.GlobalType.IsInvariant.isIndiscernibleSeq_over`: a Morley sequence of an
  invariant type over `A` is indiscernible over `A`.
* `FirstOrder.Language.GlobalType.IsGenericallyStableOver.realizes_invariant_union_range`: if `a`
  realizes `r` over `A` and `b` realizes `q` over `A` and `a`, then `a` realizes `r` over `A` and
  `b`. Together with `IsGenericallyStableOver.realizes_of_invariant` this says that the two
  products of `q` and `r` are equal.
-/

@[expose] public section

universe u v w

open Cardinal

namespace FirstOrder.Language.GlobalType

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {A : Set U}

/-- **Morley sequences of invariant types are indiscernible over the base.** -/
theorem IsInvariant.isIndiscernibleSeq_over {α : Type*} {p : L.GlobalType U α}
    (h : p.IsInvariant A) {a : ℕ → α → U} (ha : p.IsMorleySequence A a) :
    L.IsIndiscernibleSeq A a := by
  have key : ∀ (n : ℕ) (f : Fin n → ℕ), StrictMono f →
      L.SameTypeOver A (fun x : Fin n × α => a (f x.1) x.2) fun x : Fin n × α => a x.1 x.2 := by
    intro n f hf
    obtain ⟨g, hg, hgf⟩ := exists_strictMono_extension hf
    have h1 := h.sameTypeOver_of_isMorleySequence (ha.comp_strictMono hg) ha
    have h2 := SameType.comp h1 (Sum.map (fun x : Fin n × α => ((x.1 : ℕ), x.2)) id)
    rw [Sum.elim_comp_map, Sum.elim_comp_map] at h2
    have h3 : L.SameTypeOver A
        (Function.uncurry (a ∘ g) ∘ fun x : Fin n × α => ((x.1 : ℕ), x.2))
        (Function.uncurry a ∘ fun x : Fin n × α => ((x.1 : ℕ), x.2)) := h2
    have e1 : (Function.uncurry (a ∘ g) ∘ fun x : Fin n × α => ((x.1 : ℕ), x.2)) =
        fun x : Fin n × α => a (f x.1) x.2 := by
      funext x
      simp [Function.uncurry, hgf]
    rw [e1] at h3
    exact h3
  rw [isIndiscernibleSeq_iff_sameTypeOver]
  intro n f f' hf hf'
  exact (key n f hf).trans (key n f' hf').symm

variable {α β : Type} {q : L.GlobalType U α} {r : L.GlobalType U β}

/-- **The other order.** Let `q` be generically stable over `A` and `r` invariant over `A`. If `a`
realizes `r` over `A` and `b` realizes `q` over `A` and `a`, then `a` realizes `r` over `A` and
`b`. -/
theorem IsGenericallyStableOver.realizes_invariant_union_range [Finite α] [Finite β]
    {κ : Cardinal.{w}} (hU : L.IsSaturated κ U) (hκ : ℵ₀ < κ) (hA : #A < κ)
    (hq : q.IsGenericallyStableOver A)
    (hNIP : ∀ (γ : Type) [Finite γ] (θ : L.Formula (γ ⊕ α)),
      ∃ n, ¬ θ.HasIndependencePropertyAt U n)
    (hr : r.IsInvariant A) {a : β → U} {b : α → U} (ha : r.Realizes A a)
    (hb : q.Realizes (A ∪ Set.range a) b) : r.Realizes (A ∪ Set.range b) a := by
  classical
  -- a pair in the other order
  obtain ⟨b', hb'⟩ := exists_realizes hU hκ.le (lift_mk_lt_of_finite hκ.le) hA q
  have hA' : #(A ∪ Set.range b' : Set U) < κ :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le hA ((Set.finite_range b').mk_lt_aleph0.trans hκ))
  obtain ⟨a', ha'⟩ := exists_realizes hU hκ.le (lift_mk_lt_of_finite hκ.le) hA' r
  have hb'a' : q.Realizes (A ∪ Set.range a') b' :=
    hq.realizes_of_invariant hU hκ hA hNIP hr hb' ha'
  have haa' : L.SameTypeOver A a a' := fun φ =>
    (ha.realize_iff φ _ fun c => c.2).symm.trans
      ((ha'.mono Set.subset_union_left).realize_iff φ _ fun c => c.2)
  -- the two pairs have the same type over `A`
  have hpair : ∀ (δ : Type) [Finite δ] (θ : L.Formula (α ⊕ (β ⊕ δ))) (d : δ → U),
      (∀ i, d i ∈ A) → (θ.Realize (Sum.elim b (Sum.elim a d)) ↔
        θ.Realize (Sum.elim b' (Sum.elim a' d))) := by
    intro δ _ θ d hd
    rw [← hb.realize_iff θ (Sum.elim a d) fun z => by
        rcases z with z | z
        · exact Or.inr ⟨z, rfl⟩
        · exact Or.inl (hd z),
      ← hb'a'.realize_iff θ (Sum.elim a' d) fun z => by
        rcases z with z | z
        · exact Or.inr ⟨z, rfl⟩
        · exact Or.inl (hd z)]
    exact hq.1.isInvariant.contains_iff θ (haa'.sumElim hd)
  have hbb' : L.SameTypeOver A b b' := fun φ =>
    ((hb.mono Set.subset_union_left).realize_iff φ _ fun c => c.2).symm.trans
      (hb'.realize_iff φ _ fun c => c.2)
  refine realizes_union_range_of_forall fun δ _ θ d hd hθ => ?_
  let θ' : L.Formula (α ⊕ (β ⊕ δ)) := θ.relabel
    (Sum.elim (fun x => .inr (.inl x)) (Sum.elim (fun y => .inl y) fun z => .inr (.inr z)))
  have hθ' : ∀ (x : β → U) (y : α → U), θ'.Realize (Sum.elim y (Sum.elim x d)) ↔
      θ.Realize (Sum.elim x (Sum.elim y d)) := by
    intro x y
    rw [Formula.realize_relabel]
    refine iff_of_eq (congrArg _ ?_)
    funext z
    rcases z with z | z | z <;> rfl
  have h1 : r.Contains θ (Sum.elim b' d) := (hr.contains_iff θ (hbb'.sumElim hd)).1 hθ
  have h2 : θ.Realize (Sum.elim a' (Sum.elim b' d)) :=
    (ha'.realize_iff θ (Sum.elim b' d) fun z => by
      rcases z with z | z
      · exact Or.inr ⟨z, rfl⟩
      · exact Or.inl (hd z)).1 h1
  rw [← hθ'] at h2 ⊢
  exact (hpair δ θ' d hd).2 h2

omit [L.Structure U] in
theorem finite_entries {γ : Type*} [Finite γ] (F : Set ℕ) (hF : F.Finite) (t : ℕ → γ → U) :
    {x : U | ∃ j ∈ F, ∃ k, x = t j k}.Finite := by
  refine ((hF.prod (Set.finite_univ (α := γ))).image fun z => t z.1 z.2).subset ?_
  rintro _ ⟨j, hj, k, rfl⟩
  exact ⟨(j, k), ⟨hj, trivial⟩, rfl⟩

/-- A type is realized over a union of sets if it is realized over all finite parts. -/
theorem realizes_of_forall_finset {γ δ : Type*} {p : L.GlobalType U γ} {a : γ → U} {B : Set U}
    {t : ℕ → δ → U}
    (h : ∀ F : Finset ℕ, p.Realizes (B ∪ {x | ∃ j ∈ F, ∃ k, x = t j k}) a) :
    p.Realizes (B ∪ Set.range (Function.uncurry t)) a := by
  classical
  rw [realizes_iff_forall_fin]
  intro n φ c hc hφ
  let F : Finset ℕ := Finset.univ.image fun i : Fin n =>
    if h : ∃ j k, c i = t j k then h.choose else 0
  refine ((h F).realize_iff φ c fun i => ?_).1 hφ
  rcases hc i with hi | ⟨⟨j, k⟩, hjk⟩
  · exact Or.inl hi
  · have hex : ∃ j k, c i = t j k := ⟨j, k, hjk.symm⟩
    refine Or.inr ⟨hex.choose, Finset.mem_image.2 ⟨i, Finset.mem_univ i, by simp [hex]⟩, ?_⟩
    exact hex.choose_spec

/-- **Two sequences that are chosen alternately.** Let `q` be generically stable over `A` and `r`
invariant over `A`. Let `s₀, t₀, s₁, t₁, …` be chosen one after the other such that every `sₙ`
realizes `r` and every `tₙ` realizes `q` over `A` and the tuples that were chosen before. Then `s`
is a Morley sequence of `r` over `A` and all the `tₙ`, and `t` is a Morley sequence of `q` over `A`
and all the `sₙ`. -/
theorem IsGenericallyStableOver.isMorleySequence_of_alternating [Finite α] [Finite β]
    {κ : Cardinal.{w}} (hU : L.IsSaturated κ U) (hκ : ℵ₀ < κ) (hA : #A < κ)
    (hq : q.IsGenericallyStableOver A)
    (hNIP : ∀ (γ : Type) [Finite γ] (θ : L.Formula (γ ⊕ α)),
      ∃ n, ¬ θ.HasIndependencePropertyAt U n)
    (hr : r.IsInvariant A) {s : ℕ → β → U} {t : ℕ → α → U}
    (hs : ∀ n, r.Realizes (A ∪ ({x | ∃ j < n, ∃ k, x = s j k} ∪
      {x | ∃ j < n, ∃ k, x = t j k})) (s n))
    (ht : ∀ n, q.Realizes (A ∪ ({x | ∃ j ≤ n, ∃ k, x = s j k} ∪
      {x | ∃ j < n, ∃ k, x = t j k})) (t n)) :
    r.IsMorleySequence (A ∪ Set.range (Function.uncurry t)) s ∧
      q.IsMorleySequence (A ∪ Set.range (Function.uncurry s)) t := by
  classical
  have small : ∀ (n : ℕ) (F : Finset ℕ) {γ δ : Type} [Finite γ] [Finite δ] (x : ℕ → γ → U)
      (y : ℕ → δ → U), #(A ∪ ({z | ∃ j < n, ∃ k, z = x j k} ∪
        {z | ∃ j ∈ F, ∃ k, z = y j k}) : Set U) < κ := by
    intro n F γ δ _ _ x y
    refine (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le hA ?_)
    have h1 := finite_entries (Set.Iio n) (Set.finite_Iio n) x
    have h2 := finite_entries (F : Set ℕ) F.finite_toSet y
    exact (h1.union h2).mk_lt_aleph0.trans hκ
  constructor
  · -- the sequence `s`
    have hfin : ∀ (n : ℕ) (F : Finset ℕ), r.Realizes (A ∪ ({x | ∃ j < n, ∃ k, x = s j k} ∪
        {x | ∃ j ∈ F, ∃ k, x = t j k})) (s n) := by
      intro n F
      induction F using Finset.induction_on_max with
      | empty =>
        refine (hs n).mono (Set.union_subset_union_right _ (Set.union_subset_union_right _ ?_))
        rintro x ⟨j, hj, -⟩
        exact absurd hj (Finset.notMem_empty j)
      | insert j F hj ih =>
        rcases lt_or_ge j n with hjn | hjn
        · refine (hs n).mono (Set.union_subset_union_right _ (Set.union_subset_union_right _ ?_))
          rintro x ⟨j', hj', k, rfl⟩
          rcases Finset.mem_insert.1 hj' with rfl | hj'
          · exact ⟨j', hjn, k, rfl⟩
          · exact ⟨j', (hj j' hj').trans hjn, k, rfl⟩
        · have hsub : A ⊆ A ∪ ({x | ∃ j < n, ∃ k, x = s j k} ∪ {x | ∃ j ∈ F, ∃ k, x = t j k}) :=
            Set.subset_union_left
          have hb : q.Realizes ((A ∪ ({x | ∃ j < n, ∃ k, x = s j k} ∪
              {x | ∃ j ∈ F, ∃ k, x = t j k})) ∪ Set.range (s n)) (t j) := by
            refine (ht j).mono ?_
            rintro x ((hx | ⟨j', hj', k, rfl⟩ | ⟨j', hj', k, rfl⟩) | ⟨k, rfl⟩)
            · exact Or.inl hx
            · exact Or.inr (Or.inl ⟨j', (hj'.trans_le hjn).le, k, rfl⟩)
            · exact Or.inr (Or.inr ⟨j', hj j' hj', k, rfl⟩)
            · exact Or.inr (Or.inl ⟨n, hjn, k, rfl⟩)
          have h1 := (hq.mono hsub).realizes_invariant_union_range hU hκ (small n F s t) hNIP
            (hr.mono hsub) ih hb
          refine h1.mono ?_
          rintro x (hx | ⟨j', hj', k, rfl⟩ | ⟨j', hj', k, rfl⟩)
          · exact Or.inl (Or.inl hx)
          · exact Or.inl (Or.inr (Or.inl ⟨j', hj', k, rfl⟩))
          · rcases Finset.mem_insert.1 hj' with rfl | hj'
            · exact Or.inr ⟨k, rfl⟩
            · exact Or.inl (Or.inr (Or.inr ⟨j', hj', k, rfl⟩))
    intro n
    have h1 : r.Realizes ((A ∪ {x | ∃ j < n, ∃ k, x = s j k}) ∪
        Set.range (Function.uncurry t)) (s n) :=
      realizes_of_forall_finset fun F => (hfin n F).mono (by rw [Set.union_assoc])
    exact h1.mono (by rw [Set.union_assoc, Set.union_assoc, Set.union_comm (Set.range _)])
  · -- the sequence `t`
    have hfin : ∀ (n : ℕ) (F : Finset ℕ), q.Realizes (A ∪ ({x | ∃ j < n, ∃ k, x = t j k} ∪
        {x | ∃ j ∈ F, ∃ k, x = s j k})) (t n) := by
      intro n F
      induction F using Finset.induction_on_max with
      | empty =>
        refine (ht n).mono (Set.union_subset_union_right _ ?_)
        rintro x (hx | ⟨j, hj, -⟩)
        · exact Or.inr hx
        · exact absurd hj (Finset.notMem_empty j)
      | insert i F hi ih =>
        rcases le_or_gt i n with hin | hin
        · refine (ht n).mono (Set.union_subset_union_right _ ?_)
          rintro x (hx | ⟨j', hj', k, rfl⟩)
          · exact Or.inr hx
          · rcases Finset.mem_insert.1 hj' with rfl | hj'
            · exact Or.inl ⟨j', hin, k, rfl⟩
            · exact Or.inl ⟨j', ((hi j' hj').trans_le hin).le, k, rfl⟩
        · have hsub : A ⊆ A ∪ ({x | ∃ j < n, ∃ k, x = t j k} ∪ {x | ∃ j ∈ F, ∃ k, x = s j k}) :=
            Set.subset_union_left
          have hb : r.Realizes ((A ∪ ({x | ∃ j < n, ∃ k, x = t j k} ∪
              {x | ∃ j ∈ F, ∃ k, x = s j k})) ∪ Set.range (t n)) (s i) := by
            refine (hs i).mono ?_
            rintro x ((hx | ⟨j', hj', k, rfl⟩ | ⟨j', hj', k, rfl⟩) | ⟨k, rfl⟩)
            · exact Or.inl hx
            · exact Or.inr (Or.inr ⟨j', hj'.trans hin, k, rfl⟩)
            · exact Or.inr (Or.inl ⟨j', hi j' hj', k, rfl⟩)
            · exact Or.inr (Or.inr ⟨n, hin, k, rfl⟩)
          have h1 := (hq.mono hsub).realizes_of_invariant hU hκ (small n F t s) hNIP
            (hr.mono hsub) ih hb
          refine h1.mono ?_
          rintro x (hx | ⟨j', hj', k, rfl⟩ | ⟨j', hj', k, rfl⟩)
          · exact Or.inl (Or.inl hx)
          · exact Or.inl (Or.inr (Or.inl ⟨j', hj', k, rfl⟩))
          · rcases Finset.mem_insert.1 hj' with rfl | hj'
            · exact Or.inr ⟨k, rfl⟩
            · exact Or.inl (Or.inr (Or.inr ⟨j', hj', k, rfl⟩))
    intro n
    have h1 : q.Realizes ((A ∪ {x | ∃ j < n, ∃ k, x = t j k}) ∪
        Set.range (Function.uncurry s)) (t n) :=
      realizes_of_forall_finset fun F => (hfin n F).mono (by rw [Set.union_assoc])
    exact h1.mono (by rw [Set.union_assoc, Set.union_assoc, Set.union_comm (Set.range _)])

end FirstOrder.Language.GlobalType
