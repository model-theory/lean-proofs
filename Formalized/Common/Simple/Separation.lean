module

public import Formalized.Common.Simple.TypeDefinable

/-!
# Definable sets near type-definable sets

Let `𝕄` be a monster model. A type-definable set `F` is the intersection of the definable sets that
contain it. So, by compactness, one definable set `S ⊇ F` is enough for every property that says
that certain configurations do not exist.

* `Set.TypeDefinable.exists_definable_superset`: if no element `x` of a type-definable set `Y` has
  all its subtuples `x ∘ f k`, where `k` runs through a finite set, in `F`, then this is also true
  for a definable set `S ⊇ F` instead of `F`.
* `FirstOrder.Language.typeDefinable_setOf_forkIndep_left`: the tuples that are independent from `B`
  over `C` form a set that is type-definable over `C ∪ B`.
* `Set.TypeDefinable.fix_right`: the fibres of a type-definable set.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {A B C D : Set 𝕄} {ι : Type u₁}
  {J : Type u₂} {K : Type u₃}

/-- The fibre of a type-definable set over the tuple `c` is type-definable with the additional
parameters `c`. -/
theorem _root_.Set.TypeDefinable.fix_right {X : Set (ι ⊕ J → 𝕄)} (hX : A.TypeDefinable L X)
    (c : J → 𝕄) : (A ∪ range c).TypeDefinable L {x : ι → 𝕄 | Sum.elim x c ∈ X} := by
  obtain ⟨Φ, rfl⟩ := typeDefinable_iff_exists_formula.1 hX
  refine typeDefinable_iff_exists_formula.2 ⟨(fun φ : L.Formula (A ⊕ (ι ⊕ J)) =>
    φ.relabel (Sum.elim (fun a => .inl ⟨a.1, .inl a.2⟩)
      (Sum.elim Sum.inr fun i => .inl ⟨c i, .inr ⟨i, rfl⟩⟩))) '' Φ, ?_⟩
  ext x
  rw [mem_ofPred_eq, mem_ofPred_eq, mem_ofPred_eq, forall_mem_image]
  refine forall₂_congr fun φ _ => ?_
  rw [Formula.realize_relabel]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  rcases i with a | i | i <;> rfl

/-- The tuples with given entries at some places form a type-definable set. -/
theorem typeDefinable_setOf_comp_eq (f : ι → J) (c : ι → 𝕄) :
    (range c).TypeDefinable L {x : J → 𝕄 | x ∘ f = c} := by
  have : {x : J → 𝕄 | x ∘ f = c} = ⋂ i, {x : J → 𝕄 | x (f i) = c i} := by
    ext x
    simp [funext_iff]
  rw [this]
  refine .iInter fun i => Set.Definable.typeDefinable (definable_iff_exists_formula_sum.2
    ⟨(Term.var (.inr (f i))).equal (Term.var (.inl ⟨c i, i, rfl⟩)), ?_⟩)
  ext x
  simp [Formula.realize_equal]

/-- Independence from a fixed set is a closed condition. -/
theorem typeDefinable_setOf_forkIndep_left (C B : Set 𝕄) :
    (C ∪ B).TypeDefinable L {x : ι → 𝕄 | L.ForkIndep C (range x) B} := by
  have : {x : ι → 𝕄 | L.ForkIndep C (range x) B} =
      ⋂ p : {p : Σ n m : ℕ, L.Formula (Fin n ⊕ Fin m) × (Fin n → ι) × (Fin m → 𝕄) //
        (∀ i, p.2.2.2.2 i ∈ C ∪ B) ∧ p.2.2.1.Forks p.2.2.2.2 C},
        {x : ι → 𝕄 | p.1.2.2.1.Realize (Sum.elim (x ∘ p.1.2.2.2.1) p.1.2.2.2.2)}ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
    constructor
    · rintro h ⟨⟨n, m, φ, f, b⟩, hb, hφ⟩ hx
      exact h φ _ b (fun i => ⟨f i, rfl⟩) hb hx hφ
    · intro h n m φ a b ha hb hφ hf
      choose f hf' using ha
      obtain rfl : x ∘ f = a := funext hf'
      exact h ⟨⟨n, m, φ, f, b⟩, hb, hf⟩ hφ
  rw [this]
  refine .iInter fun p => Set.Definable.typeDefinable (Set.Definable.compl ?_)
  obtain ⟨⟨n, m, φ, f, b⟩, hb, hφ⟩ := p
  refine definable_iff_exists_formula_sum.2
    ⟨φ.relabel (Sum.elim (fun i => .inr (f i)) fun j => .inl ⟨b j, hb j⟩), ?_⟩
  ext x
  simp only [mem_ofPred_eq, Formula.realize_relabel]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  rcases i with i | j <;> rfl

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

/-- **Separation.** Let `F` be type-definable over `A` and let `Y` be type-definable over `D`. If
every `x ∈ Y` has one of finitely many subtuples `x ∘ f k` outside `F`, then there is a definable
set `S ⊇ F` over `A` such that every `x ∈ Y` has one of these subtuples outside `S`. -/
theorem _root_.Set.TypeDefinable.exists_definable_superset [SmallerThan κ A] [SmallerThan κ D]
    [SmallerThan κ ι] [Finite K] {F : Set (J → 𝕄)} (hF : A.TypeDefinable L F)
    {Y : Set (ι → 𝕄)} (hY : D.TypeDefinable L Y) (f : K → J → ι)
    (h : ∀ x ∈ Y, ∃ k, x ∘ f k ∉ F) :
    ∃ S : Set (J → 𝕄), A.Definable L S ∧ F ⊆ S ∧ ∀ x ∈ Y, ∃ k, x ∘ f k ∉ S := by
  classical
  obtain ⟨𝓕, h𝓕, rfl⟩ := hF
  obtain ⟨𝓖, h𝓖, rfl⟩ := hY
  let X : 𝓖 ⊕ K × 𝓕 → Set (ι → 𝕄) :=
    Sum.elim (fun G => G.1) fun p => (fun x : ι → 𝕄 => x ∘ f p.1) ⁻¹' p.2.1
  have hX : ¬ (⋂ i, X i).Nonempty := by
    rintro ⟨x, hx⟩
    rw [mem_iInter] at hx
    obtain ⟨k, hk⟩ := h x fun G hG => hx (.inl ⟨G, hG⟩)
    exact hk fun G hG => hx (.inr (k, ⟨G, hG⟩))
  obtain ⟨s, hs⟩ : ∃ s : Finset (𝓖 ⊕ K × 𝓕), ¬ (⋂ i ∈ s, X i).Nonempty := by
    by_contra! hfin
    refine hX ((BigMonster.isSaturated (L := L) (𝕄 := 𝕄)).iInter_nonempty
      RegularUncountable.aleph0_lt.le (A := ↑(A ∪ D)) (SmallerThan.mk_lt κ _)
      (SmallerThan.lift_mk_lt κ ι) ?_ hfin)
    rintro (G | ⟨k, G⟩)
    · exact (h𝓖 G.1 G.2).mono subset_union_right
    · exact ((h𝓕 G.1 G.2).preimage_comp (f k)).mono subset_union_left
  let t : Finset 𝓕 := s.biUnion fun i => i.elim (fun _ => ∅) fun p => {p.2}
  refine ⟨⋂ G : t, G.1.1, definable_iInter_of_finite fun G => h𝓕 _ G.1.2,
    subset_iInter fun G => sInter_subset_of_mem G.1.2, fun x hx => ?_⟩
  by_contra! hx'
  refine hs ⟨x, mem_iInter₂.2 ?_⟩
  rintro (G | ⟨k, G⟩) hi
  · exact hx G.1 G.2
  · exact mem_iInter.1 (hx' k) ⟨G, Finset.mem_biUnion.2 ⟨_, hi, by simp⟩⟩

end FirstOrder.Language
