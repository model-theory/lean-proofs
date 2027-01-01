module

public import Formalized.P0063.Row

/-!
# The array

Let `I l`, for `l` in a small set `R`, be Morley sequences over a small set `A`, in the sense of
nonforking, and let `b l` be the first member of `I l`. The type of the whole family `b` over `A`
may fork over `A`. Let `G l` be properties of tuples such that each copy of `b` over `A` has a
member with its property `G l`. We construct rows `c α`, where `α` runs through a well-ordered set
(`P0063.exists_array`). Each row is a copy over `A` of one of the sequences `I l`, its first member
has the property `G l`, and it is indiscernible over `A` and the later rows. The other members of
the row are independent over `A` from a given model `M`, the earlier rows and the earlier members of
the same row, and they have the same type over `M`.

The rows are constructed by transfinite recursion. In the step we first move the family `b` such
that the earlier rows are still indiscernible over it. This is the theorem of
`Formalized.P0063.Extension` for the trivial notion of independence. One member `b l` of this copy
has its property `G l`. With this tuple we start the next row, by the theorem of
`Formalized.P0063.Row`.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Cardinal Set FirstOrder FirstOrder.Language

namespace P0063

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄]

/-! ### The trivial notion of independence -/

variable (L 𝕄) in
/-- A formula with parameters is small in this sense if it has no solution. -/
def trivialSmall : SmallnessNotion L 𝕄 := fun _ _ _ φ b => ¬ ∃ a, φ.Realize (Sum.elim a b)

theorem trivialSmall_isInvariant : (trivialSmall L 𝕄).IsInvariant := by
  rintro σ C n m φ b h ⟨a, ha⟩
  refine h ⟨σ.symm ∘ a, ?_⟩
  rw [σ.sameType _ φ, Sum.comp_elim, Equiv.comp_symm_comp]
  exact ha

theorem trivialSmall_isIdealAt (C : Set 𝕄) : (trivialSmall L 𝕄).IsIdealAt C := by
  rintro n m φ b r N K ψ f d hd h ⟨a, ha⟩
  obtain ⟨l, hl⟩ := h a ha
  exact hd l ⟨_, hl⟩

/-- All sets are independent in the sense of the trivial notion. -/
theorem indepOf_trivialSmall (C A B : Set 𝕄) : IndepOf (trivialSmall L 𝕄) C A B :=
  fun _ _ _ a _ _ _ h h' => h' ⟨a, h⟩

/-! ### The array -/

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] {γ : Type u₁}
  [SmallerThan κ γ] {R : Type u₂} [SmallerThan κ R] {J : Type u₃} [LinearOrder J]
  [WellFoundedLT J] [SmallerThan κ J] {A M : Set 𝕄} [SmallerThan κ A] [SmallerThan κ M]

include κ

/-- **The array.** Let `I l`, for `l ∈ R`, be Morley sequences over `A`, and let `G l` be properties
of tuples such that for each automorphism `σ` over `A` there is an `l` for which the image under `σ`
of the first member of `I l` has the property `G l`. Let `J` be a well-ordered set that is long for
`M`. Then there are `f α ∈ R` and sequences `c α`, for `α ∈ J`, with the following properties.

* The first member of `c α` has the property `G (f α)`.
* The sequence `c α` is a copy over `A` of the sequence `I (f α)`.
* All members of `c α` except the first one have the same type over `M`, and they are independent
  over `A` from `M`, the sequences `c β` for `β < α` and the earlier members of `c α`.
* The sequence `c α` is indiscernible over `A` and the sequences `c β` for `β > α`. -/
theorem exists_array (hJ : IsLong L M γ J) {I : R → ℕ → γ → 𝕄}
    (hI : ∀ l, L.IsMorleySequenceOver A (I l)) {G : R → (γ → 𝕄) → Prop}
    (hG : ∀ σ : 𝕄 ≃[L] 𝕄, σ.Fixes A → ∃ l, G l (σ ∘ I l 0)) :
    ∃ (f : J → R) (c : J → ℕ × γ → 𝕄), ∀ α, G (f α) (row c α 0) ∧
      (∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes A ∧ ∀ i, σ ∘ I (f α) i = row c α i) ∧
      (∀ i, L.ConjOver M (row c α 1) (row c α (i + 1))) ∧
      (∀ i, L.ForkIndep A (range (row c α (i + 1)))
        (M ∪ entries c (Iio α) ∪ entries (row c α) (Iio (i + 1)))) ∧
      L.IsIndiscernibleSeq (A ∪ entries c (Ioi α)) (row c α) := by
  classical
  obtain ⟨l₀, -⟩ := hG (.refl L 𝕄) (.refl A)
  have : Nonempty (R × (ℕ × γ → 𝕄)) := ⟨l₀, fun p => I l₀ p.1 p.2⟩
  let P (α : J) (z : J → R × (ℕ × γ → 𝕄)) : Prop :=
    G (z α).1 (row (fun β => (z β).2) α 0) ∧
    (∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes A ∧ ∀ i, σ ∘ I (z α).1 i = row (fun β => (z β).2) α i) ∧
    (∀ i, L.ConjOver M (row (fun β => (z β).2) α 1) (row (fun β => (z β).2) α (i + 1))) ∧
    (∀ i, L.ForkIndep A (range (row (fun β => (z β).2) α (i + 1)))
      (M ∪ entries (fun β => (z β).2) (Iio α) ∪
        entries (row (fun β => (z β).2) α) (Iio (i + 1)))) ∧
    ∀ β < α, L.IsIndiscernibleSeq (A ∪ entries (fun β => (z β).2) (Ioc β α))
      (row (fun β => (z β).2) β)
  -- the sequences with numbers in `S` together
  have hsum (z : J → R × (ℕ × γ → 𝕄)) (β : J) (S : Set J) (hβ : P β z)
      (hS : ∀ i ∈ S, β < i ∧ P i z) : L.IsIndiscernibleSeq
        (A ∪ entries (fun β => (z β).2) S) (row (fun β => (z β).2) β) := by
    refine isIndiscernibleSeq_union_entries ?_ fun i hi => ?_
    · obtain ⟨σ, hσ, hσI⟩ := hβ.2.1
      have := (hI (z β).1).1.image σ
      rwa [hσ.image_eq, funext hσI] at this
    · exact ((hS i hi).2.2.2.2.2 β (hS i hi).1).mono (union_subset_union_right _
        (entries_mono fun k hk => ⟨(hS k hk.1).1, hk.2⟩))
  obtain ⟨z, hz⟩ := exists_forall_of_step P (fun α z z' h hz => by
    have hrow (β : J) (hβ : β ≤ α) :
        row (fun β => (z β).2) β = row (fun β => (z' β).2) β :=
      row_congr (congrArg Prod.snd (h β hβ))
    have hent (S : Set J) (hS : S ⊆ Iic α) :
        entries (fun β => (z β).2) S = entries (fun β => (z' β).2) S :=
      entries_congr fun i hi => congrArg Prod.snd (h i (hS hi))
    simp only [P, hrow α le_rfl, hent (Iio α) Iio_subset_Iic_self, h α le_rfl] at hz ⊢
    refine ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, fun β hβ => ?_⟩
    rw [← hrow β hβ.le, ← hent _ Ioc_subset_Iic_self]
    exact hz.2.2.2.2 β hβ) (fun α z hz => by
    let c : J → ℕ × γ → 𝕄 := fun β => (z β).2
    -- a copy of the first members over which the earlier rows are indiscernible
    obtain ⟨t, ⟨σ, hσ, hσt⟩, -, ht⟩ := exists_conjOver_rows (U := ∅) (s := Iio α) (c := c)
      (t := fun p : R × γ => I p.1 0 p.2) trivialSmall_isInvariant (trivialSmall_isIdealAt A)
      (fun β hβ => by
        rw [union_empty]
        exact hsum z β _ (hz β hβ) fun i hi => ⟨hi.2, hz i hi.1⟩) (indepOf_trivialSmall _ _ _) ∅
    have hσA : σ.Fixes A := hσ.mono subset_union_left
    obtain ⟨l, hl⟩ := hG σ hσA
    -- the new row
    obtain ⟨r, hr₀, ⟨ρ, hρ, hρr⟩, hrM, hri, hrc⟩ := exists_row (s := Iio α) (c := c) hJ
      ((hI l).image_of_fixes hσA) (fun β hβ => (ht β hβ).mono (by
        rw [union_empty, union_right_comm]
        refine union_subset_union_right _ (range_subset_iff.2 fun k => ⟨(l, k), ?_⟩)
        exact (congr_fun hσt (l, k)).symm)) (M ∪ entries c (Iio α))
    refine ⟨(l, fun p => r p.1 p.2), ?_⟩
    set z' := Function.update z α (l, fun p => r p.1 p.2) with hz'
    have hz'α : z' α = (l, fun p => r p.1 p.2) := Function.update_self _ _ _
    have hz'lt (β : J) (hβ : β < α) : (z' β).2 = c β :=
      congrArg Prod.snd (Function.update_of_ne hβ.ne _ _)
    have hrow : row (fun β => (z' β).2) α = r :=
      funext fun i => funext fun k => congr_fun (congrArg Prod.snd hz'α) (i, k)
    have hrow' (β : J) (hβ : β < α) : row (fun β => (z' β).2) β = row c β :=
      row_congr (hz'lt β hβ)
    have hent : entries (fun β => (z' β).2) (Iio α) = entries c (Iio α) :=
      entries_congr fun i hi => hz'lt i hi
    simp only [P, hrow, hent, hz'α]
    refine ⟨hr₀ ▸ hl, ⟨ρ.comp σ, hρ.comp hσA, fun i => ?_⟩, hrM, hri, fun β hβ => ?_⟩
    · rw [Equiv.comp_comp, hρr]
    · rw [hrow' β hβ]
      refine (hrc β hβ).mono ?_
      rw [union_assoc]
      refine union_subset_union_right _ ?_
      rintro _ ⟨i, hi, k, rfl⟩
      rcases hi.2.lt_or_eq with hiα | rfl
      · exact .inr ⟨i, ⟨hiα, hi.1⟩, k, (congr_fun (hz'lt i hiα) k).symm⟩
      · exact .inl ⟨k.1, mem_univ _, k.2, (congr_fun (congrArg Prod.snd hz'α) k).symm⟩)
  refine ⟨fun α => (z α).1, fun α => (z α).2, fun α => ⟨(hz α).1, (hz α).2.1, (hz α).2.2.1,
    (hz α).2.2.2.1, hsum z α _ (hz α) fun i hi => ⟨hi, hz i⟩⟩⟩

end P0063
