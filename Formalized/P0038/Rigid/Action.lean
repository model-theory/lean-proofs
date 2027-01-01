module

public import Formalized.P0038.Rigid.Inverse

/-!
# The Hughes-free division ring acts on formal series

Let `G` be a locally indicable group and `D` a Hughes-free division ring of `ℚ[G]`.

* `P0038.exists_action`: there is a linear order on `G` that is invariant under multiplication from
  the left, such that the action of `G` on the space `ℚ⟦G⟧` of the formal series with well-ordered
  support extends to an action of the ring `D`. This is a theorem of Gräter. Here the order comes
  from `P0038.exists_positive`, and the action from the tame pairs: for every `d` in `D` there is
  exactly one operator `α` such that the pair `(d, α)` is tame.
* `P0038.exists_ringHom`: two Hughes-free division rings of `ℚ[G]` are isomorphic over `ℚ[G]`. This
  is a theorem of Hughes. In our proof both of them are identified with the same ring of operators
  on `ℚ⟦G⟧`.
* `P0038.mem_hughesClosure_iff_of_isHughesFree`: the closure is given by the derivations with values
  in one Hughes-free division ring.
-/

@[expose] public section

universe u v w

open HahnSeries

namespace P0038

variable {G : Type u} [Group G]

/-- A locally indicable group has a left-invariant linear order with enough homomorphisms to `ℝ`. -/
theorem exists_linearOrder (hG : LocallyIndicable G) :
    ∃ (_ : LinearOrder G) (_ : MulLeftMono G), HasRealHoms G := by
  classical
  obtain ⟨P, h₁, hmul, htot, hP⟩ := exists_positive hG
  let L : LinearOrder G :=
    { le := fun a b => a = b ∨ a⁻¹ * b ∈ P
      lt := fun a b => a⁻¹ * b ∈ P
      le_refl := fun a => Or.inl rfl
      le_trans := by
        rintro a b c (rfl | hab) hbc
        · exact hbc
        obtain rfl | hbc := hbc
        · exact Or.inr hab
        · have h := hmul _ hab _ hbc
          rw [mul_assoc, mul_inv_cancel_left] at h
          exact Or.inr h
      le_antisymm := by
        rintro a b (rfl | hab) (hba | hba)
        · rfl
        · rfl
        · exact hba.symm
        · have h := hmul _ hab _ hba
          rw [mul_assoc, mul_inv_cancel_left, inv_mul_cancel] at h
          exact absurd h h₁
      le_total := fun a b => by
        by_cases hab : a = b
        · exact Or.inl (Or.inl hab)
        · obtain h | h := htot (a⁻¹ * b) fun h => hab (inv_mul_eq_one.1 h)
          · exact Or.inl (Or.inr h)
          · rw [mul_inv_rev, inv_inv] at h
            exact Or.inr (Or.inr h)
      lt_iff_le_not_ge := fun a b => by
        refine ⟨fun hab => ⟨Or.inr hab, ?_⟩, ?_⟩
        · rintro (rfl | hba)
          · rw [inv_mul_cancel] at hab
            exact h₁ hab
          · have h := hmul _ hab _ hba
            rw [mul_assoc, mul_inv_cancel_left, inv_mul_cancel] at h
            exact h₁ h
        · rintro ⟨rfl | hab, hba⟩
          · exact absurd (Or.inl rfl) hba
          · exact hab
      toDecidableLE := Classical.decRel _ }
  refine ⟨L, ⟨fun g a b hab => ?_⟩, fun K hK hK' => ?_⟩
  · obtain rfl | hab := hab
    · exact Or.inl rfl
    · refine Or.inr ?_
      rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  · obtain ⟨h, hh, hne, hpos⟩ := hP K hK hK'
    refine ⟨h, hh, hne, fun k hk hk' => ?_⟩
    change 1⁻¹ * k ∈ P
    rw [inv_one, one_mul]
    exact hpos k hk hk'

variable {D : Type v} [DivisionRing D] {γ : MonoidAlgebra ℚ G →+* D}

/-- The action of `G` on the formal series extends to an action of `D`. -/
theorem exists_ringHom_operators [LinearOrder G] [MulLeftMono G] (hG : HasRealHoms G)
    (hγ : IsHughesFree γ) : ∃ ρ : D →+* Module.End ℚ ℚ⟦G⟧, ∀ g, ρ (groupHom γ g) = translate g := by
  have hγ' := hγ.isHughesEmb
  have := hγ'.charZero
  let T : Subfield D :=
    { carrier := {d | ∃ α, Tame γ (d, α)}
      one_mem' := ⟨1, tame_one⟩
      zero_mem' := ⟨0, tame_zero⟩
      add_mem' := by
        rintro a b ⟨α, hα⟩ ⟨β, hβ⟩
        exact ⟨α + β, hα.add hγ' hβ⟩
      mul_mem' := by
        rintro a b ⟨α, hα⟩ ⟨β, hβ⟩
        exact ⟨α * β, hα.mul hγ' hβ⟩
      neg_mem' := by
        rintro a ⟨α, hα⟩
        exact ⟨-α, hα.neg hγ'⟩
      inv_mem' := by
        rintro a ⟨α, hα⟩
        by_cases ha : a = 0
        · exact ⟨0, by rw [ha, inv_zero]; exact tame_zero⟩
        · obtain ⟨⟨b, β⟩, hb, h₁, -⟩ := hα.exists_inv hG hγ' ha
          refine ⟨β, ?_⟩
          rw [inv_eq_of_mul_eq_one_right (congrArg Prod.fst h₁)]
          exact hb }
  have hunit : ∀ g, Tame γ (groupHom γ g, translate g) := fun g => by
    have h := tame_one.mul_unit (γ := γ) g
    rwa [one_mul] at h
  have hT : ∀ d, ∃ α, Tame γ (d, α) := fun d => by
    have h : Subfield.closure (Set.range γ) ≤ T := by
      rw [Subfield.closure_le]
      rintro _ ⟨p, rfl⟩
      rw [apply_eq_sum]
      refine sum_mem fun g _ => mul_mem ?_ ⟨_, hunit g⟩
      exact ⟨_, tame_ratPair _⟩
    rw [hγ.closure_range] at h
    exact h (Subfield.mem_top d)
  choose ρ hρ using hT
  have huniq : ∀ {d α}, Tame γ (d, α) → ρ d = α := fun {d α} h => by
    have h₁ := ((hρ d).add hγ' (h.neg hγ')).eq_zero hG hγ' (add_neg_cancel d)
    exact eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans (congrArg Prod.snd h₁))
  exact ⟨RingHom.mk' ⟨⟨ρ, huniq tame_one⟩, fun a b => huniq ((hρ a).mul hγ' (hρ b))⟩
    fun a b => huniq ((hρ a).add hγ' (hρ b)), fun g => huniq (hunit g)⟩

/-- **The Hughes-free division ring acts on formal series** (Gräter). Let `G` be a locally indicable
group. There is a linear order on `G` that is invariant under multiplication from the left, such
that for every Hughes-free division ring `D` of `ℚ[G]` the action of `G` on the space of the formal
series with well-ordered support extends to an action of `D`. -/
theorem exists_action (hG : LocallyIndicable G) :
    ∃ (_ : LinearOrder G) (_ : MulLeftMono G), ∀ {D : Type v} [DivisionRing D]
      {γ : MonoidAlgebra ℚ G →+* D}, IsHughesFree γ →
        ∃ ρ : D →+* Module.End ℚ ℚ⟦G⟧, ∀ g, ρ (groupHom γ g) = translate g := by
  obtain ⟨L, hL, hG'⟩ := exists_linearOrder hG
  exact ⟨L, hL, fun hγ => exists_ringHom_operators hG' hγ⟩

/-- **Uniqueness of the Hughes-free division ring** (Hughes). For a locally indicable group `G` any
two Hughes-free division rings of `ℚ[G]` are isomorphic over `ℚ[G]`. Here we show that there is a
homomorphism; it is unique, and so it is an isomorphism. -/
theorem exists_ringHom (hG : LocallyIndicable G) (hγ : IsHughesFree γ) {D' : Type w}
    [DivisionRing D'] {γ' : MonoidAlgebra ℚ G →+* D'} (hγ' : IsHughesFree γ') :
    ∃ φ : D →+* D', ∀ g, φ (groupHom γ g) = groupHom γ' g := by
  obtain ⟨L, hL, hG'⟩ := exists_linearOrder hG
  obtain ⟨ρ, hρ⟩ := exists_ringHom_operators hG' hγ
  obtain ⟨ρ', hρ'⟩ := exists_ringHom_operators hG' hγ'
  let T : Subfield D :=
    { carrier := {d | ∃ d', ρ' d' = ρ d}
      one_mem' := ⟨1, by rw [map_one, map_one]⟩
      zero_mem' := ⟨0, by rw [map_zero, map_zero]⟩
      add_mem' := by
        rintro a b ⟨a', ha⟩ ⟨b', hb⟩
        exact ⟨a' + b', by rw [map_add, map_add, ha, hb]⟩
      mul_mem' := by
        rintro a b ⟨a', ha⟩ ⟨b', hb⟩
        exact ⟨a' * b', by rw [map_mul, map_mul, ha, hb]⟩
      neg_mem' := by
        rintro a ⟨a', ha⟩
        exact ⟨-a', by rw [map_neg, map_neg, ha]⟩
      inv_mem' := by
        rintro a ⟨a', ha⟩
        refine ⟨a'⁻¹, ?_⟩
        by_cases ha₀ : a = 0
        · rw [ha₀, map_zero, map_eq_zero_iff ρ' ρ'.injective] at ha
          rw [ha, ha₀, inv_zero, inv_zero, map_zero, map_zero]
        · have ha₁ : a' ≠ 0 := fun h => ha₀ (ρ.injective (by rw [← ha, h, map_zero, map_zero]))
          refine left_inv_eq_right_inv (a := ρ a) ?_ ?_
          · rw [← ha, ← map_mul, inv_mul_cancel₀ ha₁, map_one]
          · rw [← map_mul, mul_inv_cancel₀ ha₀, map_one] }
  have hT : ∀ d, ∃ d', ρ' d' = ρ d := fun d => by
    have h : Subfield.closure (Set.range γ) ≤ T := by
      rw [Subfield.closure_le]
      rintro _ ⟨p, rfl⟩
      rw [apply_eq_sum]
      exact sum_mem fun g _ => mul_mem (SubfieldClass.ratCast_mem _ _)
        ⟨groupHom γ' g, by rw [hρ, hρ']⟩
    rw [hγ.closure_range] at h
    exact h (Subfield.mem_top d)
  choose φ hφ using hT
  have huniq : ∀ {d d'}, ρ' d' = ρ d → φ d = d' := fun {d d'} h =>
    ρ'.injective ((hφ d).trans h.symm)
  have hmul : ∀ a b, φ (a * b) = φ a * φ b := fun a b =>
    huniq (by rw [map_mul, map_mul, hφ, hφ])
  have hadd : ∀ a b, φ (a + b) = φ a + φ b := fun a b =>
    huniq (by rw [map_add, map_add, hφ, hφ])
  exact ⟨RingHom.mk' ⟨⟨φ, huniq (by rw [map_one, map_one])⟩, hmul⟩ hadd,
    fun g => huniq (by rw [hρ, hρ'])⟩

/-- For a locally indicable group the closure is given by the derivations with values in one
Hughes-free division ring. -/
theorem mem_hughesClosure_iff_of_isHughesFree {D : Type u} [DivisionRing D]
    {γ : MonoidAlgebra ℚ G →+* D} (hG : LocallyIndicable G) (hγ : IsHughesFree γ) {A : Set G}
    {x : G} : x ∈ hughesClosure A ↔
      ∀ δ : G → D, IsDerivation γ δ → (∀ a ∈ A, δ a = 0) → δ x = 0 := by
  refine ⟨fun hx δ hδ hA => hx D γ hγ D δ hδ hA, fun h D' _ γ' hγ' W _ _ δ hδ hA => ?_⟩
  by_contra hne
  obtain ⟨f, hf⟩ : ∃ f : W →ₗ[D'] D', f (δ x) ≠ 0 := by
    by_contra! h
    exact hne ((Module.forall_dual_apply_eq_zero_iff D' _).1 h)
  obtain ⟨φ, hφ⟩ := exists_ringHom hG hγ' hγ
  refine hf (φ.injective (((h (fun g => φ (f (δ g))) (fun g g' => ?_) fun a ha => ?_)).trans
    (map_zero φ).symm))
  · change φ (f (δ (g * g'))) = φ (f (δ g)) + groupHom γ g • φ (f (δ g'))
    rw [hδ, map_add, map_smul, map_add, smul_eq_mul, map_mul, hφ, smul_eq_mul]
  · rw [hA a ha, map_zero, map_zero]

end P0038
