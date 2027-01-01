module

public import Formalized.Common.NSOP1.Lascar
public import Formalized.Common.Simple.Separation
public import Formalized.Common.Simple.Supersimple
public import Formalized.Common.Simple.RankNonforking

/-!
# Type-definable equivalence relations on a complete type

Let `𝕄` be a monster model of a supersimple theory, let `A` be a small set, and let `P` be the set
of the conjugates of a finite tuple `y₀` over `A`. We consider an equivalence relation `F` on `P`
that is type-definable over `A`. The class of `y` is a hyperimaginary element. We do not use this
notion, and we write `[y]` for the class as a set of tuples.

* `P0112.IsEquivOn`: these equivalence relations.
* `P0112.IsEquivOn.exists_definable_forkIndep`: there is a definable set `S ⊇ F` such that for all
  `(y, z) ∈ S` some member of `[y]` is independent from `y` over `A ∪ {z}`.
* `P0112.Near`: two classes are near if this is true for all members of the two classes, in both
  directions.
* `P0112.IsEquivOn.exists_definable_near`: there is a definable set `ψ ⊇ F` such that `[y]` and
  `[z]` are near if `(x, y)` and `(x, z)` belong to `ψ` for some `x`.
* `P0112.Near.rel_of_sameLascarType`: if `[y]` and `[z]` are near, then automorphisms that preserve
  the strong types over `A` and a member of `[z]` preserve `[y]`.
-/

@[expose] public section

universe u v w u₁

open Cardinal Set FirstOrder FirstOrder.Language

namespace P0112

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {κ : Cardinal.{w}} {A B D E : Set 𝕄}
  {α : Type u₁} {y₀ x y z y' z' : α → 𝕄} {F : (α → 𝕄) → (α → 𝕄) → Prop}

variable (L) in
/-- `F` is an equivalence relation on the set of the conjugates of `y₀` over `A`, and it is
type-definable over `A`. -/
structure IsEquivOn (A : Set 𝕄) (y₀ : α → 𝕄) (F : (α → 𝕄) → (α → 𝕄) → Prop) : Prop where
  conjOver {x y : α → 𝕄} : F x y → L.ConjOver A y₀ x
  refl {x : α → 𝕄} : L.ConjOver A y₀ x → F x x
  symm {x y : α → 𝕄} : F x y → F y x
  trans {x y z : α → 𝕄} : F x y → F y z → F x z
  typeDefinable : A.TypeDefinable L {w : α ⊕ α → 𝕄 | F (w ∘ Sum.inl) (w ∘ Sum.inr)}

variable (L) in
/-- The classes of `y` and `z` are **near**: for all members `y'` and `z'` of the two classes, some
member of the class of `y` is independent from `y'` over `z'`, and some member of the class of `z`
is independent from `z'` over `y'`. -/
def Near (A : Set 𝕄) (F : (α → 𝕄) → (α → 𝕄) → Prop) (y z : α → 𝕄) : Prop :=
  ∀ y' z', F y' y → F z' z →
    (∃ x, F x y ∧ L.ForkIndep (A ∪ range z') (range x) (range y')) ∧
      ∃ x, F x z ∧ L.ForkIndep (A ∪ range y') (range x) (range z')

section WellFounded

variable [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSupersimpleIn L 𝕄] [Finite α]

include κ

/-- In a supersimple theory there is no infinite sequence of nonempty definable sets such that all
members of each set depend on the parameters of this set over the parameters of the set before. -/
theorem wellFounded_definable : WellFounded fun q p : {p : Set (α → 𝕄) × Set 𝕄 //
    p.1.Nonempty ∧ p.2.Definable L p.1 ∧ SmallerThan κ p.2} =>
      q.1.1 ⊆ p.1.1 ∧ p.1.2 ⊆ q.1.2 ∧ ∀ x ∈ q.1.1, ¬ L.ForkIndep p.1.2 (range x) q.1.2 := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  have hsmall (n : ℕ) : SmallerThan κ (f n).1.2 := (f n).2.2.2
  have hanti : Antitone fun n => (f n).1.1 := antitone_nat_of_succ_le fun n => (hf n).1
  have hmono : Monotone fun n => (f n).1.2 := monotone_nat_of_le_succ fun n => (hf n).2.1
  obtain ⟨x, hx⟩ : (⋂ n, (f n).1.1).Nonempty := by
    refine (BigMonster.isSaturated (L := L) (𝕄 := 𝕄)).iInter_nonempty
      RegularUncountable.aleph0_lt.le (A := ⋃ n, (f n).1.2) (SmallerThan.mk_lt κ _)
      (SmallerThan.lift_mk_lt κ α) 
      (fun n => (f n).2.2.1.mono (subset_iUnion (fun n => (f n).1.2) n)) fun s => ?_
    obtain ⟨m, hm⟩ := s.exists_le
    obtain ⟨x, hx⟩ := (f m).2.1
    exact ⟨x, mem_iInter₂.2 fun n hn => hanti (hm n hn) hx⟩
  rw [mem_iInter] at hx
  obtain ⟨C, hC, hfin, hind⟩ := IsSupersimpleIn.exists_finite (L := L) (range x)
    (⋃ n, (f n).1.2) (finite_range x)
  obtain ⟨_, d, -, rfl⟩ := hfin.fin_param
  obtain ⟨n, hn⟩ := exists_forall_mem_of_monotone hmono (range_subset_iff.1 hC)
  exact (hf n).2.2 x (hx (n + 1)) ((hind.mono_base (range_subset_iff.2 hn)
    ((subset_iUnion (fun n => (f n).1.2) n).trans subset_union_right)).mono_right
      (subset_iUnion (fun n => (f n).1.2) (n + 1)))

end WellFounded

namespace IsEquivOn

theorem conjOver_right (hF : IsEquivOn L A y₀ F) (h : F x y) : L.ConjOver A y₀ y :=
  hF.conjOver (hF.symm h)

theorem image (hF : IsEquivOn L A y₀ F) (h : F x y) {σ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes A) :
    F (σ ∘ x) (σ ∘ y) :=
  (hF.typeDefinable.equiv_comp_mem_iff σ hσ (Sum.elim x y)).2 h

theorem image_iff (hF : IsEquivOn L A y₀ F) {σ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes A) :
    F (σ ∘ x) (σ ∘ y) ↔ F x y :=
  hF.typeDefinable.equiv_comp_mem_iff σ hσ (Sum.elim x y)

/-- An automorphism over `A` that fixes a member of a class preserves this class. -/
theorem image_left (hF : IsEquivOn L A y₀ F) (h : F x y) {σ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes A)
    (hy : σ.Fixes (range y)) : F (σ ∘ x) y := by
  have := hF.image h hσ
  rwa [Equiv.fixes_range_iff.1 hy] at this

/-- The class of `y` is type-definable over `A` and `y`. -/
theorem typeDefinable_left (hF : IsEquivOn L A y₀ F) (y : α → 𝕄) :
    (A ∪ range y).TypeDefinable L {x | F x y} :=
  hF.typeDefinable.fix_right y

variable [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ A]

include κ

section Supersimple

variable [IsSupersimpleIn L 𝕄] [Finite α]

/-- There is a definable set `S ⊇ F` such that for all `(y, z) ∈ S` some member of the class of `y`
is independent from `y` over `A` and `z`. -/
theorem exists_definable_forkIndep (hF : IsEquivOn L A y₀ F) :
    ∃ S : Set (α ⊕ α → 𝕄), A.Definable L S ∧ (∀ x y, F x y → Sum.elim x y ∈ S) ∧
      ∀ y z, L.ConjOver A y₀ y → L.ConjOver A y₀ z → Sum.elim y z ∈ S →
        ∃ x, F x y ∧ L.ForkIndep (A ∪ range z) (range x) (range y) := by
  -- we consider the definable sets that contain a class, and take a minimal one
  let G : Set {p : Set (α → 𝕄) × Set 𝕄 //
      p.1.Nonempty ∧ p.2.Definable L p.1 ∧ SmallerThan κ p.2} :=
    {p | A ⊆ p.1.2 ∧ ∃ z, L.ConjOver A y₀ z ∧ range z ⊆ p.1.2 ∧ ∀ x, F x z → x ∈ p.1.1}
  have hG : G.Nonempty := ⟨⟨(univ, A ∪ range y₀), ⟨y₀, mem_univ _⟩, definable_univ, inferInstance⟩,
    subset_union_left, y₀, .refl A y₀, subset_union_right, fun _ _ => mem_univ _⟩
  obtain ⟨⟨⟨X, B⟩, hX₀, hXB, hB⟩, hp, hmin⟩ :=
    (wellFounded_definable (L := L) (κ := κ) (α := α)).has_min G hG
  obtain ⟨hAB, z, hz, hzB, hXz⟩ := hp
  dsimp only at hXB hB hAB hzB hXz
  have hzsmall : SmallerThan κ (range z) := inferInstance
  obtain ⟨S, hS, hFS, hSX⟩ := hF.typeDefinable.exists_definable_superset (κ := κ)
    (Y := ({w : α ⊕ α ⊕ α → 𝕄 | F (w ∘ Sum.inl) (w ∘ Sum.inr ∘ Sum.inl)} ∩
      {w | w ∘ Sum.inl ∈ Xᶜ}) ∩ {w | w ∘ (Sum.inr ∘ Sum.inr) = z}) (D := B) (K := Unit)
    ((((hF.typeDefinable.preimage_comp (Sum.map id Sum.inl)).mono hAB).inter
      (hXB.compl.preimage_comp Sum.inl).typeDefinable).inter
        ((typeDefinable_setOf_comp_eq _ z).mono hzB)) (fun _ => Sum.inr)
    (fun w ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨(), fun h => h₂ (hXz _ (hF.trans h₁ (h₃ ▸ h)))⟩)
  replace hSX {x y : α → 𝕄} (h : F x y) (hyz : Sum.elim y z ∈ S) : x ∈ X := by
    by_contra hx
    obtain ⟨-, h'⟩ := hSX (Sum.elim x (Sum.elim y z)) ⟨⟨h, hx⟩, rfl⟩
    exact h' hyz
  refine ⟨S, hS, fun x y h => hFS h, fun y z' hy hz' hyz => ?_⟩
  -- we can assume that `z' = z`, and that `y` is independent from `B` over `A` and `z`
  obtain ⟨ρ, hρ, hρz⟩ := hz'.symm.trans hz
  obtain ⟨τ, hτ, hτB⟩ := exists_fixes_forkIndep L (A ∪ range z) (range (ρ ∘ y)) B
  have hπ : (τ.comp ρ).Fixes A := (hτ.mono subset_union_left).comp hρ
  have hπz : (τ.comp ρ) ∘ z' = z := by
    rw [Equiv.comp_comp, hρz, Equiv.fixes_range_iff.1 (hτ.mono subset_union_right)]
  set π := τ.comp ρ
  rw [← range_comp, ← Equiv.comp_comp] at hτB
  change L.ForkIndep (A ∪ range z) (range (π ∘ y)) B at hτB
  suffices h : ∃ x, F x (π ∘ y) ∧ L.ForkIndep (A ∪ range z) (range x) (range (π ∘ y)) by
    obtain ⟨x, hx, hind⟩ := h
    refine ⟨π.symm ∘ x, ?_, ?_⟩
    · have := hF.image hx hπ.symm
      rwa [Equiv.symm_comp_comp] at this
    · have := hind.image forkSmall_isInvariant π.symm
      rwa [image_union, hπ.symm.image_eq, ← range_comp, ← range_comp, ← range_comp,
        Equiv.symm_comp_comp, ← hπz, Equiv.symm_comp_comp] at this
  have hyz' : Sum.elim (π ∘ y) z ∈ S := by
    have := (hS.equiv_comp_mem_iff π hπ _).2 hyz
    rwa [Sum.comp_elim, hπz] at this
  set y₁ := π ∘ y
  have hy₁ : L.ConjOver A y₀ y₁ := hy.trans ⟨π, hπ, rfl⟩
  -- otherwise the pair `(X, B)` is not minimal
  obtain ⟨x, hx, hxB⟩ : ∃ x, F x y₁ ∧ L.ForkIndep B (range x) (range y₁) := by
    by_contra! hno
    obtain ⟨S', hS', hS'₁, hS'₂⟩ := (hF.typeDefinable_left y₁).exists_definable_superset (κ := κ)
      (Y := X ∩ {x | L.ForkIndep B (range x) (range y₁)}) (D := B ∪ range y₁) (K := Unit)
      ((hXB.mono subset_union_left).typeDefinable.inter
        (typeDefinable_setOf_forkIndep_left B (range y₁))) (fun _ => id)
      fun x hx => ⟨(), fun h => hno x h hx.2⟩
    refine hmin ⟨(S' ∩ X, B ∪ range y₁), ⟨y₁, hS'₁ (hF.refl hy₁), hSX (hF.refl hy₁) hyz'⟩,
      (hS'.mono (union_subset_union_left _ hAB)).inter (hXB.mono subset_union_left),
      inferInstance⟩ ⟨hAB.trans subset_union_left, y₁, hy₁, subset_union_right,
        fun x hx => ⟨hS'₁ hx, hSX hx hyz'⟩⟩
      ⟨inter_subset_right, subset_union_left, fun x hx h => ?_⟩
    obtain ⟨-, h'⟩ := hS'₂ x ⟨hx.2, h.mono_right subset_union_right⟩
    exact h' hx.1
  exact ⟨x, hx, by indep only [hτB, hxB, hAB, hzB]⟩

/-- There is a definable set `ψ ⊇ F` such that the classes of `y` and `z` are near if `(x, y)` and
`(x, z)` belong to `ψ` for some `x`. -/
theorem exists_definable_near (hF : IsEquivOn L A y₀ F) :
    ∃ ψ : Set (α ⊕ α → 𝕄), A.Definable L ψ ∧ (∀ x y, F x y → Sum.elim x y ∈ ψ) ∧
      ∀ x y z, L.ConjOver A y₀ y → L.ConjOver A y₀ z → Sum.elim x y ∈ ψ → Sum.elim x z ∈ ψ →
        Near L A F y z := by
  obtain ⟨S, hS, hFS, hSF⟩ := hF.exists_definable_forkIndep
  let yy : α ⊕ α → α ⊕ (α ⊕ α) ⊕ (α ⊕ α) :=
    Sum.elim (fun i => .inr (.inr (.inl i))) fun i => .inr (.inl (.inl i))
  let zz : α ⊕ α → α ⊕ (α ⊕ α) ⊕ (α ⊕ α) :=
    Sum.elim (fun i => .inr (.inr (.inr i))) fun i => .inr (.inl (.inr i))
  let yz : α ⊕ α → α ⊕ (α ⊕ α) ⊕ (α ⊕ α) :=
    Sum.elim (fun i => .inr (.inr (.inl i))) fun i => .inr (.inr (.inr i))
  let zy : α ⊕ α → α ⊕ (α ⊕ α) ⊕ (α ⊕ α) :=
    Sum.elim (fun i => .inr (.inr (.inr i))) fun i => .inr (.inr (.inl i))
  obtain ⟨ψ, hψ, hFψ, hψY⟩ := hF.typeDefinable.exists_definable_superset (κ := κ) (D := A)
    (Y := ({w : α ⊕ (α ⊕ α) ⊕ (α ⊕ α) → 𝕄 | F ((w ∘ yy) ∘ Sum.inl) ((w ∘ yy) ∘ Sum.inr)} ∩
      {w | F ((w ∘ zz) ∘ Sum.inl) ((w ∘ zz) ∘ Sum.inr)}) ∩
        ({w | w ∘ yz ∈ S} ∩ {w | w ∘ zy ∈ S})ᶜ) (K := Bool)
    (((hF.typeDefinable.preimage_comp yy).inter (hF.typeDefinable.preimage_comp zz)).inter
      ((hS.preimage_comp yz).inter (hS.preimage_comp zy)).compl.typeDefinable)
    (fun b => b.rec (Sum.map id fun i => .inl (.inl i)) (Sum.map id fun i => .inl (.inr i)))
    fun w ⟨⟨h₁, h₂⟩, h₃⟩ => by
      by_contra! h
      have hy : F _ _ := h false
      have hz : F _ _ := h true
      have h₄ := hF.trans h₁ (hF.trans (hF.symm hy) (hF.trans hz (hF.symm h₂)))
      have h₅ := hFS _ _ h₄
      have h₆ := hFS _ _ (hF.symm h₄)
      refine h₃ ⟨?_, ?_⟩
      · change w ∘ yz ∈ S
        convert h₅ using 1
        funext i
        rcases i with i | i <;> rfl
      · change w ∘ zy ∈ S
        convert h₆ using 1
        funext i
        rcases i with i | i <;> rfl
  refine ⟨ψ, hψ, fun x y h => hFψ h, fun x y z hy hz hxy hxz y' z' hy' hz' => ?_⟩
  have h : Sum.elim y' z' ∈ S ∧ Sum.elim z' y' ∈ S := by
    by_contra h
    have h₁ : Sum.elim x (Sum.elim (Sum.elim y z) (Sum.elim y' z')) ∘ yz = Sum.elim y' z' := by
      funext i
      rcases i with i | i <;> rfl
    have h₂ : Sum.elim x (Sum.elim (Sum.elim y z) (Sum.elim y' z')) ∘ zy = Sum.elim z' y' := by
      funext i
      rcases i with i | i <;> rfl
    obtain ⟨b, hb⟩ := hψY (Sum.elim x (Sum.elim (Sum.elim y z) (Sum.elim y' z')))
      ⟨⟨hy', hz'⟩, fun h' => h ⟨h₁ ▸ h'.1, h₂ ▸ h'.2⟩⟩
    rcases b with _ | _
    · refine hb ?_
      convert hxy using 1
      funext i
      rcases i with i | i <;> rfl
    · refine hb ?_
      convert hxz using 1
      funext i
      rcases i with i | i <;> rfl
  obtain ⟨x₁, h₁, h₂⟩ := hSF y' z' (hF.conjOver hy') (hF.conjOver hz') h.1
  obtain ⟨x₂, h₃, h₄⟩ := hSF z' y' (hF.conjOver hz') (hF.conjOver hy') h.2
  exact ⟨⟨x₁, hF.trans h₁ hy', h₂⟩, x₂, hF.trans h₃ hz', h₄⟩

end Supersimple

section Simple

variable [IsSimpleIn L 𝕄] [SmallerThan κ α] [SmallerThan κ E]

omit [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ A] [IsSimpleIn L 𝕄]
  [SmallerThan κ α] [SmallerThan κ E] in
omit κ in
/-- A conjugate of `x` over a set that contains `y` has the same class as `y` if `x` has. -/
theorem of_conjOver (hF : IsEquivOn L A y₀ F) (h : F x y) (hAE : A ⊆ E)
    (hx : L.ConjOver (E ∪ range y) x z) : F z y := by
  obtain ⟨σ, hσ, rfl⟩ := hx
  exact hF.image_left h (hσ.mono (hAE.trans subset_union_left)) (hσ.mono subset_union_right)

omit [SmallerThan κ A] in
/-- Let `y` and `z` have the same strong type over `E`, and let them be independent over `E`. If a
member of the class of `y` is independent from `y` over `E`, then `y` and `z` are equivalent. This
is the independence theorem. -/
theorem rel_of_forkIndep (hF : IsEquivOn L A y₀ F) (hAE : A ⊆ E) (hyz : L.SameLascarType E y z)
    (h : L.ForkIndep E (range y) (range z)) (hx : F x y)
    (hxy : L.ForkIndep E (range x) (range y)) : F y z := by
  obtain ⟨τ, hτ, rfl, hτE⟩ := hyz.exists_fixes
  have h₁ : L.SameLascarType E x (τ ∘ x) := hτE.comp x
  have h₂ : L.ForkIndep E (range (τ ∘ x)) (range (τ ∘ y)) := by
    rw [range_comp, range_comp]
    exact hxy.image_of_fixes forkSmall_isInvariant hτ
  simp only [forkIndep_iff_kimIndepSet] at h hxy h₂
  obtain ⟨x', hx₁, hx₂, -⟩ := KimIndepSet.exists_conjOver h₁ hxy h₂ h
  exact hF.trans (hF.symm (hF.of_conjOver hx hAE hx₁))
    (hF.of_conjOver (hF.image hx (hτ.mono hAE)) hAE hx₂)

end Simple

end IsEquivOn

section Simple

variable [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ A] [IsSimpleIn L 𝕄]
  [SmallerThan κ α]

include κ

/-- An automorphism that preserves the strong types over `E` and moves `D` to a set that is
independent from `B` over `E`. -/
theorem exists_fixes_sameLascarType_forkIndep (E D B : Set 𝕄) [SmallerThan κ E] [SmallerThan κ D]
    [SmallerThan κ B] : ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes E ∧ L.SameLascarType E (id : 𝕄 → 𝕄) σ ∧
      L.ForkIndep E (σ '' D) B := by
  obtain ⟨M, _, _, hEM, hM⟩ := exists_isModelSet_forkIndep L E B
  obtain ⟨σ, hσ, h⟩ := exists_fixes_forkIndep L M D B
  exact ⟨σ, hσ.mono hEM, SameLascarType.of_fixes hEM hσ id, by indep only [hM, h, hEM]⟩

/-- Let the classes of `y` and `z` be near. If `y'` belongs to the class of `y` and `z'` belongs to
the class of `z`, then all tuples with the same strong type as `y'` over `A ∪ {z'}` belong to the
class of `y`. So this class is bounded over `z'`. -/
theorem Near.rel_of_sameLascarType (h : Near L A F y z) (hF : IsEquivOn L A y₀ F) (hy : F y' y)
    (hz : F z' z) (hx : L.SameLascarType (A ∪ range z') y' x) : F y' x := by
  obtain ⟨⟨x₁, h₁, h₂⟩, -⟩ := h y' z' hy hz
  replace h₁ := hF.trans h₁ (hF.symm hy)
  obtain ⟨σ, -, hσ, hσx⟩ := exists_fixes_sameLascarType_forkIndep (L := L) (A ∪ range z')
    (range y') (range y' ∪ range x)
  rw [← range_comp] at hσx
  have h₃ : L.SameLascarType (A ∪ range z') y' (σ ∘ y') := hσ.comp y'
  obtain ⟨ρ, hρ, rfl, hρL⟩ := hx.exists_fixes
  refine hF.trans (hF.rel_of_forkIndep subset_union_left h₃
    (hσx.symm.mono_left subset_union_left) h₁ h₂) (hF.symm
      (hF.rel_of_forkIndep (x := ρ ∘ x₁) subset_union_left (hx.symm.trans h₃)
        (hσx.symm.mono_left subset_union_right) (hF.image h₁ (hρ.mono subset_union_left)) ?_))
  rw [range_comp, range_comp]
  exact h₂.image_of_fixes forkSmall_isInvariant hρ

end Simple

end P0112
