module

public import Formalized.P0037.Unique

/-!
# Comparing the two definitions of an additive generic

On an infinite stable field in any expansion of the ring language, the independence
criterion is equivalent to the condition that every definable set in the type has
finitely many translates covering the field.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language FirstOrder.Ring Cardinal Set

namespace P0037

variable {L : Language.{u, v}} {K : Type w} [Field K] [L.Structure K] {κ : Cardinal.{w}}
  [BigMonster L κ K] [RegularUncountable κ] [Infinite K]
  {C D : Set K} [SmallerThan κ C] {x : K}

include κ

section Translate

variable [FieldStructure L K] [IsSimpleIn L K]

/-- Translation invariance over any small base. -/
theorem Generic.translate_set [SmallerThan κ D] (ht : (L.completeTheory K).IsStable)
    (hx : Generic L C x) (hi : L.ForkIndep C {x} D) {b : K} (hb : b ∈ D) :
    ∃ σ : K ≃[L] K, σ.Fixes (C ∪ D) ∧ σ x = x + b := by
  obtain ⟨M, _, _, hs⟩ := exists_isModelSet_superset (L := L) (C ∪ D)
  obtain ⟨ρ, hρ, h⟩ := exists_fixes_forkIndep L (C ∪ D) {x} M
  rw [image_singleton] at h
  have hC := hρ.mono (subset_union_left (s := C))
  have hD : L.ForkIndep C {ρ x} D := by
    simpa only [image_singleton, hρ.image_eq_of_subset subset_union_right] using
      hi.image_of_fixes forkSmall_isInvariant hC
  have hm := (hx.image hC).extend (subset_union_left.trans hs)
    (show L.ForkIndep C {ρ x} M by indep only [hD, h])
  obtain ⟨τ, hτ, he⟩ := hm.translate ht (forkIndep_of_subset Subset.rfl _).symm
    (show b ∈ M from hs (.inr hb))
  exact ⟨ρ.symm.comp (τ.comp ρ),
    hρ.symm.comp ((hτ.mono (hs.trans subset_union_left)).comp hρ),
    by simp [he, add_map, hρ.symm b (.inr hb)]⟩

/-- A definable syndetic set contains every generic over its parameters. -/
theorem Syndetic.mem_generic (ht : (L.completeTheory K).IsStable)
    (h : Syndetic D) (hd : C.Definable₁ L D) (hx : Generic L C x) : x ∈ D := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨σ, hσ, hi⟩ := exists_fixes_forkIndep L C {x} (s : Set K)
  rw [image_singleton] at hi
  obtain ⟨b, hb, hmem⟩ := hs (σ x)
  obtain ⟨τ, hτ, he⟩ := (hx.image hσ).translate_set ht hi (show b ∈ (s : Set K) from hb)
  rw [unary_image hd hσ, unary_image hd (hτ.mono subset_union_left), he]
  exact hmem

end Translate

variable [CompatibleRing K]

/-- Finite covering by translates of every definable member of the type implies
the independence criterion. -/
theorem FormulaGeneric.generic (ι : Language.ring →ᴸ L) [ι.IsExpansionOn K]
    (ht : (L.completeTheory K).IsStable) (hx : FormulaGeneric L C x) : Generic L C x := by
  have : IsSimpleIn L K := ⟨ht.isSimple⟩
  have : FieldStructure L K := FieldStructure.of_expansion ι
  obtain ⟨y, hy⟩ := exists_generic (C := C) ι ht
  have h : L.ConjOver C (fun _ : Unit => x) (fun _ => y) := by
    refine conjOver_of_forall_realize fun n m ψ f b hb hψ => ?_
    let φ := ψ.relabel (Sum.map (fun _ => (0 : Fin 1)) id)
    have he (z : K) : φ.Realize (Sum.elim (fun _ => z) b) ↔
        ψ.Realize (Sum.elim ((fun _ : Unit => z) ∘ f) b) := by
      rw [Formula.realize_relabel, Sum.elim_comp_map]
      rfl
    have hd := unary_definable φ b hb
    exact (he y).1 ((hx _ hd ((he x).2 hψ)).mem_generic ht hd hy)
  obtain ⟨σ, hσ, he⟩ := h.symm
  exact (show σ y = x from congr_fun he ()) ▸ hy.image hσ

section Cover

omit [CompatibleRing K] [Infinite K]

variable [FieldStructure L K] [IsSimpleIn L K] {P : K → Prop} {op : K → K → K}

/-- If no finite collection of shifts works, a shift missing one half of a block
of independent generics can be chosen independent of the other half. -/
private theorem split_block (hd : C.Definable₁ L D) (hx : Generic L C x) (hmem : x ∈ D)
    (hx' : P x) (hp : ∀ (σ : K ≃[L] K) a, P a → P (σ a))
    (hop : ∀ (σ : K ≃[L] K) a b, σ (op a b) = op (σ a) (σ b))
    (hact : ∀ {a t}, Generic L C a → L.ForkIndep C {a} {t} → P t →
      ∃ σ : K ≃[L] K, σ.Fixes C ∧ σ a = op t a)
    (h : ¬ ∃ s : Finset K, (∀ b ∈ s, P b) ∧ ∀ z, P z → ∃ b ∈ s, op z b ∈ D)
    {k : ℕ} {Y : Set K} (hY : x ∈ Y) {σ : Bool × Fin k → K ≃[L] K}
    (hσ : ∀ i, (σ i).Fixes C) (hi : L.IndepFam C fun i => σ i '' Y) :
    ∃ t, (∀ j, op t (σ (true, j) x) ∈ D) ∧ (∀ j, op t (σ (false, j) x) ∉ D) := by
  classical
  let f (i : Bool) (j : Fin k) := σ (i, j) x
  have hind : L.ForkIndep C (range (f true)) (range (f false)) := by
    apply hi.forkIndep (s := {i | i.1 = true}) (t := {i | i.1 = false})
    · exact Set.disjoint_left.2 fun _ hi hj => nomatch (Eq.trans (Eq.symm hi) hj : true = false)
    · exact range_subset_iff.2 fun j => mem_iUnion₂.2 ⟨(true, j), rfl, x, hY, rfl⟩
    exact range_subset_iff.2 fun j => .inr (mem_iUnion₂.2 ⟨(false, j), rfl, x, hY, rfl⟩)
  let s := Finset.univ.image (f false)
  have hs : ∀ b ∈ s, P b := by
    intro b hb
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    exact hp _ _ hx'
  have h' : ¬ ∀ z, P z → ∃ b ∈ s, op z b ∈ D := fun ha => h ⟨_, hs, ha⟩
  push Not at h'
  obtain ⟨z, hz', hz⟩ := h'
  obtain ⟨ρ, hρ, he⟩ := exists_fixes_forkIndep L (C ∪ range (f false)) {z} (range (f true))
  rw [image_singleton] at he
  have ht' : L.ForkIndep C (range (f true)) {ρ z} := by indep only [hind, he]
  refine ⟨ρ z, fun j => ?_, fun j => ?_⟩
  · have hg := hx.image (hσ (true, j))
    obtain ⟨τ, hτ, e⟩ := hact hg
      (ht'.mono_left (singleton_subset_iff.2 (mem_range_self j))) (hp ρ _ hz')
    rw [← e, ← unary_image hd hτ, ← unary_image hd (hσ _)]
    exact hmem
  have h' := hz (f false j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  rw [unary_image hd (hρ.mono subset_union_left), hop, hρ _ (.inr (mem_range_self j))] at h'
  exact h'

/-- An invariant operation preserving the type of a generic over independent arguments
gives finite covers of the domain `P`. Apply this to addition on the field or multiplication
on its nonzero elements. -/
theorem Generic.covering (ht : (L.completeTheory K).IsStable) (hx : Generic L C x)
    (hd : C.Definable₁ L D) (hmem : x ∈ D)
    (hx' : P x) (hp : ∀ (σ : K ≃[L] K) a, P a → P (σ a))
    (hop : ∀ (σ : K ≃[L] K) a b, σ (op a b) = op (σ a) (σ b))
    (hdef : ∀ {A : Set K}, A.Definable₁ L D → ∀ {b}, b ∈ A → A.Definable₁ L {z | op z b ∈ D})
    (hact : ∀ {M : Set K} [SmallerThan κ M] {a t},
      Generic L M a → L.ForkIndep M {a} {t} → P t →
      ∃ σ : K ≃[L] K, σ.Fixes M ∧ σ a = op t a) :
    ∃ s : Finset K, (∀ b ∈ s, P b) ∧ ∀ z, P z → ∃ b ∈ s, op z b ∈ D := by
  by_contra h
  obtain ⟨M, _, _, hs⟩ := exists_isModelSet_superset (L := L) C
  obtain ⟨ρ, hρ, hi⟩ := exists_fixes_forkIndep L C {x} M
  rw [image_singleton] at hi
  have hg := (hx.image hρ).extend hs hi
  have hd' : M.Definable₁ L D := Definable.mono hd hs
  let Y := M ∪ {ρ x}
  have hy : ρ x ∈ Y := .inr rfl
  have ht' := hdef (show Y.Definable₁ L D from Definable.mono hd' subset_union_left) hy
  obtain ⟨k, hk⟩ := stable_bound.{u, v, w, 0} (M := M) ht ht'
  obtain ⟨σ, hσ, hσ'⟩ := copies (L := L) M Y (Bool × Fin k)
  obtain ⟨t, h₁, h₂⟩ := split_block hd' hg ((unary_image hd hρ _).1 hmem)
    (hp ρ _ hx') hp hop hact h hy hσ hσ'
  have e (i) : op ((σ i).symm t) (ρ x) ∈ D ↔ op t (σ i (ρ x)) ∈ D := by
    rw [unary_image hd' (hσ i), hop, Language.Equiv.apply_symm_apply]
  let f (b : Bool) : Fin k ↪ Bool × Fin k := ⟨fun j => (b, j), fun _ _ e => (Prod.mk.inj e).2⟩
  exact hk σ hσ hσ' t (f true) (f false) (fun j => (e _).2 (h₁ j))
    (fun j => mt (e _).1 (h₂ j))

end Cover

/-- The independence criterion implies genericity by finite translates. -/
theorem Generic.formulaGeneric (ι : Language.ring →ᴸ L) [ι.IsExpansionOn K]
    (ht : (L.completeTheory K).IsStable) (hx : Generic L C x) : FormulaGeneric L C x := by
  have : IsSimpleIn L K := ⟨ht.isSimple⟩
  have : FieldStructure L K := FieldStructure.of_expansion ι
  intro D hd hmem
  have h := hx.covering (P := fun _ => True) (op := (· + ·)) ht hd hmem trivial
    (fun _ _ _ => trivial) (fun σ a b => add_map σ a b) (translate_definable ι)
  obtain ⟨s, _, hs⟩ := h fun {M} _ {a t} hg hi _ => by
    obtain ⟨σ, hσ, he⟩ := hg.translate_set ht hi (show t ∈ {t} from rfl)
    exact ⟨σ, hσ.mono subset_union_left, he.trans (add_comm _ _)⟩
  exact ⟨s, fun z => hs z trivial⟩

/-- Equivalence between genericity by independence and by finite coverings. -/
theorem generic_iff_formulaGeneric (ι : Language.ring →ᴸ L) [ι.IsExpansionOn K]
    (ht : (L.completeTheory K).IsStable) : Generic L C x ↔ FormulaGeneric L C x :=
  ⟨Generic.formulaGeneric ι ht, FormulaGeneric.generic ι ht⟩

end P0037
