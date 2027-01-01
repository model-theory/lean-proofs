module

public import Formalized.P0110.Free
public import Mathlib.Order.Ideal
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Countable
import Mathlib.Order.Filter.Cofinite

/-!
# P0110: the generic structure

There is a rich point-line structure on the natural numbers: `P0110.exists_rich`. It is the union of
a chain of finite structures in `𝒦`, each of which is strong in the next one. The chain is built
with free amalgams. All tasks, the extension of a given isomorphism and the addition of a given
number to the universe, correspond to cofinal sets in the partially ordered set of the finite
structures.

The extension property is stated for structures on the sets `Fin n`. By `P0110.Rich.extend'` it
holds for finite subsets of structures on an arbitrary type.
-/

@[expose] public section

namespace P0110

open Finset PLS

namespace PLS

variable {Ω : Type*} {S : PLS Ω}

/-- Every structure with one element belongs to `𝒦`. -/
theorem inK_singleton (u : Ω) : S.InK {u} := by
  classical
  refine ⟨fun F hF _ => ?_, fun X hX => ?_⟩
  · have : S.thru F u = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro l hl
      rw [mem_thru] at hl
      obtain rfl := mem_singleton.1 (hF hl.1)
      exact not_I_self l hl.2
    simp [this]
  · rcases subset_singleton_iff.1 (coe_subset.1 hX.subset) with rfl | rfl
    · simp
    · rw [δ_singleton, card_singleton]
      cases S.kind u <;> simp [weight]

/-- A finite set is strong in the whole structure if it is strong in arbitrarily large finite sets.
-/
theorem strongIn_univ_of_forall {A : Finset Ω}
    (h : ∀ F : Finset Ω, ∃ V : Finset Ω, F ⊆ V ∧ S.StrongIn V A) : S.StrongIn Set.univ A := by
  classical
  refine ⟨⟨Set.subset_univ _, fun l _ => ?_, fun u _ => ?_⟩, fun X hX hAX => ?_⟩
  · obtain ⟨V, hV, hA⟩ := h {l}
    exact hA.1.line l (mem_coe.2 (singleton_subset_iff.1 hV))
  · obtain ⟨V, hV, hA⟩ := h {u}
    exact hA.1.point u (mem_coe.2 (singleton_subset_iff.1 hV))
  · obtain ⟨V, hV, hA⟩ := h X
    exact hA.2 X (hX.mono (Set.subset_univ _) (coe_subset.2 hV)) hAX

theorem IsoOn.strongIn_iff_of_id {S' : PLS Ω} {U V : Set Ω} (h : IsoOn S S' id U) (hV : V ⊆ U)
    {A : Finset Ω} (hA : (A : Set Ω) ⊆ V) : S'.StrongIn V A ↔ S.StrongIn V A := by
  classical
  simpa using h.strongIn_image hV hA

end PLS

/-! ### Finite approximations -/

/-- A finite approximation of the generic structure: a finite set of natural numbers with a
structure in `𝒦`. The values of the structure `S` outside the set `V` have no meaning. -/
structure State where
  /-- The structure. -/
  S : PLS ℕ
  /-- The finite set. -/
  V : Finset ℕ
  /-- The finite set with the structure belongs to `𝒦`. -/
  inK : S.InK V

namespace State

/-- The order of the approximations: `s ≤ t` if `s` is a strong substructure of `t`. -/
instance : Preorder State where
  le s t := IsoOn s.S t.S id s.V ∧ t.S.StrongIn t.V s.V
  le_refl s := ⟨IsoOn.refl _ _, strongIn_self _⟩
  le_trans _ _ u h₁ h₂ := ⟨h₂.1.comp h₁.1 h₁.2.subset, u.inK.good.strongIn_trans h₂.2
    ((h₂.1.strongIn_iff_of_id subset_rfl h₁.2.subset).2 h₁.2)⟩

theorem le_def {s t : State} : s ≤ t ↔ IsoOn s.S t.S id s.V ∧ t.S.StrongIn t.V s.V := Iff.rfl

theorem subset_of_le {s t : State} (h : s ≤ t) : s.V ⊆ t.V := coe_subset.1 h.2.subset

/-- Every approximation has an extension that realizes a given extension of a strong subset. -/
theorem exists_extend (s : State) {X : Type} {S' : PLS X} {U A : Finset X} (hU : S'.InK U)
    (hA : S'.StrongIn U A) {f : X → ℕ} (hf : IsoOn S' s.S f A)
    (hA' : s.S.StrongIn s.V (A.image f)) :
    ∃ t, s ≤ t ∧ ∃ h : X → ℕ, IsoOn S' t.S h U ∧ (∀ x ∈ A, h x = f x) ∧
      t.S.StrongIn t.V (U.image h) := by
  classical
  obtain ⟨g, hg⟩ := Set.countable_iff_exists_injOn.1 U.countable_toSet
  -- all numbers in `s.V` are smaller than `N`
  obtain ⟨N, hN⟩ : ∃ N, ∀ x ∈ s.V, x < N :=
    ⟨s.V.sup id + 1, fun x hx => Nat.lt_succ_of_le (le_sup (f := id) hx)⟩
  have hfV : ∀ x ∈ A, f x < N := fun x hx => hN _ (hA'.subset (mem_coe.2 (mem_image_of_mem f hx)))
  set h : X → ℕ := fun x => if x ∈ A then f x else g x + N with hh
  have h₁ : ∀ x ∈ A, h x = f x := fun x hx => by simp [hh, hx]
  have h₂ : ∀ x ∉ A, h x = g x + N := fun x hx => by simp [hh, hx]
  have hinj : Set.InjOn h U := by
    intro x hx y hy e
    by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
    · rw [h₁ x hxA, h₁ y hyA] at e
      exact hf.injOn hxA hyA e
    · rw [h₁ x hxA, h₂ y hyA] at e
      have := hfV x hxA
      omega
    · rw [h₂ x hxA, h₁ y hyA] at e
      have := hfV y hyA
      omega
    · rw [h₂ x hxA, h₂ y hyA] at e
      exact hg hx hy (by omega)
  obtain ⟨T, k₁, k₂, k₃, k₄, k₅, -⟩ := exists_amalgam hU s.inK hA hf hA' hinj
    (Set.injOn_id (s.V : Set ℕ)) h₁ fun x _ y hy e => by
      by_contra hxA
      have := hN y hy
      rw [h₂ x hxA] at e
      simp only [id] at e
      omega
  rw [image_id] at k₃ k₄ k₅
  exact ⟨⟨T, _, k₃⟩, ⟨k₂, k₅⟩, h, k₁, h₁, k₄⟩

/-- The approximations that contain the number `x`. -/
def withElement (x : ℕ) : Order.Cofinal State where
  carrier := {t | x ∈ t.V}
  isCofinal s := by
    classical
    by_cases hx : x ∈ s.V
    · exact ⟨s, hx, le_rfl⟩
    -- a structure with one point
    let P : PLS Unit := ⟨fun _ => .p, fun _ _ => False, fun _ _ => False, False.elim, False.elim,
      False.elim, False.elim⟩
    obtain ⟨T, -, k₂, k₃, -, k₅, -⟩ := exists_amalgam (g := fun _ => 0) (f₁ := fun _ => x)
      (inK_singleton (S := P) ()) s.inK (inK_singleton (S := P) ()).good.strongIn_empty
      (by constructor <;> simp) (by simpa using s.inK.good.strongIn_empty)
      (by simp) (Set.injOn_id (s.V : Set ℕ)) (by simp) fun _ _ y hy e => absurd (e ▸ hy) hx
    rw [image_id] at k₃ k₅
    exact ⟨⟨T, _, k₃⟩, by simp, k₂, k₅⟩

/-- The approximations in which a given request, the extension of a map `f` from `A` to `Fin n`, is
satisfied or has become meaningless. -/
def withExtension {n : ℕ} (S' : PLS (Fin n)) (A : Finset (Fin n)) (f : Fin n → ℕ) :
    Order.Cofinal State where
  carrier := {t | S'.InK univ → S'.StrongIn ↑(univ : Finset (Fin n)) A → IsoOn S' t.S f A →
    t.S.StrongIn t.V (A.image f) → ∃ h : Fin n → ℕ, IsoOn S' t.S h Set.univ ∧
      (∀ x ∈ A, h x = f x) ∧ t.S.StrongIn t.V (univ.image h)}
  isCofinal s := by
    by_cases h : S'.InK univ ∧ S'.StrongIn ↑(univ : Finset (Fin n)) A ∧ IsoOn S' s.S f A ∧
        s.S.StrongIn s.V (A.image f)
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := h
      obtain ⟨t, hst, g, hg, hgA, hgV⟩ := s.exists_extend h₁ h₂ h₃ h₄
      exact ⟨t, fun _ _ _ _ => ⟨g, by simpa using hg, hgA, hgV⟩, hst⟩
    · exact ⟨s, fun h₁ h₂ h₃ h₄ => absurd ⟨h₁, h₂, h₃, h₄⟩ h, le_rfl⟩

end State

/-! ### The limit -/

/-- There are only finitely many point-line structures on a finite set. -/
instance {X : Type*} [Finite X] : Finite (PLS X) :=
  Finite.of_injective (fun S : PLS X => (S.kind, S.I, S.R)) fun S S' h => by
    cases S
    cases S'
    simp_all

/-- **The generic structure.** There is a rich structure on the natural numbers. -/
theorem exists_rich : ∃ S : PLS ℕ, Rich S := by
  classical
  -- a sequence of approximations that meets all cofinal sets
  let ι := ℕ ⊕ (Σ n, PLS (Fin n) × Finset (Fin n) × (Fin n → ℕ)) × ℕ
  let _ : Encodable ι := Encodable.ofCountable ι
  let 𝒟 : ι → Order.Cofinal State := Sum.elim State.withElement fun r =>
    State.withExtension r.1.2.1 r.1.2.2.1 r.1.2.2.2
  let P : PLS ℕ := ⟨fun _ => .p, fun _ _ => False, fun _ _ => False, False.elim, False.elim,
    False.elim, False.elim⟩
  let σ : ℕ → State := Order.sequenceOfCofinals ⟨P, {0}, inK_singleton 0⟩ 𝒟
  have hσ : Monotone σ := Order.sequenceOfCofinals.monotone _ _
  have hσ𝒟 : ∀ i, σ (Encodable.encode i + 1) ∈ 𝒟 i := Order.sequenceOfCofinals.encode_mem _ _
  have hV : ∀ F : Finset ℕ, ∀ m, ∃ t, m ≤ t ∧ F ⊆ (σ t).V := by
    intro F m
    have h : ∀ x, ∃ t, x ∈ (σ t).V := fun x => ⟨_, hσ𝒟 (.inl x)⟩
    choose N hN using h
    exact ⟨max m (F.sup N), le_max_left _ _, fun x hx =>
      State.subset_of_le (hσ ((le_sup hx).trans (le_max_right _ _))) (hN x)⟩
  -- the limit
  obtain ⟨S, hS, -⟩ := exists_glue (ι := ℕ) (X := fun _ => ℕ) (Y := ℕ) (fun m => (σ m).S)
    (fun m => ((σ m).V : Set ℕ)) (fun _ => id) (fun _ => Set.injOn_id _)
    (by
      rintro r t y hy _ hy' rfl
      rcases le_total r t with h | h
      exacts [((hσ h).1.kind y hy).symm, (hσ h).1.kind y hy'])
    (by
      rintro r t y hy z hz _ hy' _ hz' rfl rfl
      rcases le_total r t with h | h
      exacts [((hσ h).1.inc y hy z hz).2, ((hσ h).1.inc y hy' z hz').1])
    (by
      rintro r t y hy z hz _ hy' _ hz' rfl rfl
      rcases le_total r t with h | h
      exacts [((hσ h).1.adj y hy z hz).2, ((hσ h).1.adj y hy' z hz').1])
  have hK : ∀ m, S.InK (σ m).V := fun m => by
    simpa using ((hS m).inK_image subset_rfl).2 (σ m).inK
  have hs : ∀ m, S.StrongIn Set.univ (σ m).V := fun m => strongIn_univ_of_forall fun F => by
    obtain ⟨t, hmt, ht⟩ := hV F m
    exact ⟨_, ht, ((hS t).strongIn_iff_of_id subset_rfl (hσ hmt).2.subset).2 (hσ hmt).2⟩
  have hgood : S.Good Set.univ := by
    refine ⟨fun X hX => ?_, fun X _ => ?_⟩ <;> obtain ⟨t, -, ht⟩ := hV X 0
    · exact (hK t).of_closedIn (hX.mono (Set.subset_univ _) (coe_subset.2 ht))
    · exact ⟨_, ht, hs t⟩
  refine ⟨S, hgood, fun n S' hS' A hA f hf hA' => ?_⟩
  obtain ⟨m, -, hm⟩ := hV (A.image f) 0
  -- the request is considered at a late stage
  obtain ⟨k, hk⟩ : ∃ k, m ≤ Encodable.encode (.inr (⟨n, S', A, f⟩, k) : ι) := by
    have hinj : Function.Injective fun k => Encodable.encode (.inr (⟨n, S', A, f⟩, k) : ι) :=
      fun k k' h => by simpa using h
    exact (hinj.nat_tendsto_atTop.eventually_ge_atTop m).exists
  set t := Encodable.encode (.inr (⟨n, S', A, f⟩, k) : ι) + 1 with ht
  have hmt : A.image f ⊆ (σ t).V := hm.trans (State.subset_of_le (hσ (by omega)))
  have hinv : IsoOn S (σ t).S id (σ t).V := by
    simpa using (hS t).of_comp (k := id) (IsoOn.refl _ _)
  have key : σ t ∈ 𝒟 (.inr (⟨n, S', A, f⟩, k)) := hσ𝒟 _
  obtain ⟨h, h₁, h₂, h₃⟩ := key hS' (by simpa using hA)
    (hinv.comp hf fun x hx => hmt (mem_image_of_mem f hx))
    (((hS t).strongIn_iff_of_id subset_rfl (coe_subset.2 hmt)).1
      ((hgood.strongIn_iff (hs t) hmt).2 hA'))
  have hmap : Set.MapsTo h Set.univ (σ t).V := fun x _ =>
    h₃.subset (mem_coe.2 (mem_image_of_mem h (mem_univ x)))
  exact ⟨h, (hS t).comp h₁ hmap, h₂, hgood.strongIn_trans (hs t)
    (((hS t).strongIn_iff_of_id subset_rfl h₃.subset).2 h₃)⟩

/-- The extension property for finite subsets of a structure on an arbitrary type. -/
theorem Rich.extend' {S : PLS ℕ} (hS : Rich S) {Ω : Type*} [DecidableEq Ω] {S' : PLS Ω}
    {U A : Finset Ω} (hU : S'.InK U) (hA : S'.StrongIn U A) {f : Ω → ℕ} (hf : IsoOn S' S f A)
    (hA' : S.StrongIn Set.univ (A.image f)) :
    ∃ h : Ω → ℕ, IsoOn S' S h U ∧ (∀ x ∈ A, h x = f x) ∧
      S.StrongIn Set.univ (U.image h) := by
  -- an enumeration of `U`
  set e : Fin #U → Ω := fun i => U.equivFin.symm i with he
  have hinj : Function.Injective e := Subtype.val_injective.comp U.equivFin.symm.injective
  have hrange : ∀ x ∈ U, ∃ i, e i = x := fun x hx => ⟨U.equivFin ⟨x, hx⟩, by simp [he]⟩
  have hUe : (univ : Finset (Fin #U)).image e = U := by
    ext x
    simp only [mem_image, mem_univ, true_and]
    exact ⟨by rintro ⟨i, rfl⟩; exact (U.equivFin.symm i).2, hrange x⟩
  have hiso : IsoOn (S'.comap e) S' e Set.univ := isoOn_comap hinj.injOn
  set A' : Finset (Fin #U) := univ.filter fun i => e i ∈ A with hA'
  have hAe : A'.image e = A := by
    ext x
    simp only [hA', mem_image, mem_filter, mem_univ, true_and]
    refine ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hx => ?_⟩
    obtain ⟨i, rfl⟩ := hrange x (hA.subset hx)
    exact ⟨i, hx, rfl⟩
  have hUe' : e '' Set.univ = U := by
    simpa using congrArg (fun Z : Finset Ω => (Z : Set Ω)) hUe
  obtain ⟨h, h₁, h₂, h₃⟩ := hS.extend #U (S'.comap e)
    ((hiso.inK_image (Set.subset_univ _)).1 (hUe.symm ▸ hU)) A'
    ((hiso.strongIn_image subset_rfl (Set.subset_univ _)).1 (by rwa [hAe, hUe'])) (f ∘ e)
    (hf.comp (hiso.mono (Set.subset_univ _)) fun i hi => (mem_filter.1 hi).2)
    (by rwa [← image_image, hAe])
  -- the map on `U`
  set h' : Ω → ℕ := fun x => if hx : x ∈ U then h (U.equivFin ⟨x, hx⟩) else 0 with hh'
  have hh : h' ∘ e = h := by
    funext i
    simp [hh', he]
  refine ⟨h', ?_, fun x hx => ?_, ?_⟩
  · rw [← hUe']
    exact hiso.of_comp (hh ▸ h₁)
  · obtain ⟨i, rfl⟩ := hrange x (hA.subset hx)
    exact (congrFun hh i).trans (h₂ i (mem_filter.2 ⟨mem_univ i, hx⟩))
  · rwa [← hUe, image_image, hh]

end P0110
