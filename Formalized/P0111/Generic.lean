module

public import Formalized.P0111.Glue
public import Mathlib.Order.Ideal

/-!
# P0111: the generic structure

There is a rich structure on the natural numbers: `P0111.exists_rich`. It is the union of a chain of
finite good structures, each of which is strong in the next one. The chain is built with free
amalgams (`P0111.Str.exists_amalgam`), which are the case of the gluing lemma where no edge joins
the two parts. All tasks, the extension of a given isomorphism and the addition of a given number to
the universe, correspond to cofinal sets in the partially ordered set of the finite structures.

The extension property is stated for structures on the sets `Fin n`. By `P0111.Rich.extend'` it
holds for finite subsets of structures on an arbitrary type.
-/

@[expose] public section

universe u

namespace P0111

open Finset Str

namespace Str

variable {Ω : Type*} {S : Str Ω}

/-- A set that consists of one point is good. -/
theorem good_singleton {x : Ω} (hx : S.lev x = 0) : S.Good {x} := by
  classical
  have hI : ∀ y l, y ∈ ({x} : Set Ω) → l ∈ ({x} : Set Ω) → S.inc y l = 0 := by
    rintro y l - rfl
    exact ite_eq_right fun h => S.I_right h hx
  have hload : ∀ F : Finset Ω, (F : Set Ω) ⊆ {x} → S.load F x = 0 := fun F hF =>
    sum_eq_zero fun l hl => hI x l rfl (hF hl)
  refine ⟨fun F A hF hA => ?_, fun X hX => ?_, fun X hX => ⟨{x}, ?_, ?_⟩⟩
  · have h₁ : ∑ y ∈ A, max (S.load F y - a) 0 = 0 := sum_eq_zero fun y hy => by
      obtain rfl : y = x := hA hy
      rw [hload F hF, max_eq_right (by linarith [a_pos])]
    have h₂ : ∑ l ∈ F, S.cap l = 0 := sum_eq_zero fun l hl => by
      obtain rfl : l = x := hF hl
      exact ite_eq_left hx
    rw [h₁, h₂, mul_zero]
  · have hXx : X ⊆ {x} := by simpa [← coe_subset] using hX.subset
    have hcard : #(S.pts X) < N 1 := by
      have h₁ : #(S.pts X) ≤ #X := card_le_card (filter_subset _ _)
      have h₂ : #X ≤ 1 := (card_le_card hXx).trans_eq (card_singleton x)
      have h₃ := two_le_N one_ne_zero
      omega
    rw [f_eq_zero hcard]
    rcases subset_singleton_iff.1 hXx with rfl | rfl
    · simp [δ]
    · have : S.price {x} x x = 0 := ite_eq_right (S.R_irrefl x)
      simp [δ, this, hload {x} (by simp), weight, hx, a_pos.le]
  · simpa [← coe_subset] using hX
  · rw [coe_singleton]
    exact closedIn_self _

/-- A set is strong in the whole structure if it is strong in arbitrarily large finite sets. -/
theorem strongIn_univ_of_forall {A : Set Ω}
    (h : ∀ F : Finset Ω, ∃ V : Set Ω, ↑F ⊆ V ∧ S.StrongIn V A) : S.StrongIn Set.univ A := by
  refine ⟨⟨Set.subset_univ _, fun l _ => ?_, fun x _ => ?_⟩, fun X hX hXA => ?_⟩
  · obtain ⟨V, hV, hA⟩ := h {l}
    exact hA.closed.line l (hV (mem_coe.2 (mem_singleton_self l)))
  · obtain ⟨V, hV, hA⟩ := h {x}
    exact hA.closed.point x (hV (mem_coe.2 (mem_singleton_self x)))
  · obtain ⟨V, hV, hA⟩ := h X
    exact hA.gain X (hX.mono hV (Set.subset_univ _)) hXA

/-- Two structures that agree on `U` have the same strong subsets of subsets of `U`. -/
theorem IsoOn.strongIn_iff_of_id {S' : Str Ω} {U V A : Set Ω} (h : IsoOn S S' id U) (hV : V ⊆ U)
    (hA : A ⊆ V) : S'.StrongIn V A ↔ S.StrongIn V A := by
  simpa using h.strongIn_image hV hA

/-- Two structures that agree on `U` have the same good subsets of `U`. -/
theorem IsoOn.good_iff_of_id {S' : Str Ω} {U V : Set Ω} (h : IsoOn S S' id U) (hV : V ⊆ U) :
    S'.Good V ↔ S.Good V := by
  simpa using h.good_image hV

/-- **Free amalgams.** Let `U₁` and `U₂` be good sets in two structures, and let `g` be an
isomorphism from a strong subset `A` of `U₁` onto a strong subset of `U₂`. Let `p₁` and `p₂` be
injective maps of `U₁` and `U₂` into a type `Y` whose images overlap exactly as `g` says. Then there
is a structure on `Y` for which `p₁` and `p₂` are isomorphisms onto strong subsets of the union of
the images, and for which this union is good. -/
theorem exists_amalgam {X₁ X₂ : Type u} {Y : Type*} {S₁ : Str X₁} {S₂ : Str X₂} {U₁ A : Set X₁}
    {U₂ : Set X₂} {g : X₁ → X₂} (h₁ : S₁.Good U₁) (h₂ : S₂.Good U₂) (hA : S₁.StrongIn U₁ A)
    (hg : IsoOn S₁ S₂ g A) (hA' : S₂.StrongIn U₂ (g '' A)) {p₁ : X₁ → Y} {p₂ : X₂ → Y}
    (i₁ : Set.InjOn p₁ U₁) (i₂ : Set.InjOn p₂ U₂) (hp : ∀ x ∈ A, p₁ x = p₂ (g x))
    (hp' : ∀ x ∈ U₁, ∀ y ∈ U₂, p₁ x = p₂ y → x ∈ A) :
    ∃ T : Str Y, IsoOn S₁ T p₁ U₁ ∧ IsoOn S₂ T p₂ U₂ ∧ T.Good (p₁ '' U₁ ∪ p₂ '' U₂) ∧
      T.StrongIn (p₁ '' U₁ ∪ p₂ '' U₂) (p₁ '' U₁) ∧
      T.StrongIn (p₁ '' U₁ ∪ p₂ '' U₂) (p₂ '' U₂) := by
  obtain ⟨T, k₁, k₂, hI, hR⟩ := exists_glue_two hg (Set.mapsTo_iff_image_subset.2 hA'.subset) i₁ i₂
    hp hp'
  -- the common part
  have e₁ : p₁ '' U₁ ∩ p₂ '' U₂ = p₁ '' A := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, z, hz, h⟩
      exact ⟨x, hp' x hx z hz h.symm, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hA.subset hx, rfl⟩, g x, hA'.subset ⟨x, hx, rfl⟩, (hp x hx).symm⟩
  have e₂ : p₁ '' A = p₂ '' (g '' A) := by
    rw [Set.image_image]
    exact Set.image_congr hp
  have hT : T.Glued (p₁ '' U₁) (p₂ '' U₂) := by
    refine ⟨(k₁.good_image subset_rfl).2 h₁, (k₂.good_image subset_rfl).2 h₂, ?_, ?_,
      fun x _ l _ h => hI x l h, fun x _ hx y _ hy h => ?_⟩
    · rw [e₁]
      exact (k₁.strongIn_image subset_rfl hA.subset).2 hA
    · rw [e₁, e₂]
      exact (k₂.strongIn_image subset_rfl hA'.subset).2 hA'
    · rcases hR x y h with h | h
      exacts [absurd h.2 hy, absurd h.1 hx]
  exact ⟨T, k₁, k₂, hT.good, hT.strongIn_left, hT.strongIn_right⟩

end Str

/-! ### Finite approximations -/

/-- A finite approximation of the generic structure: a finite set of natural numbers with a
structure for which it is good. The values of the structure `S` outside the set `V` have no
meaning. -/
structure State where
  /-- The structure. -/
  S : Str ℕ
  /-- The finite set. -/
  V : Finset ℕ
  /-- The finite set is good. -/
  good : S.Good (V : Set ℕ)

namespace State

/-- The order of the approximations: `s ≤ t` if `s` is a strong substructure of `t`. -/
instance : Preorder State where
  le s t := IsoOn s.S t.S id s.V ∧ t.S.StrongIn t.V s.V
  le_refl s := ⟨IsoOn.refl _ _, strongIn_self _⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₂.1.comp h₁.1 h₁.2.subset,
    h₂.2.trans ((h₂.1.strongIn_iff_of_id subset_rfl h₁.2.subset).2 h₁.2)⟩

theorem subset_of_le {s t : State} (h : s ≤ t) : s.V ⊆ t.V := coe_subset.1 h.2.subset

/-- Every approximation has an extension that realizes a given extension of a strong subset. -/
theorem exists_extend (s : State) {X : Type} {S' : Str X} {U : Finset X} {A : Set X}
    (hU : S'.Good (U : Set X)) (hA : S'.StrongIn (U : Set X) A) {g : X → ℕ} (hg : IsoOn S' s.S g A)
    (hA' : s.S.StrongIn s.V (g '' A)) :
    ∃ t, s ≤ t ∧ ∃ h : X → ℕ, IsoOn S' t.S h U ∧ (∀ x ∈ A, h x = g x) ∧
      t.S.StrongIn t.V (h '' U) := by
  classical
  obtain ⟨e, he⟩ := Set.countable_iff_exists_injOn.1 U.countable_toSet
  -- all numbers in `s.V` are smaller than `n`
  obtain ⟨n, hn⟩ : ∃ n, ∀ x ∈ s.V, x < n :=
    ⟨s.V.sup id + 1, fun x hx => Nat.lt_succ_of_le (le_sup (f := id) hx)⟩
  have hgV : ∀ x ∈ A, g x < n := fun x hx => hn _ (hA'.subset ⟨x, hx, rfl⟩)
  set h : X → ℕ := fun x => if x ∈ A then g x else e x + n with hh
  have h₁ : ∀ x ∈ A, h x = g x := fun x hx => by simp [hh, hx]
  have h₂ : ∀ x ∉ A, h x = e x + n := fun x hx => by simp [hh, hx]
  have hinj : Set.InjOn h U := by
    intro x hx y hy hxy
    by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
    · rw [h₁ x hxA, h₁ y hyA] at hxy
      exact hg.injOn hxA hyA hxy
    · rw [h₁ x hxA, h₂ y hyA] at hxy
      have := hgV x hxA
      omega
    · rw [h₂ x hxA, h₁ y hyA] at hxy
      have := hgV y hyA
      omega
    · rw [h₂ x hxA, h₂ y hyA] at hxy
      exact he hx hy (by omega)
  obtain ⟨T, k₁, k₂, k₃, k₄, k₅⟩ := exists_amalgam hU s.good hA hg hA' hinj
    (Set.injOn_id (s.V : Set ℕ)) h₁ fun x _ y hy hxy => by
      by_contra hxA
      have := hn y hy
      rw [h₂ x hxA] at hxy
      simp only [id] at hxy
      omega
  rw [Set.image_id, ← coe_image, ← coe_union] at k₃ k₄ k₅
  exact ⟨⟨T, _, k₃⟩, ⟨k₂, k₅⟩, h, k₁, h₁, by rwa [← coe_image]⟩

/-- The approximations that contain the number `x`. -/
def withElement (x : ℕ) : Order.Cofinal State where
  carrier := {t | x ∈ t.V}
  isCofinal s := by
    classical
    by_cases hx : x ∈ s.V
    · exact ⟨s, hx, le_rfl⟩
    -- a structure with one point
    let P : Str Unit := ⟨fun _ => 0, fun _ _ => False, fun _ _ => False, False.elim, False.elim,
      False.elim, False.elim, fun _ => id⟩
    have hP : P.Good {()} := good_singleton rfl
    obtain ⟨T, -, k₂, k₃, -, k₅⟩ := exists_amalgam (g := fun _ => 0) (p₁ := fun _ => x) hP s.good
      hP.strongIn_empty (by constructor <;> simp) (by simpa using s.good.strongIn_empty)
      (by simp) (Set.injOn_id (s.V : Set ℕ)) (by simp) fun _ _ y hy e => absurd (e ▸ hy) hx
    have hV : (fun _ => x) '' ({()} : Set Unit) ∪ id '' (s.V : Set ℕ) = ↑(insert x s.V) := by
      simp
    rw [hV] at k₃ k₅
    rw [Set.image_id] at k₅
    exact ⟨⟨T, _, k₃⟩, mem_insert_self x s.V, k₂, k₅⟩

/-- The approximations in which a given request, the extension of a map `g` from `A` to `Fin n`, is
satisfied or has become meaningless. -/
def withExtension {n : ℕ} (S' : Str (Fin n)) (A : Set (Fin n)) (g : Fin n → ℕ) :
    Order.Cofinal State where
  carrier := {t | S'.Good Set.univ → S'.StrongIn Set.univ A → IsoOn S' t.S g A →
    t.S.StrongIn t.V (g '' A) → ∃ h : Fin n → ℕ, IsoOn S' t.S h Set.univ ∧
      (∀ x ∈ A, h x = g x) ∧ t.S.StrongIn t.V (Set.range h)}
  isCofinal s := by
    by_cases h : S'.Good Set.univ ∧ S'.StrongIn Set.univ A ∧ IsoOn S' s.S g A ∧
        s.S.StrongIn s.V (g '' A)
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := h
      rw [← coe_univ] at h₁ h₂
      obtain ⟨t, hst, h, hh, hhA, hhV⟩ := s.exists_extend h₁ h₂ h₃ h₄
      rw [coe_univ] at hh hhV
      rw [Set.image_univ] at hhV
      exact ⟨t, fun _ _ _ _ => ⟨h, hh, hhA, hhV⟩, hst⟩
    · exact ⟨s, fun h₁ h₂ h₃ h₄ => absurd ⟨h₁, h₂, h₃, h₄⟩ h, le_rfl⟩

end State

/-! ### The limit -/

/-- There are only countably many structures on a finite set. -/
instance {X : Type*} [Finite X] : Countable (Str X) :=
  Function.Injective.countable (f := fun S : Str X => (S.lev, S.I, S.R)) fun S S' h => by
    cases S
    cases S'
    simp_all

/-- **The generic structure.** There is a rich structure on the natural numbers. -/
theorem exists_rich : ∃ S : Str ℕ, Rich S := by
  classical
  -- a sequence of approximations that meets all cofinal sets
  let ι := ℕ ⊕ (Σ n, Str (Fin n) × Set (Fin n) × (Fin n → ℕ)) × ℕ
  let _ : Encodable ι := Encodable.ofCountable ι
  let 𝒟 : ι → Order.Cofinal State := Sum.elim State.withElement fun r =>
    State.withExtension r.1.2.1 r.1.2.2.1 r.1.2.2.2
  let P : Str ℕ := ⟨fun _ => 0, fun _ _ => False, fun _ _ => False, False.elim, False.elim,
    False.elim, False.elim, fun _ => id⟩
  let σ : ℕ → State := Order.sequenceOfCofinals
    ⟨P, {0}, by rw [coe_singleton]; exact good_singleton rfl⟩ 𝒟
  have hσ : Monotone σ := Order.sequenceOfCofinals.monotone _ _
  have hσ𝒟 : ∀ i, σ (Encodable.encode i + 1) ∈ 𝒟 i := Order.sequenceOfCofinals.encode_mem _ _
  have hV : ∀ F : Finset ℕ, ∀ m, ∃ t, m ≤ t ∧ F ⊆ (σ t).V := by
    intro F m
    have h : ∀ x, ∃ t, x ∈ (σ t).V := fun x => ⟨_, hσ𝒟 (.inl x)⟩
    choose n hn using h
    exact ⟨max m (F.sup n), le_max_left _ _, fun x hx =>
      State.subset_of_le (hσ ((le_sup hx).trans (le_max_right _ _))) (hn x)⟩
  -- the limit
  obtain ⟨S, hS, -⟩ := exists_glue (ι := ℕ) (X := fun _ => ℕ) (Y := ℕ) (fun m => (σ m).S)
    (fun m => ((σ m).V : Set ℕ)) (fun _ => id) (fun _ => Set.injOn_id _)
    (by
      rintro r t y hy _ hy' rfl
      rcases le_total r t with h | h
      exacts [((hσ h).1.lev y hy).symm, (hσ h).1.lev y hy'])
    (by
      rintro r t y hy z hz _ hy' _ hz' rfl rfl
      rcases le_total r t with h | h
      exacts [((hσ h).1.inc y hy z hz).2, ((hσ h).1.inc y hy' z hz').1])
    (by
      rintro r t y hy z hz _ hy' _ hz' rfl rfl
      rcases le_total r t with h | h
      exacts [((hσ h).1.adj y hy z hz).2, ((hσ h).1.adj y hy' z hz').1])
  have hG : ∀ m, S.Good (σ m).V := fun m => ((hS m).good_iff_of_id subset_rfl).2 (σ m).good
  have hs : ∀ m, S.StrongIn Set.univ (σ m).V := fun m => strongIn_univ_of_forall fun F => by
    obtain ⟨t, hmt, ht⟩ := hV F m
    exact ⟨_, coe_subset.2 ht,
      ((hS t).strongIn_iff_of_id subset_rfl (hσ hmt).2.subset).2 (hσ hmt).2⟩
  have hgood : S.Good Set.univ := by
    refine ⟨fun F A _ _ => ?_, fun X hX => ?_, fun X _ => ?_⟩
    · obtain ⟨t, -, ht⟩ := hV (F ∪ A) 0
      exact (hG t).sparse F A (coe_subset.2 (subset_union_left.trans ht))
        (coe_subset.2 (subset_union_right.trans ht))
    · obtain ⟨t, -, ht⟩ := hV X 0
      exact (hG t).low X (hX.mono (coe_subset.2 ht) (Set.subset_univ _))
    · obtain ⟨t, -, ht⟩ := hV X 0
      exact ⟨_, ht, (hs t).closed⟩
  refine ⟨S, hgood, fun n S' hS' A hA g hg hA' => ?_⟩
  obtain ⟨m, -, hm⟩ := hV (A.toFinite.toFinset.image g) 0
  -- the request is considered at a late stage
  obtain ⟨k, hk⟩ : ∃ k, m ≤ Encodable.encode (.inr (⟨n, S', A, g⟩, k) : ι) := by
    have hinj : Function.Injective fun k => Encodable.encode (.inr (⟨n, S', A, g⟩, k) : ι) :=
      fun k k' h => by simpa using h
    exact (hinj.nat_tendsto_atTop.eventually_ge_atTop m).exists
  set t := Encodable.encode (.inr (⟨n, S', A, g⟩, k) : ι) + 1 with ht
  have hmt : g '' A ⊆ (σ t).V := by
    rintro _ ⟨x, hx, rfl⟩
    exact State.subset_of_le (hσ (by omega : m ≤ t))
      (hm (mem_image_of_mem g (A.toFinite.mem_toFinset.2 hx)))
  have hinv : IsoOn S (σ t).S id (σ t).V := by
    simpa using (hS t).of_comp (k := id) (IsoOn.refl _ _)
  have key : σ t ∈ 𝒟 (.inr (⟨n, S', A, g⟩, k)) := hσ𝒟 _
  obtain ⟨h, h₁, h₂, h₃⟩ := key hS' hA (hinv.comp hg fun x hx => hmt ⟨x, hx, rfl⟩)
    (((hS t).strongIn_iff_of_id subset_rfl hmt).1 (hA'.mono (hs t).closed hmt))
  exact ⟨h, (hS t).comp h₁ fun x _ => h₃.subset ⟨x, rfl⟩, h₂,
    (hs t).trans (((hS t).strongIn_iff_of_id subset_rfl h₃.subset).2 h₃)⟩

/-- The extension property for finite subsets of a structure on an arbitrary type. -/
theorem Rich.extend' {S : Str ℕ} (hS : Rich S) {Ω : Type*} {S' : Str Ω} {U : Finset Ω} {A : Set Ω}
    (hU : S'.Good (U : Set Ω)) (hA : S'.StrongIn (U : Set Ω) A) {g : Ω → ℕ} (hg : IsoOn S' S g A)
    (hA' : S.StrongIn Set.univ (g '' A)) :
    ∃ h : Ω → ℕ, IsoOn S' S h U ∧ (∀ x ∈ A, h x = g x) ∧ S.StrongIn Set.univ (h '' U) := by
  classical
  -- an enumeration of `U`
  set e : Fin #U → Ω := fun i => U.equivFin.symm i with he
  have hinj : Function.Injective e := Subtype.val_injective.comp U.equivFin.symm.injective
  have hrange : ∀ x ∈ U, ∃ i, e i = x := fun x hx => ⟨U.equivFin ⟨x, hx⟩, by simp [he]⟩
  have hUe : e '' Set.univ = U := by
    ext x
    simp only [Set.image_univ, Set.mem_range, mem_coe]
    exact ⟨by rintro ⟨i, rfl⟩; exact (U.equivFin.symm i).2, hrange x⟩
  have hiso : IsoOn (S'.comap e) S' e Set.univ := isoOn_comap hinj.injOn
  have hAe : e '' (e ⁻¹' A) = A := Set.image_preimage_eq_of_subset fun x hx =>
    hrange x (hA.subset hx)
  obtain ⟨h, h₁, h₂, h₃⟩ := hS.extend #U (S'.comap e)
    ((hiso.good_image subset_rfl).1 (hUe.symm ▸ hU)) (e ⁻¹' A)
    ((hiso.strongIn_image subset_rfl (Set.subset_univ _)).1 (by rwa [hAe, hUe])) (g ∘ e)
    (hg.comp (hiso.mono (Set.subset_univ _)) fun i hi => hi)
    (by rwa [Set.image_comp, hAe])
  -- the map on `U`
  set h' : Ω → ℕ := fun x => if hx : x ∈ U then h (U.equivFin ⟨x, hx⟩) else 0 with hh'
  have hh : h' ∘ e = h := by
    funext i
    simp [hh', he]
  refine ⟨h', ?_, fun x hx => ?_, ?_⟩
  · rw [← hUe]
    exact hiso.of_comp (hh ▸ h₁)
  · obtain ⟨i, rfl⟩ := hrange x (hA.subset hx)
    exact (congrFun hh i).trans (h₂ i hx)
  · rwa [← hUe, ← Set.image_comp, hh, Set.image_univ]

end P0111
