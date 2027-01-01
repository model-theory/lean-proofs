module

public import Formalized.P0095.Sorts.Defs
public import Formalized.P0095.Sorts.Quotient

/-!
# P0095: the definitions for a sort, and the calculus of definable maps

Let `X` be an imaginary sort of the structure `M` (`P0095.ImaginarySort`).
`Formalized.P0095.Sorts.Defs` says directly, in terms of tuples of elements of `M`, which subsets of
`X` and which families of subsets of `X` are definable. The proofs use the calculus of
`Formalized.Common.DefinableMap` instead. For this calculus we have to say which maps `p` from the
tuples of elements of `M` to `X` are definable: it must be a definable condition on two tuples `v`
and `t` that `t` represents the element `p v` (`P0095.ImaginarySort.definableSpace`). This file
shows that the two approaches agree.

* `P0095.ImaginarySort.isDefinableQuotient`: the sort `X` is a definable quotient in the sense of
  `Formalized.P0095.Sorts.Quotient`, and so the results of that file hold for `X`.
* `P0095.ImaginarySort.definable₁_iff`, `P0095.ImaginarySort.definable_iff`,
  `P0095.ImaginarySort.isUniformlyDefinable_iff`, `P0095.ImaginarySort.hasCofinalFamily_iff`,
  `P0095.ImaginarySort.definesNat_iff` and `P0095.ImaginarySort.DefinesRing.definesRingOver`: the
  definitions agree with those of the calculus.
* `P0095.ImaginarySort.ofInjective`: a set with an injective map onto a definable subset of `M` is a
  sort whose elements are represented by tuples of length one. Its definable sets and its uniformly
  definable families are those of `M` (`P0095.ImaginarySort.definable₁_ofInjective_iff`,
  `P0095.ImaginarySort.definable_ofInjective_iff`,
  `P0095.ImaginarySort.isUniformlyDefinable_ofInjective_iff`).
* `P0095.IsDefinableRing.sort`: in particular, a definable ring is a sort with definable operations
  (`P0095.IsDefinableRing.definesRing`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v w w'

namespace P0095

namespace ImaginarySort

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {X : Type w'}
  (s : ImaginarySort L M X)

/-! ### The calculus of definable maps for an imaginary sort -/

/-- The sort `X` as a set for the calculus of definable maps: a map `p` from tuples of elements of
`M` to `X` is definable if it is a definable condition on the tuples `v` and `t` that `t` represents
the element `p v`. -/
@[instance_reducible]
def definableSpace : DefinableSpace L M X where
  IsPlot {ι} _ p := L.DefinableMap M fun v : (ι → M) × (Fin s.dim → M) =>
    v.2 ∈ s.domain ∧ p v.1 = s.proj v.2
  isPlot_comp {ι κ _ _ p g} hp hg := by
    have hg' : L.DefinableMap M g := fun κ' _ h hh i => (hg i).comp hh
    exact hp.comp (g := fun v : (κ → M) × (Fin s.dim → M) => (g v.1, v.2)) (by fun_prop)

/-- It is a definable condition on a tuple that it represents an element of the sort. -/
theorem definableMap_domain : L.DefinableMap M fun t => t ∈ s.domain :=
  definableMap_iff_definable.2 s.definable_domain

/-- It is a definable condition on two tuples that they represent the same element of the sort. -/
theorem definableMap_eq : L.DefinableMap M fun t : (Fin s.dim → M) × (Fin s.dim → M) =>
    t.1 ∈ s.domain ∧ t.2 ∈ s.domain ∧ s.proj t.1 = s.proj t.2 := by
  have h := (definableMap_iff_definable.2 s.definable_eq).comp
    (g := fun (t : (Fin s.dim → M) × (Fin s.dim → M)) (p : Fin 2 × Fin s.dim) =>
      (![t.1, t.2] : Fin 2 → Fin s.dim → M) p.1 p.2) (.pi fun p => by
        rcases p with ⟨a, i⟩
        fin_cases a
        · exact (DefinableMap.apply i).comp .fst
        · exact (DefinableMap.apply i).comp .snd)
  simpa [Fin.forall_fin_two, and_assoc] using h

/-- The relation between an element and the tuples that represent it is definable. -/
theorem definableMap_rep :
    letI := s.definableSpace
    L.DefinableMap M fun p : X × (Fin s.dim → M) => p.2 ∈ s.domain ∧ p.1 = s.proj p.2 := by
  let _ := s.definableSpace
  intro ι _ p hp
  exact (hp.1 : L.DefinableMap M _) ι (fun v => (v, (p v).2)) ⟨fun _ => DefinableFun.proj L, hp.2⟩

/-- The map `proj` agrees on the set of the representing tuples with a definable map `π` that is
defined for all tuples. The tuples that do not represent anything are mapped to a fixed element. -/
theorem exists_definableMap_eqOn [Nonempty X] :
    letI := s.definableSpace
    ∃ π : (Fin s.dim → M) → X, L.DefinableMap M π ∧ EqOn π s.proj s.domain ∧
      L.DefinableMap M fun p : X × (Fin s.dim → M) => p.1 = π p.2 := by
  classical
  let _ := s.definableSpace
  obtain ⟨t₀, ht₀, -⟩ := s.exists_rep (Classical.arbitrary X)
  have hdom := s.definableMap_domain
  let π (t : Fin s.dim → M) : X := if t ∈ s.domain then s.proj t else s.proj t₀
  have key (x : X) (t : Fin s.dim → M) : x = π t ↔ (t ∈ s.domain ∧ x = s.proj t) ∨
      (t ∉ s.domain ∧ t₀ ∈ s.domain ∧ x = s.proj t₀) := by
    by_cases ht : t ∈ s.domain <;> simp [π, ht, ht₀]
  have hπ : L.DefinableMap M fun p : X × (Fin s.dim → M) => p.1 = π p.2 := by
    simp only [key]
    exact s.definableMap_rep.or (hdom.comp .snd |>.not.and
      (s.definableMap_rep.comp (g := fun p : X × (Fin s.dim → M) => (p.1, t₀)) (by fun_prop)))
  refine ⟨π, fun ι _ p hp => ?_, fun t ht => ite_eq_left ht, hπ⟩
  have hp' : L.DefinableMap M p := fun κ _ g hg i => (hp i).comp hg
  have h (v : (ι → M) × (Fin s.dim → M)) : (v.2 ∈ s.domain ∧ π (p v.1) = s.proj v.2) ↔
      (p v.1 ∈ s.domain ∧ v.2 ∈ s.domain ∧ s.proj (p v.1) = s.proj v.2) ∨
        (p v.1 ∉ s.domain ∧ t₀ ∈ s.domain ∧ v.2 ∈ s.domain ∧ s.proj t₀ = s.proj v.2) := by
    by_cases ht : p v.1 ∈ s.domain <;> simp [π, ht, ht₀]
  change L.DefinableMap M fun v : (ι → M) × (Fin s.dim → M) =>
    v.2 ∈ s.domain ∧ π (p v.1) = s.proj v.2
  simp only [h]
  exact (s.definableMap_eq.comp (g := fun v : (ι → M) × (Fin s.dim → M) => (p v.1, v.2))
    (by fun_prop)).or ((hdom.comp (hp'.comp .fst)).not.and
      (s.definableMap_eq.comp (g := fun v : (ι → M) × (Fin s.dim → M) => (t₀, v.2)) (by fun_prop)))

/-- An imaginary sort is a definable quotient in the sense of the calculus. -/
theorem isDefinableQuotient [Nonempty X] :
    letI := s.definableSpace
    IsDefinableQuotient L M X := by
  let _ := s.definableSpace
  obtain ⟨π, hπ, hπ', h⟩ := s.exists_definableMap_eqOn
  refine ⟨⟨s.dim, π, fun x => ?_, hπ, fun {ι _} p => ⟨fun hp => ?_, fun hp => ?_⟩⟩⟩
  · obtain ⟨t, ht, rfl⟩ := s.exists_rep x
    exact ⟨t, hπ' ht⟩
  · have hp' : L.DefinableMap M p := fun κ _ g hg => DefinableSpace.isPlot_comp hp hg
    exact h.comp (g := fun v : (ι → M) × (Fin s.dim → M) => (p v.1, v.2)) (by fun_prop)
  · have key (v : (ι → M) × (Fin s.dim → M)) : (v.2 ∈ s.domain ∧ p v.1 = s.proj v.2) ↔
        v.2 ∈ s.domain ∧ p v.1 = π v.2 := and_congr_right fun hv => by rw [hπ' hv]
    change L.DefinableMap M fun v : (ι → M) × (Fin s.dim → M) => v.2 ∈ s.domain ∧ p v.1 = s.proj v.2
    simp only [key]
    exact (s.definableMap_domain.comp .snd).and hp

/-! ### Comparison of the definitions -/

/-- A set of tuples of elements of a sort is definable if and only if it is definable in the sense
of the calculus. -/
theorem definable_iff [Nonempty X] {α : Type} [Finite α] {S : Set (α → X)} :
    letI := s.definableSpace
    s.Definable S ↔ L.IsDefinableSet M S := by
  let _ := s.definableSpace
  constructor
  · intro h
    obtain ⟨T, hT, key⟩ : ∃ T, (univ : Set M).Definable L T ∧ ∀ x : α → X, x ∈ S ↔
        ∃ t : α × Fin s.dim → M, (∀ a, (fun i => t (a, i)) ∈ s.domain ∧
          x a = s.proj fun i => t (a, i)) ∧ t ∈ T := by
      refine ⟨_, h, fun x => ⟨fun hx => ?_, ?_⟩⟩
      · choose t ht ht' using fun a => s.exists_rep (x a)
        refine ⟨fun p => t p.1 p.2, fun a => ⟨ht a, (ht' a).symm⟩, ht, ?_⟩
        exact (funext ht' : (fun a => s.proj (t a)) = x) ▸ hx
      · rintro ⟨t, ht, -, h⟩
        exact (funext fun a => (ht a).2 : x = _) ▸ h
    change L.DefinableMap M fun x => x ∈ S
    simp only [key]
    refine .exists_tuple (.and (.forall_finite fun a => ?_) ?_)
    · exact s.definableMap_rep.comp (g := fun p : (α → X) × (α × Fin s.dim → M) =>
        (p.1 a, fun i => p.2 (a, i))) (by fun_prop)
    · exact (definableMap_iff_definable.2 hT).comp .snd
  · intro h
    obtain ⟨π, hπ, hπ', -⟩ := s.exists_definableMap_eqOn
    refine definableMap_iff_definable.1 ?_
    have key (v : α × Fin s.dim → M) : ((∀ a, (fun i => v (a, i)) ∈ s.domain) ∧
        (fun a => s.proj fun i => v (a, i)) ∈ S) ↔ (∀ a, (fun i => v (a, i)) ∈ s.domain) ∧
          (fun a => π fun i => v (a, i)) ∈ S :=
      and_congr_right fun hv => by rw [funext fun a => (hπ' (hv a)).symm]
    simp only [key]
    exact (DefinableMap.forall_finite fun a => s.definableMap_domain.comp
      (g := fun v : α × Fin s.dim → M => fun i => v (a, i)) (by fun_prop)).and
        (h.comp (g := fun (v : α × Fin s.dim → M) a => π fun i => v (a, i)) (by fun_prop))

/-- A subset of a sort is definable if and only if it is definable in the sense of the calculus. -/
theorem definable₁_iff [Nonempty X] {S : Set X} :
    letI := s.definableSpace
    s.Definable₁ S ↔ L.IsDefinableSet M S := by
  let _ := s.definableSpace
  constructor
  · intro h
    obtain ⟨T, hT, key⟩ : ∃ T, (univ : Set M).Definable L T ∧ ∀ x : X, x ∈ S ↔
        ∃ t : Fin s.dim → M, (t ∈ s.domain ∧ x = s.proj t) ∧ t ∈ T := by
      refine ⟨_, h, fun x => ⟨fun hx => ?_, ?_⟩⟩
      · obtain ⟨t, ht, rfl⟩ := s.exists_rep x
        exact ⟨t, ⟨ht, rfl⟩, ht, hx⟩
      · rintro ⟨t, ⟨-, rfl⟩, -, h⟩
        exact h
    change L.DefinableMap M fun x => x ∈ S
    simp only [key]
    exact .exists_tuple (s.definableMap_rep.and ((definableMap_iff_definable.2 hT).comp .snd))
  · intro h
    obtain ⟨π, hπ, hπ', -⟩ := s.exists_definableMap_eqOn
    refine definableMap_iff_definable.1 ?_
    have key (t : Fin s.dim → M) : t ∈ s.reps S ↔ t ∈ s.domain ∧ π t ∈ S :=
      and_congr_right fun ht => by rw [hπ' ht]
    change L.DefinableMap M fun t => t ∈ s.reps S
    simp only [key]
    exact s.definableMap_domain.and (h.comp hπ)

/-- A family of subsets of a sort is uniformly definable if and only if it is given by a definable
map from tuples of elements of `M` to subsets of the sort. -/
theorem isUniformlyDefinable_iff [Nonempty X] {𝓕 : Set (Set X)} :
    letI := s.definableSpace
    s.IsUniformlyDefinable 𝓕 ↔ IsUniformlyDefinableOver L M 𝓕 := by
  let _ := s.definableSpace
  constructor
  · rintro ⟨n, Y, Φ, hY, hΦ, h𝓕⟩
    have hΦ' : L.DefinableMap M fun p : (Fin s.dim → M) × (Fin n → M) => Sum.elim p.1 p.2 ∈ Φ :=
      (definableMap_iff_definable.2 hΦ).comp (g := fun p : (Fin s.dim → M) × (Fin n → M) =>
        Sum.elim p.1 p.2) (.pi (Sum.rec (fun i => (DefinableMap.apply i).comp .fst)
          fun i => (DefinableMap.apply i).comp .snd))
    -- The condition on `c` says that the set of all `t` with `(t, c) ∈ Φ` is the set of all
    -- representatives of the elements of some set.
    refine ⟨n, fun c => c ∈ Y ∧ (∀ t, Sum.elim t c ∈ Φ → t ∈ s.domain) ∧
      ∀ t t', (t ∈ s.domain ∧ t' ∈ s.domain ∧ s.proj t = s.proj t') →
        Sum.elim t c ∈ Φ → Sum.elim t' c ∈ Φ,
      fun c => {x | ∃ t, (t ∈ s.domain ∧ x = s.proj t) ∧ Sum.elim t c ∈ Φ}, ?_, ?_, fun S => ?_⟩
    · refine (definableMap_iff_definable.2 hY).and (.and (.forall_tuple (.imp ?_ ?_))
        (.forall_tuple (.forall_tuple (.imp ?_ (.imp ?_ ?_)))))
      · exact hΦ'.comp (g := fun p : (Fin n → M) × (Fin s.dim → M) => (p.2, p.1)) (by fun_prop)
      · exact s.definableMap_domain.comp .snd
      · exact s.definableMap_eq.comp (g := fun p : ((Fin n → M) × (Fin s.dim → M)) ×
          (Fin s.dim → M) => (p.1.2, p.2)) (by fun_prop)
      · exact hΦ'.comp (g := fun p : ((Fin n → M) × (Fin s.dim → M)) × (Fin s.dim → M) =>
          (p.1.2, p.1.1)) (by fun_prop)
      · exact hΦ'.comp (g := fun p : ((Fin n → M) × (Fin s.dim → M)) × (Fin s.dim → M) =>
          (p.2, p.1.1)) (by fun_prop)
    · refine .ofPred (.exists_tuple (.and ?_ ?_))
      · exact s.definableMap_rep.comp (g := fun p : ((Fin n → M) × X) × (Fin s.dim → M) =>
          (p.1.2, p.2)) (by fun_prop)
      · exact hΦ'.comp (g := fun p : ((Fin n → M) × X) × (Fin s.dim → M) => (p.2, p.1.1))
          (by fun_prop)
    · rw [h𝓕]
      constructor
      · rintro ⟨c, hc, h⟩
        have h (t : Fin s.dim → M) : t ∈ s.reps S ↔ Sum.elim t c ∈ Φ := Set.ext_iff.1 h t
        refine ⟨c, ⟨hc, fun t ht => ((h t).2 ht).1, fun t t' ⟨_, ht', htt'⟩ ht => ?_⟩, ?_⟩
        · exact (h t').1 ⟨ht', htt' ▸ ((h t).2 ht).2⟩
        · ext x
          constructor
          · intro hx
            obtain ⟨t, ht, rfl⟩ := s.exists_rep x
            exact ⟨t, ⟨ht, rfl⟩, (h t).1 ⟨ht, hx⟩⟩
          · rintro ⟨t, ⟨-, rfl⟩, ht⟩
            exact ((h t).2 ht).2
      · rintro ⟨c, ⟨hc, h₁, h₂⟩, rfl⟩
        refine ⟨c, hc, ?_⟩
        ext t
        constructor
        · rintro ⟨ht, t', ⟨ht', htt'⟩, h⟩
          exact h₂ t' t ⟨ht', ht, htt'.symm⟩ h
        · exact fun ht => ⟨h₁ t ht, t, ⟨h₁ t ht, rfl⟩, ht⟩
  · rintro ⟨n, Y, Φ, hY, hΦ, h𝓕⟩
    obtain ⟨π, hπ, hπ', -⟩ := s.exists_definableMap_eqOn
    refine ⟨n, {c | Y c}, {v | v ∘ Sum.inl ∈ s.domain ∧ π (v ∘ Sum.inl) ∈ Φ (v ∘ Sum.inr)},
      definableMap_iff_definable.1 hY, definableMap_iff_definable.1 (.and ?_ (.mem ?_ ?_)),
      fun S => ?_⟩
    · exact s.definableMap_domain.comp (.pi fun i => .apply (Sum.inl i))
    · exact hΦ.comp (.pi fun i => .apply (Sum.inr i))
    · exact hπ.comp (.pi fun i => .apply (Sum.inl i))
    · rw [h𝓕]
      refine exists_congr fun c => and_congr_right fun _ => ?_
      have key : {t | Sum.elim t c ∈ {v : Fin s.dim ⊕ Fin n → M | v ∘ Sum.inl ∈ s.domain ∧
          π (v ∘ Sum.inl) ∈ Φ (v ∘ Sum.inr)}} = s.reps (Φ c) := by
        ext t
        exact and_congr_right fun ht => by rw [Sum.elim_comp_inl] at ht; simp [hπ' ht]
      rw [key, s.reps_injective.eq_iff]

/-! ### Rings that are sorts -/

section Ring

variable {s}

omit s in
/-- If the operations of a ring that is a sort are definable, then they are definable in the sense
of the calculus. -/
theorem DefinesRing.definesRingOver {K : Type w'} [Nonempty K] [Add K] [Mul K]
    {s : ImaginarySort L M K} (hs : s.DefinesRing) :
    letI := s.definableSpace
    DefinesRingOver L M K := by
  let _ := s.definableSpace
  have := s.isDefinableQuotient
  exact ⟨(s.definable_iff.1 hs.definable_add).comp (g := fun p : K × K × K =>
    ![p.1, p.2.1, p.2.2]) (by fun_prop), (s.definable_iff.1 hs.definable_mul).comp
      (g := fun p : K × K × K => ![p.1, p.2.1, p.2.2]) (by fun_prop)⟩

/-- The two definitions of cofinal families of finite subsets of a sort agree. -/
theorem hasCofinalFamily_iff [Nonempty X] :
    letI := s.definableSpace
    s.HasCofinalFamily ↔ HasCofinalFamilyOver L M X := by
  simp only [HasCofinalFamily, HasCofinalFamilyOver, s.isUniformlyDefinable_iff]

/-- The two definitions of definable copies of `(ℕ, +, ·)` in a sort agree. -/
theorem definesNat_iff [Nonempty X] :
    letI := s.definableSpace
    s.DefinesNat ↔ DefinesNatOver L M X := by
  simp only [DefinesNat, DefinesNatOver, s.definable_iff, s.definable₁_iff]

end Ring

/-! ### Definable subsets as imaginary sorts -/

section OfInjective

variable [Nonempty X] {e : X → M} (he : Function.Injective e)
  (hr : (univ : Set M).Definable₁ L (range e))

/-- A set `X` with an injective map `e` onto a definable subset of `M` is a sort. An element `x` is
represented by the tuple of length one with the entry `e x`. -/
@[simps dim domain proj]
noncomputable def ofInjective : ImaginarySort L M X where
  dim := 1
  domain := {t | t 0 ∈ range e}
  proj t := Function.invFun e (t 0)
  surjOn x _ := ⟨fun _ => e x, ⟨x, rfl⟩, Function.leftInverse_invFun he x⟩
  definable_domain := hr
  definable_eq := by
    have hr' : L.DefinableMap M fun x => x ∈ range e := definableMap_iff_definable₁.2 hr
    have key (v : Fin 2 × Fin 1 → M) : ((∀ a, v (a, 0) ∈ range e) ∧
        Function.invFun e (v (0, 0)) = Function.invFun e (v (1, 0))) ↔
          (∀ a, v (a, 0) ∈ range e) ∧ v (0, 0) = v (1, 0) := by
      refine and_congr_right fun h => ⟨fun h' => ?_, fun h' => h' ▸ rfl⟩
      rw [← Function.invFun_eq (h 0), h', Function.invFun_eq (h 1)]
    refine definableMap_iff_definable.1 ?_
    change L.DefinableMap M fun v : Fin 2 × Fin 1 → M => (∀ a, v (a, 0) ∈ range e) ∧
      Function.invFun e (v (0, 0)) = Function.invFun e (v (1, 0))
    simp only [key]
    exact (DefinableMap.forall_finite fun a => hr'.comp (.apply (a, 0))).and (by fun_prop)

/-- The tuples that represent elements of `S` are the tuples of length one whose entry lies in the
image of `S`. -/
theorem mem_reps_ofInjective_iff {S : Set X} {t : Fin 1 → M} :
    t ∈ (ofInjective he hr).reps S ↔ t 0 ∈ e '' S := by
  constructor
  · rintro ⟨⟨x, hx⟩, h⟩
    refine ⟨x, ?_, hx⟩
    rwa [ofInjective_proj, ← hx, Function.leftInverse_invFun he x] at h
  · rintro ⟨x, hx, hxt⟩
    refine ⟨⟨x, hxt⟩, ?_⟩
    rwa [ofInjective_proj, ← hxt, Function.leftInverse_invFun he x]

/-- The representatives of the elements of `S` are the tuples of length one with entry in `T` if and
only if `T` is the image of `S`. -/
theorem reps_ofInjective_eq_iff {S : Set X} {T : Set M} :
    (ofInjective he hr).reps S = {t : Fin 1 → M | t 0 ∈ T} ↔ e '' S = T := by
  rw [show (ofInjective he hr).reps S = {t : Fin 1 → M | t 0 ∈ e '' S} from
    Set.ext fun _ => mem_reps_ofInjective_iff he hr]
  exact ⟨fun h => Set.ext fun y => Set.ext_iff.1 h fun _ => y, fun h => h ▸ rfl⟩

/-- A subset of the sort is definable if and only if its image is a definable subset of `M`. -/
theorem definable₁_ofInjective_iff {S : Set X} :
    (ofInjective he hr).Definable₁ S ↔ (univ : Set M).Definable₁ L (e '' S) :=
  iff_of_eq (congrArg ((univ : Set M).Definable L)
    (Set.ext fun _ => mem_reps_ofInjective_iff he hr))

/-- A set of tuples of elements of the sort is definable if and only if the set of the images of
these tuples is definable in `M`. -/
theorem definable_ofInjective_iff {α : Type} [Finite α] {S : Set (α → X)} :
    (ofInjective he hr).Definable S ↔
      (univ : Set M).Definable L {v : α → M | ∃ x ∈ S, v = fun a => e (x a)} := by
  have key (v : α → M) : ((∀ a, v a ∈ range e) ∧ (fun a => Function.invFun e (v a)) ∈ S) ↔
      ∃ x ∈ S, v = fun a => e (x a) := by
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨_, h', funext fun a => (Function.invFun_eq (h a)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨fun a => ⟨x a, rfl⟩, ?_⟩
      simpa only [Function.leftInverse_invFun he _] using hx
  simp only [← key]
  exact ⟨fun h => h.preimage_comp (Prod.fst : α × Fin 1 → α),
    fun h => h.preimage_comp fun a : α => (a, (0 : Fin 1))⟩

/-- A family of subsets of the sort is uniformly definable if and only if the images of these sets
form a uniformly definable family of subsets of `M`. -/
theorem isUniformlyDefinable_ofInjective_iff {𝓕 : Set (Set X)} :
    (ofInjective he hr).IsUniformlyDefinable 𝓕 ↔
      P0095.IsUniformlyDefinable L (image e '' 𝓕) := by
  have hr' : L.DefinableMap M fun x => x ∈ range e := definableMap_iff_definable₁.2 hr
  constructor
  · rintro ⟨n, Y, Φ, hY, hΦ, h𝓕⟩
    -- The condition on `c` says that `Φ` defines a subset of the image of `e`.
    have hΦ' : L.DefinableMap M fun p : (Fin n → M) × M =>
        Sum.elim (fun _ : Fin 1 => p.2) p.1 ∈ Φ :=
      (definableMap_iff_definable.2 hΦ).comp (g := fun p : (Fin n → M) × M =>
        Sum.elim (fun _ : Fin 1 => p.2) p.1) (.pi (Sum.rec (fun _ => .snd)
          fun i => (DefinableMap.apply i).comp .fst))
    convert isUniformlyDefinable_of_definableMap (L := L)
      (Y := fun c : Fin n → M => c ∈ Y ∧ ∀ y, Sum.elim (fun _ : Fin 1 => y) c ∈ Φ → y ∈ range e)
      (Φ := fun c => {y | Sum.elim (fun _ : Fin 1 => y) c ∈ Φ})
      ((definableMap_iff_definable.2 hY).and (.forall_elem (hΦ'.imp (hr'.comp .snd))))
      (.ofPred hΦ') using 1
    ext T
    simp only [mem_image, h𝓕, Set.mem_ofPred_eq]
    have key (S : Set X) (c : Fin n → M) :
        (ofInjective he hr).reps S = {t : Fin 1 → M | Sum.elim t c ∈ Φ} ↔
          e '' S = {y | Sum.elim (fun _ : Fin 1 => y) c ∈ Φ} := by
      rw [← reps_ofInjective_eq_iff he hr]
      refine iff_of_eq (congrArg _ (Set.ext fun t => iff_of_eq (congrArg (Sum.elim · c ∈ Φ) ?_)))
      exact funext fun i => congrArg t (Subsingleton.elim i 0)
    constructor
    · rintro ⟨S, ⟨c, hc, h⟩, rfl⟩
      have h := (key S c).1 h
      exact ⟨c, ⟨hc, fun y hy => image_subset_range e S (h ▸ hy)⟩, h⟩
    · rintro ⟨c, ⟨hc, hy⟩, rfl⟩
      have h : e '' (e ⁻¹' {y | Sum.elim (fun _ : Fin 1 => y) c ∈ Φ}) =
          {y | Sum.elim (fun _ : Fin 1 => y) c ∈ Φ} := image_preimage_eq_of_subset hy
      exact ⟨_, ⟨c, hc, (key _ _).2 h⟩, h⟩
  · intro h
    obtain ⟨n, Y, Φ, hY, hΦ, h𝓕⟩ := h.exists_definableMap
    refine ⟨n, {c | Y c}, {v : Fin 1 ⊕ Fin n → M | v (.inl 0) ∈ Φ fun i => v (.inr i)},
      definableMap_iff_definable.1 hY, definableMap_iff_definable.1 (by fun_prop), fun S => ?_⟩
    rw [← he.image_injective.mem_set_image, h𝓕]
    exact exists_congr fun c => and_congr_right fun _ => (reps_ofInjective_eq_iff he hr).symm

end OfInjective

end ImaginarySort

/-! ### Definable rings as sorts -/

namespace IsDefinableRing

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {K : Type w'}

/-- A definable ring, regarded as a sort whose elements are represented by tuples of length one. -/
noncomputable abbrev sort [Nonempty K] [Add K] [Mul K] {e : K → M} (he : IsDefinableRing L e) :
    ImaginarySort L M K :=
  .ofInjective he.injective he.definable_range

/-- The operations of a definable ring are definable operations on the sort. -/
theorem definesRing [Nonempty K] [Add K] [Mul K] {e : K → M} (he : IsDefinableRing L e) :
    he.sort.DefinesRing := by
  have key (op : K → K → K) : {v : Fin 3 → M | ∃ x ∈ {x : Fin 3 → K | op (x 0) (x 1) = x 2},
      v = fun a => e (x a)} = {v | ∃ a b, v 0 = e a ∧ v 1 = e b ∧ v 2 = e (op a b)} := by
    ext v
    constructor
    · rintro ⟨x, hx : op (x 0) (x 1) = x 2, rfl⟩
      exact ⟨x 0, x 1, rfl, rfl, congrArg e hx.symm⟩
    · rintro ⟨a, b, h₀, h₁, h₂⟩
      refine ⟨![a, b, op a b], rfl, funext fun i => ?_⟩
      fin_cases i
      exacts [h₀, h₁, h₂]
  exact ⟨(ImaginarySort.definable_ofInjective_iff _ _).2 (key (· + ·) ▸ he.definable_add),
    (ImaginarySort.definable_ofInjective_iff _ _).2 (key (· * ·) ▸ he.definable_mul)⟩

/-- A cofinal family of finite subsets of the image gives a cofinal family of finite subsets of the
sort. -/
theorem hasCofinalFamily [Nonempty K] [Add K] [Mul K] {e : K → M} (he : IsDefinableRing L e)
    (h : HasCofinalFamilyOn L (range e)) : he.sort.HasCofinalFamily := by
  obtain ⟨𝓕, h𝓕, hfin, hcof⟩ := h
  refine ⟨{S | e '' S ∈ 𝓕}, (ImaginarySort.isUniformlyDefinable_ofInjective_iff _ _).2 ?_,
    fun S hS => (hfin _ hS).1.of_finite_image he.injective.injOn, fun A hA => ?_⟩
  · convert h𝓕
    ext S
    constructor
    · rintro ⟨S, hS, rfl⟩
      exact hS
    · intro hS
      have h := image_preimage_eq_of_subset (hfin S hS).2
      exact ⟨e ⁻¹' S, (h.symm ▸ hS : e '' (e ⁻¹' S) ∈ 𝓕), h⟩
  · obtain ⟨S, hS, hAS⟩ := hcof (e '' A) (hA.image e) (image_subset_range e A)
    have h := image_preimage_eq_of_subset (hfin S hS).2
    exact ⟨e ⁻¹' S, (h.symm ▸ hS : e '' (e ⁻¹' S) ∈ 𝓕), image_subset_iff.1 hAS⟩

/-- If the family of all finite subsets of the sort is uniformly definable, then so is the family of
all finite subsets of its image in `M`. -/
theorem isUniformlyDefinable_finite_subset_range [Nonempty K] [Add K] [Mul K] {e : K → M}
    (he : IsDefinableRing L e) (h : he.sort.IsUniformlyDefinable {S : Set K | S.Finite}) :
    IsUniformlyDefinable L {S : Set M | S.Finite ∧ S ⊆ range e} := by
  convert (ImaginarySort.isUniformlyDefinable_ofInjective_iff _ _).1 h using 1
  ext S
  constructor
  · rintro ⟨hS, hSe⟩
    exact ⟨e ⁻¹' S, hS.preimage he.injective.injOn, image_preimage_eq_of_subset hSe⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨hS.image e, image_subset_range e S⟩

end IsDefinableRing

end P0095
