module

public import Formalized.P0128.BaudischConstants
public import Mathlib.ModelTheory.Fraisse

/-!
# P0128: Baudisch's groups are Fraïssé limits

In `Formalized.P0128.Baudisch` the group `D(n)` of A. Baudisch is defined in the words of group
theory (`P0128.IsBaudischGroup`). This file compares this definition with the definition of a
Fraïssé limit in Mathlib (`FirstOrder.Language.IsFraisseLimit`). The language is the language of
groups with `n` constant symbols, as in the paper of Baudisch.

* `P0128.isFraisseLimit_iff`: **a countable group with `n` constants has the property
  `P0128.IsBaudischGroup p` if and only if it is the Fraïssé limit of the finite groups in
  Baudisch's class** (`P0128.finiteBaudischClass`), for every odd prime `p`.
* `P0128.isFraisse_finiteBaudischClass`: so this class is a Fraïssé class. This is due to Baudisch.
* `P0128.IsBaudischGroup.exists_mulEquiv`: the group `D(n)` with its constants is unique up to
  isomorphism.

For the proof one translates between structures and groups. A structure that can be embedded into a
group with constants is a group with constants (`P0128.exists_group_constants_of_embedding`), and an
embedding of such structures is an injective homomorphism that preserves the constants
(`P0128.exists_monoidHom_of_embedding`). Finally, a finitely generated subgroup of a group in the
class is finite (`P0128.InBaudischClass.finite_closure`).
-/

@[expose] public section

namespace P0128

open Subgroup FirstOrder CategoryTheory
open scoped commutatorElement

attribute [local instance] TauCeti.Group.structureOfGroup

/-! ### Embeddings of groups with constants -/

section Embeddings

variable {n : ℕ} {G H : Type*} [Group G] [Group H] {a : Fin n → G} {c : Fin n → H}

/-- An embedding of groups with constants, as structures for the language of groups with constants,
is an injective homomorphism that preserves the constants. -/
theorem exists_monoidHom_of_embedding [σ : (Language.group[[Fin n]]).Structure G]
    (hσ : constantsStructure a = σ)
    (e : @Language.Embedding (Language.group[[Fin n]]) G H σ (constantsStructure c)) :
    ∃ f : G →* H, Function.Injective f ∧ (∀ i, f (a i) = c i) ∧ ∀ x, f x = e x := by
  subst hσ
  let _ := constantsStructure a
  let _ := constantsStructure c
  refine ⟨MonoidHom.mk' e fun x y => ?_, e.injective, fun i => ?_, fun x => rfl⟩
  · exact (congrArg e (TauCeti.Group.funMap_mul ![x, y]).symm).trans ((e.map_fun
      (Sum.inl TauCeti.Group.mulFunc : (Language.group[[Fin n]]).Functions 2) ![x, y]).trans
        (TauCeti.Group.funMap_mul _))
  · exact (e.map_fun (Sum.inr i : (Language.group[[Fin n]]).Functions 0) ![])

/-- Every structure that can be embedded into a group with constants is a group with constants. -/
theorem exists_group_constants_of_embedding (N : Type*) [σ : (Language.group[[Fin n]]).Structure N]
    (e : @Language.Embedding (Language.group[[Fin n]]) N H σ (constantsStructure c)) :
    ∃ (_ : Group N) (a : Fin n → N), constantsStructure a = σ := by
  let _ := constantsStructure c
  let τ : Language.group.Structure N := (Language.group.lhomWithConstants (Fin n)).reduct N
  have := Language.LHom.isExpansionOn_reduct (Language.group.lhomWithConstants (Fin n)) N
  let _ := TauCeti.Group.oneOfStructure N
  let _ := TauCeti.Group.invOfStructure N
  let _ := TauCeti.Group.mulOfStructure N
  have hτ : TauCeti.Group.structureOfGroup N = τ := TauCeti.Group.structureOfGroup_ofStructure N
  have hmul (x y : N) : e (x * y) = e x * e y :=
    (congrArg e (TauCeti.Group.mulOfStructure_mul N x y)).trans ((e.map_fun
      (Sum.inl TauCeti.Group.mulFunc : (Language.group[[Fin n]]).Functions 2) ![x, y]).trans
        (TauCeti.Group.funMap_mul _))
  have hone : e 1 = 1 := (congrArg e (TauCeti.Group.oneOfStructure_one N)).trans ((e.map_fun
    (Sum.inl TauCeti.Group.oneFunc : (Language.group[[Fin n]]).Functions 0) ![]).trans
      (TauCeti.Group.funMap_one _))
  have hinv (x : N) : e x⁻¹ = (e x)⁻¹ :=
    (congrArg e (TauCeti.Group.invOfStructure_inv N x)).trans ((e.map_fun
      (Sum.inl TauCeti.Group.invFunc : (Language.group[[Fin n]]).Functions 1) ![x]).trans
        (TauCeti.Group.funMap_inv _))
  refine exists_group_constants N ?_
  rw [Language.LHom.realize_onSentence, ← hτ, realize_groupAxiom]
  exact ⟨⟨fun x y z => e.injective (by simp only [hmul, mul_assoc]),
    fun x => e.injective (by rw [hmul, hone, one_mul])⟩,
    fun x => e.injective (by rw [hmul, hinv, hone, inv_mul_cancel])⟩

end Embeddings

/-! ### The class of finite groups -/

/-- The class of all structures for the language of groups with `n` constants that are finite groups
in the class `P0128.InBaudischClass p`. -/
def finiteBaudischClass (p n : ℕ) : Set (Bundled.{0} (Language.group[[Fin n]]).Structure) :=
  {N | Finite N ∧ ∃ (_ : Group N) (a : Fin n → N), constantsStructure a = N.str ∧
    InBaudischClass p a}

/-- If a group with constants can be embedded into a group in the class, then it belongs to the
class. -/
theorem InBaudischClass.of_injective {p n : ℕ} {G H : Type*} [Group G] [Group H] {a : Fin n → G}
    {c : Fin n → H} (h : InBaudischClass p c) (f : G →* H) (hf : Function.Injective f)
    (hc : ∀ i, f (a i) = c i) : InBaudischClass p a := by
  have hP : (closure (Set.range a)).map f = closure (Set.range c) := by
    rw [MonoidHom.map_closure, ← Set.range_comp]
    exact congrArg (fun g => Subgroup.closure (Set.range g)) (funext hc)
  refine ⟨fun x => hf ?_, fun i => mem_center_iff.2 fun g => hf ?_, ?_, fun x y => ?_⟩
  · rw [map_pow, h.pow_eq_one, map_one]
  · rw [map_mul, map_mul, hc]
    exact mem_center_iff.1 (h.mem_center i) _
  · rw [← h.card_closure, ← hP]
    exact Nat.card_congr ((closure (Set.range a)).equivMapOfInjective f hf).toEquiv
  · have h₁ := h.commutator_mem (f x) (f y)
    rw [← map_commutatorElement, ← hP] at h₁
    obtain ⟨z, hz, hz'⟩ := h₁
    exact hf hz' ▸ hz

/-- A finitely generated subgroup of a group in the class is finite. -/
theorem InBaudischClass.finite_closure {p n : ℕ} [Fact p.Prime] (hp : p ≠ 2) {G : Type} [Group G]
    {c : Fin n → G} (h : InBaudischClass p c) {s : Set G} (hs : s.Finite) :
    Finite (closure s) := by
  obtain ⟨ι, hι, hιc, hcomm, -⟩ := h.exists_param
  obtain ⟨V, _, _, _, π, hE⟩ := exists_isExtension_forms hp hι hιc hcomm h.pow_eq_one
  let v (x : G) : V := (π x).toAdd
  let U := Submodule.span (ZMod p) (v '' s)
  have : FiniteDimensional (ZMod p) U := FiniteDimensional.span_of_finite _ (hs.image v)
  have : Finite U := Module.finite_of_finite (ZMod p)
  have hv : ∀ x ∈ closure s, v x ∈ U := fun x hx => by
    refine closure_induction (fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩) ?_ ?_ ?_ hx
    · simp [v]
    · exact fun x y _ _ h₁ h₂ => by simpa [v] using U.add_mem h₁ h₂
    · exact fun x _ h₁ => by simpa [v] using U.neg_mem h₁
  -- the preimage of a finite set is finite
  have h₁ : (v ⁻¹' (U : Set V)).Finite := by
    refine (Set.toFinite (U : Set V)).preimage' fun u _ => ?_
    obtain ⟨x, hx⟩ := hE.surjective (.ofAdd u)
    have : Finite (Multiplicative (Fin n → ZMod p)) := inferInstanceAs (Finite (Fin n → ZMod p))
    refine (Set.finite_range fun z => x * ι z).subset fun y hy => ?_
    have hy' : π y = π x := (congrArg Multiplicative.ofAdd (show v y = u from hy)).trans hx.symm
    obtain ⟨z, hz⟩ := (hE.exact (x⁻¹ * y)).1 (by rw [map_mul, map_inv, hy', inv_mul_cancel])
    exact ⟨z, by simp only [hz, mul_inv_cancel_left]⟩
  exact (h₁.subset hv).to_subtype

section Limit

variable {p n : ℕ} {D : Type} [Group D] {c : Fin n → D}

/-- A finitely generated substructure of a group in the class is finite. -/
private theorem finite_of_fg [Fact p.Prime] (hp : p ≠ 2) (h : InBaudischClass p c)
    (S : @Language.Substructure (Language.group[[Fin n]]) D (constantsStructure c))
    (hS : @Language.Substructure.FG (Language.group[[Fin n]]) D (constantsStructure c) S) :
    (S : Set D).Finite := by
  let _ := constantsStructure c
  obtain ⟨t, ht⟩ := hS
  -- the subgroup that is generated by the finite set `t` and the constants
  let A := Subgroup.closure ((t : Set D) ∪ Set.range c)
  have := h.finite_closure hp (t.finite_toSet.union (Set.finite_range c))
  let c' (i : Fin n) : A := ⟨c i, subset_closure (.inr ⟨i, rfl⟩)⟩
  let _ := constantsStructure c'
  let j : A ↪[Language.group[[Fin n]]] D :=
    A.subtype.coeffGroupLanguageEmbedding A.subtype_injective c' c fun _ => rfl
  have h₁ : S ≤ j.toHom.range := by
    rw [← ht, Language.Substructure.closure_le]
    exact fun x hx => ⟨⟨x, subset_closure (.inl hx)⟩,
      A.subtype.coeffGroupLanguageEmbedding_apply _ _ _ _ _⟩
  exact (Set.finite_range j).subset h₁

/-- Baudisch's group is a Fraïssé limit in the sense of Mathlib. -/
private theorem IsBaudischGroup.isFraisseLimit [Fact p.Prime] [Countable D] (hp : p ≠ 2)
    (h : IsBaudischGroup p c) : letI := constantsStructure c
      Language.IsFraisseLimit (finiteBaudischClass p n) D := by
  let _ := constantsStructure c
  refine ⟨fun S hS f => ?_, Set.ext fun ⟨N, σ⟩ => ⟨?_, ?_⟩⟩
  · -- the finite substructure `S` is a group with constants
    have := (finite_of_fg hp h.mem_class S hS).to_subtype
    obtain ⟨_, a, ha⟩ := exists_group_constants_of_embedding (c := c) S S.subtype
    obtain ⟨i, hi, hia, hi'⟩ := exists_monoidHom_of_embedding ha S.subtype
    obtain ⟨g, hg, hga, hg'⟩ := exists_monoidHom_of_embedding ha f
    let e := MonoidHom.ofInjective hi
    have : Finite i.range := .of_equiv S e.toEquiv
    have hc (k) : c k ∈ i.range := ⟨a k, hia k⟩
    have hc' (k) : (⟨c k, hc k⟩ : i.range) = e (a k) := Subtype.ext (hia k).symm
    obtain ⟨σ, hσ⟩ := h.homogeneous i.range hc (g.comp e.symm.toMonoidHom)
      (hg.comp e.symm.injective) fun k => (congrArg (fun x => g (e.symm x)) (hc' k)).trans
        ((congrArg g (e.symm_apply_apply _)).trans (hga k))
    have hσ' (x : S) : σ (i x) = f x :=
      (hσ (e x)).trans ((congrArg g (e.symm_apply_apply x)).trans (hg' x))
    have hσc (k) : σ (c k) = c k :=
      (congrArg σ (hia k).symm).trans ((hσ' (a k)).trans ((hg' _).symm.trans (hga k)))
    exact ⟨σ.coeffGroupLanguageEquiv c c hσc, Language.Embedding.ext fun x =>
      (hσ' x).symm.trans ((congrArg σ (hi' x)).trans
        (σ.coeffGroupLanguageEquiv_apply c c hσc _).symm)⟩
  · -- a finitely generated structure that can be embedded into `D`
    rintro ⟨hN, ⟨e⟩⟩
    obtain ⟨_, a, ha⟩ := exists_group_constants_of_embedding (c := c) N e
    obtain ⟨f, hf, hfa, -⟩ := exists_monoidHom_of_embedding ha e
    have := (finite_of_fg hp h.mem_class _ (hN.range e.toHom)).to_subtype
    refine ⟨.of_injective (fun x : N => (⟨e x, ⟨x, rfl⟩⟩ : e.toHom.range)) fun x y hxy =>
      e.injective (congrArg Subtype.val hxy), _, a, ha, h.mem_class.of_injective f hf hfa⟩
  · -- a finite group in the class
    intro hN
    obtain ⟨_, _, a, rfl, ha'⟩ : Finite N ∧ ∃ (_ : Group N) (a : Fin n → N),
      constantsStructure a = σ ∧ InBaudischClass p a := hN
    obtain ⟨f, hf, hfa⟩ := h.exists_embedding N a ha'
    let _ := constantsStructure a
    exact ⟨⟨Language.Substructure.fg_def.2 ⟨Set.univ, Set.toFinite _,
      Language.Substructure.closure_univ⟩⟩, ⟨f.coeffGroupLanguageEmbedding hf a c hfa⟩⟩

/-- An isomorphism between groups with constants, as structures, is an isomorphism of the groups
that preserves the constants. -/
private theorem exists_mulEquiv_of_equiv {G H : Type*} [Group G] [Group H] {a : Fin n → G}
    {b : Fin n → H} (e : @Language.Equiv (Language.group[[Fin n]]) G H (constantsStructure a)
      (constantsStructure b)) :
    ∃ σ : G ≃* H, (∀ i, σ (a i) = b i) ∧ ∀ x, σ x = e x := by
  let _ := constantsStructure a
  let _ := constantsStructure b
  obtain ⟨f, hf, hfa, hfe⟩ := exists_monoidHom_of_embedding rfl e.toEmbedding
  exact ⟨MulEquiv.ofBijective f ⟨hf, fun y => (e.surjective y).imp fun x hx => (hfe x).trans hx⟩,
    hfa, hfe⟩

/-- A Fraïssé limit in the sense of Mathlib is Baudisch's group. -/
private theorem isBaudischGroup_of_isFraisseLimit [Countable D] (h : letI := constantsStructure c
      Language.IsFraisseLimit (finiteBaudischClass p n) D) : IsBaudischGroup p c := by
  let _ := constantsStructure c
  -- every finite subset is contained in a finite group in the class
  have key (s : Set D) (hs : s.Finite) : ∃ (N : Type) (_ : Group N) (a : Fin n → N) (f : N →* D),
      InBaudischClass p a ∧ Function.Injective f ∧ (∀ i, f (a i) = c i) ∧ s ⊆ Set.range f := by
    have h₁ := Language.age.fg_substructure
      (Language.Substructure.fg_closure (L := Language.group[[Fin n]]) hs)
    rw [h.age] at h₁
    obtain ⟨-, _, a, ha, hcl⟩ := h₁
    obtain ⟨f, hf, hfc, hfe⟩ := exists_monoidHom_of_embedding ha (Language.Substructure.subtype _)
    exact ⟨_, _, a, f, hcl, hf, hfc, fun x hx =>
      ⟨⟨x, Language.Substructure.subset_closure hx⟩, hfe _⟩⟩
  have hmap {N : Type} [Group N] {a : Fin n → N} {f : N →* D} (hfc : ∀ i, f (a i) = c i) :
      (closure (Set.range a)).map f = closure (Set.range c) := by
    rw [MonoidHom.map_closure, ← Set.range_comp]
    exact congrArg (fun g => Subgroup.closure (Set.range g)) (funext hfc)
  refine ⟨inferInstance, ⟨fun x => ?_, fun i => mem_center_iff.2 fun g => ?_, ?_, fun x y => ?_⟩,
    fun A _ _ a ha => ?_, fun A _ hA f hf hfc => ?_⟩
  · obtain ⟨N, _, a, f, hN, -, -, hs⟩ := key {x} (Set.finite_singleton x)
    obtain ⟨y, rfl⟩ := hs rfl
    rw [← map_pow, hN.pow_eq_one, map_one]
  · obtain ⟨N, _, a, f, hN, -, hfc, hs⟩ := key {g} (Set.finite_singleton g)
    obtain ⟨y, rfl⟩ := hs rfl
    rw [← hfc, ← map_mul, ← map_mul, mem_center_iff.1 (hN.mem_center i)]
  · obtain ⟨N, _, a, f, hN, hf, hfc, -⟩ := key ∅ Set.finite_empty
    rw [← hN.card_closure, ← hmap hfc]
    exact (Nat.card_congr ((closure (Set.range a)).equivMapOfInjective f hf).toEquiv).symm
  · obtain ⟨N, _, a, f, hN, -, hfc, hs⟩ := key {x, y} (Set.toFinite _)
    obtain ⟨x, rfl⟩ := hs (.inl rfl)
    obtain ⟨y, rfl⟩ := hs (.inr rfl)
    rw [← hmap hfc, ← map_commutatorElement]
    exact ⟨_, hN.commutator_mem x y, rfl⟩
  · have h₁ : Bundled.mk A (constantsStructure a) ∈ (Language.group[[Fin n]]).age D :=
      h.age ▸ ⟨‹_›, _, a, rfl, ha⟩
    obtain ⟨f, hf, hfc, -⟩ := exists_monoidHom_of_embedding (σ := constantsStructure a) rfl
      h₁.2.some
    exact ⟨f, hf, hfc⟩
  · -- the finite subgroup `A` as a substructure
    let c' (i : Fin n) : A := ⟨c i, hA i⟩
    let _ := constantsStructure c'
    let j : A ↪[Language.group[[Fin n]]] D :=
      A.subtype.coeffGroupLanguageEmbedding A.subtype_injective c' c fun _ => rfl
    have hj (x : A) : j x = x := A.subtype.coeffGroupLanguageEmbedding_apply _ _ _ _ _
    have hS : j.toHom.range.FG := Language.Substructure.fg_def.2
      ⟨j.toHom.range, Set.finite_range j, Language.Substructure.closure_eq _⟩
    obtain ⟨g, hg⟩ := h.ultrahomogeneous _ hS
      ((f.coeffGroupLanguageEmbedding hf c' c hfc).comp j.equivRange.symm.toEmbedding)
    obtain ⟨σ, -, hσ⟩ := exists_mulEquiv_of_equiv g
    refine ⟨σ, fun x => ?_⟩
    have h₁ : (f.coeffGroupLanguageEmbedding hf c' c hfc) (j.equivRange.symm (j.equivRange x)) =
        g (j.equivRange x) := congrFun (congrArg DFunLike.coe hg) (j.equivRange x)
    rw [Language.Equiv.symm_apply_apply, MonoidHom.coeffGroupLanguageEmbedding_apply] at h₁
    rw [hσ, h₁]
    exact congrArg g (hj x).symm

/-- **`P0128.IsBaudischGroup` says that `D` is a Fraïssé limit.** Let `p` be an odd prime, and let
`D` be a countable group with `n` elements as constants. Then `D` has the property
`P0128.IsBaudischGroup p` if and only if `D`, as a structure for the language of groups with `n`
constants, is the Fraïssé limit of the class of the finite groups in `P0128.InBaudischClass p`, in
the sense of Mathlib: the structure is ultrahomogeneous, and its finitely generated substructures
are, up to isomorphism, the finite groups in the class. -/
theorem isFraisseLimit_iff [Fact p.Prime] [Countable D] (hp : p ≠ 2) :
    (letI := constantsStructure c; Language.IsFraisseLimit (finiteBaudischClass p n) D) ↔
      IsBaudischGroup p c :=
  ⟨isBaudischGroup_of_isFraisseLimit, fun h => h.isFraisseLimit hp⟩

/-- **Baudisch's class is a Fraïssé class**, for every odd prime `p` and every `n`. -/
theorem isFraisse_finiteBaudischClass (p n : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Language.IsFraisse (finiteBaudischClass p n) := by
  obtain ⟨D, _, c, h⟩ := exists_isBaudischGroup p n hp
  have := h.countable
  let _ := constantsStructure c
  exact (h.isFraisseLimit hp).isFraisse

/-- **Baudisch's group is unique.** Any two groups with constants that have the property
`P0128.IsBaudischGroup p` are isomorphic, by an isomorphism that preserves the constants. -/
theorem IsBaudischGroup.exists_mulEquiv [Fact p.Prime] (hp : p ≠ 2) {E : Type} [Group E]
    {d : Fin n → E} (h : IsBaudischGroup p c) (h' : IsBaudischGroup p d) :
    ∃ σ : D ≃* E, ∀ i, σ (c i) = d i := by
  have := h.countable
  have := h'.countable
  let _ := constantsStructure c
  let _ := constantsStructure d
  obtain ⟨g⟩ := (h.isFraisseLimit hp).nonempty_equiv (h'.isFraisseLimit hp)
  exact (exists_mulEquiv_of_equiv g).imp fun _ hσ => hσ.1

end Limit

end P0128
