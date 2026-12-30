module

public import Formalized.Common.Monster
public import Formalized.P0038.Copies
public import Mathlib.ModelTheory.ElementarySubstructures

/-!
# P0038: a quasi-minimal elementary extension

Let `G` be a countable structure with a pregeometry of infinite dimension that is homogeneous
(`P0038.IsHomogeneous`). We construct a chain of length `ω₁` of copies of `G`, each of them a proper
closed subset of all later ones, inside of one structure `C`. The union of the chain is the
extension that we want: a definable set over a member `e(G)` of the chain contains either all or
none of the elements outside of `e(G)`.

* `P0038.exists_elementarySubstructure`: the union of a chain of copies is an elementary
  substructure of `C`.
* `P0038.subset_or_compl_subset_range`: the dichotomy for definable subsets of the union.
* `P0038.exists_extension`: the theorem for structures in an arbitrary language.
-/

@[expose] public section

universe u v w w'

open FirstOrder FirstOrder.Language Set
open scoped Cardinal

namespace P0038

variable {L : Language.{u, v}} {G : Type w} [L.Structure G] {cl : ClosureOperator (Set G)}
  {C : Type w'} [L.Structure C] {W : Type*} [LinearOrder W]

/-- **A long chain of copies** (Lemma 2.3 of the paper). Let `W` be a well-order in which every
element has only countably many predecessors. Under the assumptions of the two steps there is a
chain of copies of `G` in `C`, indexed by `W`, in which every copy is a proper closed subset of all
later ones. -/
theorem exists_chain [Countable G] [WellFoundedLT W] (hW : ∀ a : W, (Iio a).Countable)
    (hcl : cl.IsFinitary) (hcopy : ∃ h : G → G, IsClosedCopy L cl h ∧ range h ≠ univ)
    (hC : ∀ a b : G → C, L.SameType a b → ∃ ρ : C ≃[L] C, ∀ g, ρ (a g) = b g) (j : G ↪ₑ[L] C) :
    ∃ f : W → (G ↪ₑ[L] C), ∀ a b, a < b → IsProperClosedIn cl (f a) (f b) := by
  refine exists_forall_lt_imp hW _ fun s hs hchain => ?_
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨j, by simp⟩
  · obtain ⟨e', he'⟩ := exists_forall_isClosedIn hcl hs hne hchain
    obtain ⟨e'', he''⟩ := exists_isProperClosedIn hcopy hC e'
    exact ⟨e'', fun e he => (he' e he).trans_isProperClosedIn hcl he''⟩

/-- Finitely many elements of the union of a chain of sets belong to one member of the chain. -/
theorem exists_forall_mem [Nonempty W] {X ι : Type*} [Finite ι] {S : W → Set X} (hS : Monotone S)
    {x : ι → X} (hx : ∀ i, x i ∈ ⋃ a, S a) : ∃ a, ∀ i, x i ∈ S a := by
  choose a ha using fun i => mem_iUnion.1 (hx i)
  obtain ⟨b, hb⟩ := Finite.exists_le a
  exact ⟨b, fun i => hS (hb i) (ha i)⟩

/-- **The union of a chain of copies** of `G` in `C` is an elementary substructure of `C`. -/
theorem exists_elementarySubstructure [Nonempty W] {f : W → (G ↪ₑ[L] C)}
    (hf : Monotone fun a => range (f a)) :
    ∃ M : L.ElementarySubstructure C, (M : Set C) = ⋃ a, range (f a) := by
  let S : L.Substructure C :=
    { carrier := ⋃ a, range (f a)
      fun_mem := fun {n} F x hx => by
        obtain ⟨a, ha⟩ := exists_forall_mem hf hx
        choose g hg using ha
        refine mem_iUnion.2 ⟨a, Structure.funMap F g, ?_⟩
        rw [(f a).map_fun, show f a ∘ g = x from funext hg] }
  refine ⟨⟨S, S.isElementary_of_exists fun n φ x c hc => ?_⟩, rfl⟩
  obtain ⟨a, ha⟩ := exists_forall_mem hf fun i => (x i).2
  choose g hg using ha
  have hx : ((↑) ∘ x : Fin n → C) = f a ∘ g := funext fun i => (hg i).symm
  have h₀ : (default : Empty → C) = f a ∘ (default : Empty → G) := Subsingleton.elim _ _
  -- there is a solution in the copy `f a`
  have hex : φ.ex.Realize (f a ∘ (default : Empty → G)) (f a ∘ g) := by
    rw [← h₀, ← hx]
    exact BoundedFormula.realize_ex.2 ⟨c, hc⟩
  obtain ⟨g', hg'⟩ := BoundedFormula.realize_ex.1 (((f a).map_boundedFormula φ.ex _ _).1 hex)
  refine ⟨⟨f a g', mem_iUnion.2 ⟨a, mem_range_self g'⟩⟩, ?_⟩
  rw [hx, h₀, ← Fin.comp_snoc]
  exact ((f a).map_boundedFormula φ _ _).2 hg'

/-- **The dichotomy for the union.** Let `f` be a chain of copies of `G` in `C` in which every copy
is closed in all later ones, and let `M` be an elementary substructure of `C` whose universe is the
union of the chain. Then every subset of `M` that is definable with parameters is contained in a
member of the chain, or its complement is. -/
theorem subset_or_compl_subset_range [Nonempty W] (hhom : IsHomogeneous L cl)
    {f : W → (G ↪ₑ[L] C)} (hf : ∀ a b, a ≤ b → IsClosedIn cl (f a) (f b))
    {M : L.ElementarySubstructure C} (hM : (M : Set C) = ⋃ a, range (f a)) {X : Set M}
    (hX : (univ : Set M).Definable₁ L X) :
    ∃ a, (∀ x ∈ X, (x : C) ∈ range (f a)) ∨ ∀ x ∉ X, (x : C) ∈ range (f a) := by
  have hmono : Monotone fun a => range (f a) := fun a b hab => (hf a b hab).range_subset
  -- a formula with finitely many parameters
  obtain ⟨A, -, hA⟩ := definable_iff_finitely_definable.1 hX
  obtain ⟨φ, hφ⟩ := definable_iff_exists_formula_sum.1 hA
  have hXφ (x : M) :
      x ∈ X ↔ φ.Realize (Sum.elim (fun p : A => ((p : M) : C)) fun _ => (x : C)) := by
    have h₁ : x ∈ X ↔ φ.Realize (Sum.elim (fun p : A => (p : M)) fun _ => x) :=
      ⟨fun hx => hφ.subset (show (fun _ : Fin 1 => x) ∈ {v : Fin 1 → M | v 0 ∈ X} from hx),
        fun hx => hφ.symm.subset hx⟩
    rw [h₁, ← M.subtype.map_formula]
    refine iff_of_eq (congrArg _ ?_)
    ext (p | i) <;> rfl
  -- the parameters are in the copy `f a`
  obtain ⟨a, ha⟩ := exists_forall_mem hmono (x := fun p : A => ((p : M) : C))
    fun p => hM.subset (p : M).2
  choose p hp using ha
  -- two elements of `M` outside of this copy belong both to `X`, or none of them does
  have key (x y : M) (hx : (x : C) ∉ range (f a)) (hy : (y : C) ∉ range (f a)) (hxX : x ∈ X) :
      y ∈ X := by
    obtain ⟨b, hb⟩ := exists_forall_mem hmono (x := ![(x : C), (y : C)])
      (by simp [Fin.forall_fin_two, ← hM])
    obtain ⟨c, hac, hbc⟩ := exists_ge_ge a b
    obtain ⟨x', hx'⟩ : (x : C) ∈ range (f c) := hmono hbc (hb 0)
    obtain ⟨y', hy'⟩ : (y : C) ∈ range (f c) := hmono hbc (hb 1)
    obtain ⟨h, hh, he⟩ := hf a c hac
    -- the parameters in the larger copy, and their closure
    have hcl {z : G} (hz : f c z ∉ range (f a)) : z ∉ cl (range (h ∘ p)) := by
      intro hz'
      obtain ⟨g, rfl⟩ := hh.isClosed.closure_le_iff.2 (range_comp_subset_range p h) hz'
      exact hz ⟨g, he g⟩
    obtain ⟨σ, -, hσ, hσx⟩ := hhom _ (finite_range (h ∘ p)) x' y' (hcl (hx'.symm ▸ hx))
      (hcl (hy'.symm ▸ hy))
    have hpar (z : G) : (Sum.elim (fun p : A => ((p : M) : C)) fun _ : Fin 1 => f c z) =
        f c ∘ Sum.elim (h ∘ p) fun _ => z := by
      ext (q | i)
      · exact (hp q).symm.trans (he _)
      · rfl
    rw [hXφ, ← hx', hpar, (f c).map_formula] at hxX
    rw [hXφ, ← hy', hpar, (f c).map_formula, ← hσx]
    convert (StrongHomClass.realize_formula σ φ).2 hxX using 1
    ext (q | i)
    · exact (hσ _ (mem_range_self q)).symm
    · rfl
  refine ⟨a, or_iff_not_imp_left.2 fun h y hy => ?_⟩
  push Not at h
  obtain ⟨x, hxX, hx⟩ := h
  by_contra hya
  exact hy (key x y hx hya hxX)

/-- **Homogeneous pregeometries and quasi-minimal structures.** Let `G` be a countable structure in
an arbitrary language, with a pregeometry `cl` of infinite dimension. Suppose that for every finite
set `A` and all `x` and `y` outside of the closure of `A`, some automorphism of `G` preserves `cl`,
fixes `A` pointwise and maps `x` to `y`. Then `G` has an elementary extension of cardinality `ℵ₁` in
which every subset that is definable with parameters is countable or has a countable complement. -/
theorem exists_extension [Countable G] (hcl : cl.IsPregeometry)
    (hinf : ∃ I : Set G, I.Infinite ∧ cl.IsIndependentOver ∅ I) (hhom : IsHomogeneous L cl) :
    ∃ (M : Type max u v w) (_ : L.Structure M), Nonempty (G ↪ₑ[L] M) ∧ #M = ℵ₁ ∧
      ∀ X : Set M, (univ : Set M).Definable₁ L X → X.Countable ∨ Xᶜ.Countable := by
  have : Nonempty G := hinf.elim fun I hI => hI.1.nonempty.to_type
  obtain ⟨C, _, ⟨j⟩, hC⟩ := exists_isMonster.{u, v, w, max u v w} (L := L) G ℵ₁
  -- the chain
  let W : Type max u v w := (ℵ₁ : Cardinal.{max u v w}).ord.ToType
  have hWcard : #W = ℵ₁ := Cardinal.mk_ord_toType _
  have hW (a : W) : (Iio a).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, ← Cardinal.lt_aleph_one_iff]
    exact (Cardinal.mk_Iio_lt a (by rw [hWcard, Ordinal.type_toType])).trans_eq hWcard
  have : NoMaxOrder W := Cardinal.noMaxOrder Cardinal.aleph0_lt_aleph_one.le
  have : Nonempty W := Cardinal.mk_ne_zero_iff.1 (hWcard ▸ (Cardinal.aleph_pos 1).ne')
  obtain ⟨f, hf⟩ := exists_chain (W := W) (C := C) hW hcl.isFinitary
    (exists_isClosedCopy hcl hinf hhom)
    (fun a b hab => by
      obtain ⟨ρ, hρ⟩ := hC.exists_equiv (ι := ULift.{max u v w} G) (a ∘ ULift.down)
        (b ∘ ULift.down)
        ((Cardinal.mk_le_aleph0_iff.2 inferInstance).trans_lt Cardinal.aleph0_lt_aleph_one)
        (hab.comp ULift.down)
      exact ⟨ρ, fun g => hρ ⟨g⟩⟩) j
  have hle (a b : W) (hab : a ≤ b) : IsClosedIn cl (f a) (f b) := by
    rcases hab.eq_or_lt with rfl | hab
    · exact .refl _
    · exact (hf a b hab).isClosedIn
  have hmono : Monotone fun a => range (f a) := fun a b hab => (hle a b hab).range_subset
  obtain ⟨M, hM⟩ := exists_elementarySubstructure hmono
  have hmem (a : W) (g : G) : f a g ∈ M := hM.symm.subset (mem_iUnion.2 ⟨a, mem_range_self g⟩)
  refine ⟨M, inferInstance, ?_, le_antisymm ?_ ?_, fun X hX => ?_⟩
  · -- the embedding
    obtain ⟨a⟩ := ‹Nonempty W›
    refine ⟨⟨fun g => ⟨f a g, hmem a g⟩, fun n φ x => ?_⟩⟩
    rw [← M.subtype.map_formula, ← (f a).map_formula]
    rfl
  · -- there are at most `ℵ₁` elements
    have h₁ : #M = #(⋃ a, range (f a)) := congrArg (fun S : Set C => #S) hM
    rw [h₁]
    refine (Cardinal.mk_iUnion_le _).trans ?_
    rw [hWcard]
    refine (mul_le_mul_right (ciSup_le' fun a => Cardinal.le_aleph0_iff_set_countable.2
      (countable_range (f a))) _).trans ?_
    exact (Cardinal.mul_eq_left Cardinal.aleph0_lt_aleph_one.le
      Cardinal.aleph0_lt_aleph_one.le Cardinal.aleph0_ne_zero).le
  · -- every step of the chain gives a new element
    choose x hx hxf using fun a => (hf a (Order.succ a) (Order.lt_succ a)).exists_notMem
    have hxM (a : W) : x a ∈ M := by
      obtain ⟨g, hg⟩ := hx a
      exact hg ▸ hmem _ g
    rw [← hWcard]
    refine Cardinal.mk_le_of_injective (f := fun a => (⟨x a, hxM a⟩ : M)) fun a b hab => ?_
    have hab : x a = x b := congrArg Subtype.val hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hxf b (hab ▸ hmono (Order.succ_le_of_lt h) (hx a))
    · exact hxf a (hab ▸ hmono (Order.succ_le_of_lt h) (hx b))
  · obtain ⟨a, h | h⟩ := subset_or_compl_subset_range hhom hle hM hX
    · exact .inl (((countable_range (f a)).preimage Subtype.val_injective).mono fun x hx => h x hx)
    · exact .inr (((countable_range (f a)).preimage Subtype.val_injective).mono fun x hx => h x hx)

end P0038
