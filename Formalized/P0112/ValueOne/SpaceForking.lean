module

public import Formalized.Common.NSOP1.ForkingCalculus
public import Formalized.P0112.ValueOne.SpaceTheory

/-!
# Forking in the vector space with a marked independent set

Let `V` be a model of the theory `P0112.Space.theory`, and let `Γ` be its marked set. For a set `X`
of elements let `⟨X ∪ Γ⟩` be the span of `X ∪ Γ`.

* `P0112.Space.exists_fixes_of_notMem`: any two elements outside of `⟨X ∪ Γ⟩` are conjugate under an
  automorphism that fixes `X`.
* `P0112.Space.exists_exchange`: two marked elements can be exchanged by an automorphism.
* `P0112.Space.forkIndep_iff`: in a monster model, an element `a` outside of `⟨Γ⟩` is independent
  from the small set `X` if and only if it is not in `⟨X ∪ Γ⟩`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Set Submodule

namespace P0112.Space

/-! ### Automorphisms -/

section Automorphisms

variable {V : Type} [lang.Structure V] [AddCommGroup V] [Module (ZMod 2) V] [Compat V]

/-- A linear automorphism that preserves the marked set is an automorphism of the structure. -/
def toEquiv (g : V ≃ₗ[ZMod 2] V) (hg : ∀ x, g x ∈ marked V ↔ x ∈ marked V) : V ≃[lang] V where
  toEquiv := g.toEquiv
  map_fun' := by
    intro n f v
    cases f with
    | zero => exact (congrArg g (Compat.funMap_zero v)).trans ((map_zero g).trans
        (Compat.funMap_zero _).symm)
    | add => exact (congrArg g (Compat.funMap_add v)).trans ((g.map_add _ _).trans
        (Compat.funMap_add (g ∘ v)).symm)
  map_rel' := by
    intro n r v
    cases r with
    | marked =>
      have h (w : Fin 1 → V) : RelMap (L := lang) Rel.marked w ↔ w 0 ∈ marked V := by
        rw [marked, mem_ofPred_eq]
        congr!
        ext i
        rw [Subsingleton.elim i 0]
        rfl
      exact (h _).trans ((hg (v 0)).trans (h v).symm)

@[simp]
theorem toEquiv_apply (g : V ≃ₗ[ZMod 2] V) (hg : ∀ x, g x ∈ marked V ↔ x ∈ marked V) (x : V) :
    toEquiv g hg x = g x := rfl

/-- Any two elements that are not in the span of `X` and the marked set are conjugate under an
automorphism that fixes `X` and the marked set. -/
theorem exists_fixes_of_notMem {X : Set V} {a a' : V} (ha : a ∉ span (ZMod 2) (X ∪ marked V))
    (ha' : a' ∉ span (ZMod 2) (X ∪ marked V)) :
    ∃ σ : V ≃[lang] V, σ.Fixes (X ∪ marked V) ∧ σ a = a' := by
  obtain ⟨g, hg, hga⟩ := exists_equiv_of_notMem ha ha'
  have h (x : V) (hx : x ∈ X ∪ marked V) : g x = x := hg x (subset_span hx)
  refine ⟨toEquiv g fun x => ⟨fun hx => ?_, fun hx => ?_⟩, h, hga⟩
  · have := h _ (.inr hx)
    rwa [← g.injective this]
  · rwa [h x (.inr hx)]

/-- Two marked elements `γ` and `γ'` can be exchanged by an automorphism that fixes the other marked
elements and the subspace `B`, if neither `γ` nor `γ'` occurs in a finite sum of marked elements
that belongs to `B`. -/
theorem exists_exchange {B : Submodule (ZMod 2) V} {γ γ' : V} (hγ : γ ∈ marked V)
    (hγ' : γ' ∈ marked V)
    (h : ∀ s : Finset V, ↑s ⊆ marked V → ∑ y ∈ s, y ∈ B → γ ∉ s ∧ γ' ∉ s) :
    ∃ σ : V ≃[lang] V, σ.Fixes (B : Set V) ∧
      (∀ x ∈ marked V, x ≠ γ → x ≠ γ' → σ x = x) ∧ σ γ = γ' ∧ σ γ' = γ := by
  obtain ⟨g, hB, hg, h₁, h₂⟩ := exists_equiv_exchange hγ hγ' h
  have key (x : V) (hx : x ∈ marked V) : g x ∈ marked V := by
    by_cases hx₁ : x = γ
    · rwa [hx₁, h₁]
    by_cases hx₂ : x = γ'
    · rwa [hx₂, h₂]
    rwa [hg x hx hx₁ hx₂]
  have inv (x : V) (hx : x ∈ marked V) : g (g x) = x := by
    by_cases hx₁ : x = γ
    · rw [hx₁, h₁, h₂]
    by_cases hx₂ : x = γ'
    · rw [hx₂, h₂, h₁]
    rw [hg x hx hx₁ hx₂, hg x hx hx₁ hx₂]
  refine ⟨toEquiv g fun x => ⟨fun hx => ?_, key x⟩, hB, hg, h₁, h₂⟩
  have h₃ : g (g x) = x := g.injective (inv _ hx)
  have h₄ := key _ hx
  rwa [h₃] at h₄

end Automorphisms

/-! ### Forking in a monster model -/

section Forking

open Cardinal

variable {κ : Cardinal.{0}} {𝕄 : Type} [lang.Structure 𝕄] [AddCommGroup 𝕄] [Module (ZMod 2) 𝕄]
  [Compat 𝕄] [BigMonster lang κ 𝕄] [RegularUncountable κ] {X : Set 𝕄} {a : 𝕄}

/-- There are elements outside of the span of a small set and the marked set. -/
theorem exists_notMem_span (ι : Std ↪ₑ[lang] 𝕄) (X : Set 𝕄) [SmallerThan κ X] :
    ∃ a : 𝕄, a ∉ span (ZMod 2) (X ∪ marked 𝕄) := by
  classical
  have : Nonempty 𝕄 := ⟨0⟩
  have : 𝕄 ⊨ theory := (ι.theory_model_iff theory).1 inferInstance
  -- the formula "`x + ∑ F` is not the sum of `n` marked elements"
  have H (p : Finset X × ℕ) : ∃ φ : lang.Formula (Fin 1 ⊕ X), ∀ x : Fin 1 → 𝕄,
      φ.Realize (Sum.elim x Subtype.val) ↔ ¬ IsSum p.2 (x 0 + ∑ y ∈ p.1, (y : 𝕄)) := by
    obtain ⟨φ, hφ⟩ := (uniformlyDefinable_isSum p.2 (addTerm (.var (Sum.inl 0))
      (sumTerm (p.1.toList.map Sum.inr)) : lang.Term (Fin 1 ⊕ X))).not
    refine ⟨φ, fun x => (hφ (.of theory 𝕄) _).trans (not_congr (iff_of_eq (congrArg _ ?_)))⟩
    refine (realize_addTerm (V := 𝕄) _ _ _).trans ?_
    rw [realize_sumTerm, List.map_map, Term.realize_var, Sum.elim_inl]
    congr 1
    exact Finset.sum_map_toList p.1 fun y : X => (y : 𝕄)
  choose φ hφ using H
  have hfin (s : Finset (Finset X × ℕ)) : ∃ x : Fin 1 → 𝕄, ∀ p ∈ s,
      (φ p).Realize (Sum.elim x Subtype.val) := by
    -- infinitely many elements are independent modulo the marked set
    obtain ⟨g, -, hg⟩ := exists_seq ι
    let X₀ : Finset X := s.sup Prod.fst
    by_contra! hx
    have h (i : ℕ) : ∃ t ⊆ X₀, g i + ∑ y ∈ t, (y : 𝕄) ∈ span (ZMod 2) (marked 𝕄) := by
      obtain ⟨p, hp, hp'⟩ := hx fun _ => g i
      rw [hφ, not_not] at hp'
      exact ⟨p.1, Finset.le_sup (f := Prod.fst) hp, mem_span_marked_iff.2 ⟨_, hp'⟩⟩
    choose t ht ht' using h
    obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite
      fun i => (⟨t i, Finset.mem_powerset.2 (ht i)⟩ : X₀.powerset)
    have h₁ := add_mem (ht' i) (ht' j)
    rw [show t j = t i from congrArg Subtype.val h.symm, add_add_add_comm, ZModModule.add_self,
      add_zero] at h₁
    exact hg i j hij h₁
  obtain ⟨x, hx⟩ := exists_forall_realize_of_finset (κ := κ) hfin
  refine ⟨x 0, fun h => ?_⟩
  rw [span_union, Submodule.mem_sup] at h
  obtain ⟨u, hu, m, hm, h⟩ := h
  obtain ⟨t, ht, rfl⟩ := mem_span_iff.1 hu
  obtain ⟨n, hn⟩ := mem_span_marked_iff.1 hm
  have h₁ : (∑ y ∈ t.subtype (· ∈ X), (y : 𝕄)) = ∑ y ∈ t, y :=
    Finset.sum_subtype_of_mem (fun y => y) fun y hy => ht hy
  refine (hφ (t.subtype (· ∈ X), n) x).1 (hx _) ?_
  have h₂ : x 0 + ∑ y ∈ t, y = m := by
    rw [← h, add_right_comm, ZModModule.add_self, zero_add]
  rw [h₁, h₂]
  exact hn

omit [BigMonster lang κ 𝕄] [RegularUncountable κ] in
theorem apply_mem_span_iff [Nonempty 𝕄] [𝕄 ⊨ theory] (σ : 𝕄 ≃[lang] 𝕄) {X : Set 𝕄} {x : 𝕄} :
    σ x ∈ span (ZMod 2) (σ '' X ∪ marked 𝕄) ↔ x ∈ span (ZMod 2) (X ∪ marked 𝕄) :=
  map_mem_span_union_iff σ.toElementaryEmbedding

omit [BigMonster lang κ 𝕄] [RegularUncountable κ] in
/-- An element outside of the span of the marked set that is in the span of `X` and the marked set
depends on `X`. -/
theorem not_forkIndep_of_mem (ι : Std ↪ₑ[lang] 𝕄) (ha₀ : a ∉ span (ZMod 2) (marked 𝕄))
    (ha : a ∈ span (ZMod 2) (X ∪ marked 𝕄)) : ¬ lang.ForkIndep ∅ {a} X := by
  have : Nonempty 𝕄 := ⟨0⟩
  have : 𝕄 ⊨ theory := (ι.theory_model_iff theory).1 inferInstance
  rw [span_union, Submodule.mem_sup] at ha
  obtain ⟨u, hu, m, hm, rfl⟩ := ha
  obtain ⟨t, ht, rfl⟩ := mem_span_iff.1 hu
  obtain ⟨n, hn⟩ := mem_span_marked_iff.1 hm
  have hu₀ : ∑ y ∈ t, y ∉ span (ZMod 2) (marked 𝕄) := fun h => ha₀ (add_mem h hm)
  let b : Fin t.card → 𝕄 := fun i => t.equivFin.symm i
  have hb : ∑ i, b i = ∑ y ∈ t, y := by
    rw [Equiv.sum_comp t.equivFin.symm (fun y : t => (y : 𝕄)), Finset.sum_coe_sort t fun y => y]
  -- the formula "`x + ∑ y` is the sum of `n` marked elements"
  obtain ⟨φ, hφ⟩ : ∃ φ : lang.Formula (Fin 1 ⊕ Fin t.card), ∀ (x : Fin 1 → 𝕄) (y : Fin _ → 𝕄),
      φ.Realize (Sum.elim x y) ↔ IsSum n (x 0 + ∑ i, y i) := by
    obtain ⟨φ, hφ⟩ := uniformlyDefinable_isSum n (addTerm (.var (Sum.inl 0))
      (sumTerm ((List.finRange _).map Sum.inr)) : lang.Term (Fin 1 ⊕ Fin t.card))
    refine ⟨φ, fun x y => (hφ (.of theory 𝕄) _).trans (iff_of_eq (congrArg _ ?_))⟩
    refine (realize_addTerm (V := 𝕄) _ _ _).trans ?_
    rw [realize_sumTerm, List.map_map, Term.realize_var, Sum.elim_inl, Fin.sum_univ_def]
    rfl
  -- conjugates of the sum of the parameters that are independent modulo the marked set
  obtain ⟨g, hg₀, hg⟩ := exists_seq ι
  have h (i : ℕ) : ∃ σ : 𝕄 ≃[lang] 𝕄, σ (∑ i, b i) = g i := by
    obtain ⟨σ, -, hσ⟩ := exists_fixes_of_notMem (X := ∅) (a := ∑ i, b i) (a' := g i)
      (by rwa [empty_union, hb]) (by rw [empty_union]; exact hg₀ i)
    exact ⟨σ, hσ⟩
  choose σ hσ using h
  have hdiv : φ.Divides b ∅ := by
    refine Formula.divides_of_forall_sameTypeOver 2 (fun i => σ i ∘ b)
      (fun i => ((σ i).sameTypeOver (by simp) b).symm) fun s hs => ?_
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hs
    rintro ⟨x, hx⟩
    have key (i : ℕ) : ∑ k, (σ i ∘ b) k = g i := by
      rw [← hσ]
      exact (map_sum (linearMap (σ i).toElementaryEmbedding) b _).symm
    have h₁ := mem_span_marked_iff.2 ⟨n, (hφ _ _).1 (hx i (by simp))⟩
    have h₂ := mem_span_marked_iff.2 ⟨n, (hφ _ _).1 (hx j (by simp))⟩
    have h₃ := add_mem h₁ h₂
    rw [key, key, add_add_add_comm, ZModModule.add_self, zero_add] at h₃
    exact hg i j hij h₃
  refine fun h => h φ (fun _ => ∑ y ∈ t, y + m) b (fun _ => rfl) (fun i => .inr (ht ?_)) ?_
    hdiv.forks
  · exact (t.equivFin.symm i).2
  · rw [hφ, hb, add_right_comm, ZModModule.add_self, zero_add]
    exact hn

include κ

/-- An element that is not in the span of `X` and the marked set is independent from `X`. -/
theorem forkIndep_of_notMem (ι : Std ↪ₑ[lang] 𝕄) (ha : a ∉ span (ZMod 2) (X ∪ marked 𝕄)) :
    lang.ForkIndep ∅ {a} X := by
  have : Nonempty 𝕄 := ⟨0⟩
  have : 𝕄 ⊨ theory := (ι.theory_model_iff theory).1 inferInstance
  intro n m φ a' b ha' hb hφ (hfork : φ.Forks b ∅)
  obtain rfl : a' = fun _ => a := funext ha'
  have hbX : range b ⊆ X := by
    rintro _ ⟨i, rfl⟩
    simpa using hb i
  obtain ⟨r, K, ψ, d, hd, hψ⟩ := (forks_iff_exists_divides (κ := κ)).1 hfork
  -- an element `a₁` outside of the span of all parameters satisfies one of the formulas `ψ`
  obtain ⟨a₁, ha₁⟩ := exists_notMem_span ι (range b ∪ ⋃ l, range (d l))
  have hsub {Y Z : Set 𝕄} (h : Y ⊆ Z) : span (ZMod 2) (Y ∪ marked 𝕄) ≤
      span (ZMod 2) (Z ∪ marked 𝕄) := span_mono (union_subset_union_left _ h)
  obtain ⟨σ, hσ, rfl⟩ := exists_fixes_of_notMem (fun h => ha (hsub hbX h))
    fun h => ha₁ (hsub subset_union_left h)
  obtain ⟨l, hl⟩ := hψ (fun _ => σ a) <| by
    have := (σ.toElementaryEmbedding.map_formula φ _).2 hφ
    rw [Sum.comp_elim] at this
    convert this using 2
    · rfl
    · exact ((hσ.mono subset_union_left).comp_eq fun i => mem_range_self i).symm
  -- but then an element outside of the span of all conjugates satisfies all the conjugates
  obtain ⟨k, c, hc, hk⟩ := (Formula.divides_iff_exists_conjOver (κ := κ)).1 (hd l)
  obtain ⟨a₂, ha₂⟩ := exists_notMem_span ι (entries c univ)
  refine hk (Finset.range k) (Finset.card_range k) ⟨fun _ => a₂, fun i _ => ?_⟩
  obtain ⟨τ, -, hτ⟩ := hc i
  have h₁ : τ (σ a) ∉ span (ZMod 2) (range (c i) ∪ marked 𝕄) := by
    rw [← hτ, range_comp, apply_mem_span_iff]
    exact fun h => ha₁ (hsub (subset_union_of_subset_right
      (subset_iUnion (fun l => range (d l)) l) _) h)
  obtain ⟨ρ, hρ, h₂⟩ := exists_fixes_of_notMem h₁
    fun h => ha₂ (hsub (range_subset_entries (mem_univ i)) h)
  have := ((ρ.comp τ).toElementaryEmbedding.map_formula (ψ l) _).2 hl
  rw [Sum.comp_elim] at this
  convert this using 2
  · exact funext fun _ => h₂.symm
  · rw [← hτ] at hρ ⊢
    exact ((hρ.mono subset_union_left).comp_eq (fun i => mem_range_self i)).symm

/-- **Forking in the example.** An element `a` outside of the span of the marked set is independent
from `X` if and only if it is not in the span of `X` and the marked set. -/
theorem forkIndep_iff (ι : Std ↪ₑ[lang] 𝕄) (ha : a ∉ span (ZMod 2) (marked 𝕄)) :
    lang.ForkIndep ∅ {a} X ↔ a ∉ span (ZMod 2) (X ∪ marked 𝕄) :=
  ⟨fun h h' => not_forkIndep_of_mem ι ha h' h, forkIndep_of_notMem ι⟩

end Forking

end P0112.Space
