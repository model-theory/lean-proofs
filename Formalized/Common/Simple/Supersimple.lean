module

public import Formalized.Common.Simple.Basic
public import Formalized.Common.Supersimple

/-!
# Supersimple theories in a monster model

Let `𝕄` be a monster model of a supersimple theory. Every finite set `A` is independent from every
set `B`, small or not, over a finite subset of `B`. So there is no infinite sequence of forking
extensions of the type of a finite set. This often takes the place of the SU-rank.

* `FirstOrder.Language.IsSupersimpleIn`: the theory of `𝕄` is simple, and every finite set is
  independent from every set `B` over a finite subset of `B`.
* `FirstOrder.Language.Theory.IsSupersimple.isSupersimpleIn`: this is true if `𝕄` is a model of a
  supersimple theory.
* `FirstOrder.Language.IsSupersimpleIn.wellFounded_forkExt`: there is no infinite sequence of
  forking extensions.
* `FirstOrder.Language.Formula.Forks.exists_countable`: if a formula forks, then countably many
  elements of the monster model show this.
-/

@[expose] public section

universe u v w

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {A B C : Set 𝕄}

variable (L 𝕄) in
/-- The theory of `𝕄` is **supersimple**: it is simple, and every finite set is independent from
every set `B` over a finite subset of `B`. -/
class IsSupersimpleIn : Prop extends IsSimpleIn L 𝕄 where
  exists_finite (A B : Set 𝕄) (hA : A.Finite) : ∃ C ⊆ B, C.Finite ∧ L.ForkIndep C A B

variable (L) in
/-- The type of `q.1` over `q.2` is an extension of the type of `p.1` over `p.2` that forks over
`p.2`. -/
def ForkExt (q p : Set 𝕄 × Set 𝕄) : Prop :=
  p.2 ⊆ q.2 ∧ (∃ τ : 𝕄 ≃[L] 𝕄, τ.Fixes p.2 ∧ q.1 = τ '' p.1) ∧ ¬ L.ForkIndep p.2 q.1 q.2

/-- There is no infinite sequence of forking extensions of the type of a finite set. -/
theorem IsSupersimpleIn.wellFounded_forkExt [IsSupersimpleIn L 𝕄] :
    WellFounded fun q p : {p : Set 𝕄 × Set 𝕄 // p.1.Finite} => L.ForkExt q.1 p.1 := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  choose hD hτ hfork using hf
  choose τ hτ hc using hτ
  -- the automorphisms `ρ n` map all finite sets of the sequence to the first one
  let ρ : ℕ → 𝕄 ≃[L] 𝕄 := fun n => Nat.rec (.refl L 𝕄) (fun n σ => σ.comp (τ n).symm) n
  have hρ (n : ℕ) : ρ (n + 1) = (ρ n).comp (τ n).symm := rfl
  have h₁ (n : ℕ) : ρ n '' (f n).1.1 = (f 0).1.1 := by
    induction n with
    | zero => exact (Equiv.Fixes.refl _).image_eq
    | succ n ih => rw [hc n, hρ, Equiv.image_comp, Equiv.symm_image_image, ih]
  have h₂ (n : ℕ) : ρ (n + 1) '' (f n).1.2 = ρ n '' (f n).1.2 := by
    rw [hρ, Equiv.image_comp, (hτ n).symm.image_eq]
  -- the images of the bases increase, and one of them is large enough for their union
  have hmono : Monotone fun n => ρ n '' (f n).1.2 := monotone_nat_of_le_succ fun n => by
    rw [← h₂]
    exact image_mono (hD n)
  obtain ⟨F, hF, hfin, hind⟩ := IsSupersimpleIn.exists_finite (L := L) (f 0).1.1
    (⋃ n, ρ n '' (f n).1.2) (f 0).2
  obtain ⟨_, d, -, rfl⟩ := hfin.fin_param
  obtain ⟨n, hn⟩ := exists_forall_mem_of_monotone hmono (range_subset_iff.1 hF)
  have h₃ : L.ForkIndep (ρ n '' (f n).1.2) (f 0).1.1 (ρ (n + 1) '' (f (n + 1)).1.2) :=
    (hind.mono_base (range_subset_iff.2 hn) ((subset_iUnion (fun n => ρ n '' (f n).1.2) n).trans
      subset_union_right)).mono_right (subset_iUnion (fun n => ρ n '' (f n).1.2) (n + 1))
  rw [← h₁ (n + 1), ← h₂] at h₃
  exact hfork n ((IndepOf.image_iff forkSmall_isInvariant (ρ (n + 1))).1 h₃)

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

/-- If the formula `φ(x; b)` forks over the small set `C`, then countably many elements of `𝕄` show
this. So the formula also forks in every elementary substructure `N` that contains them, over every
set of elements of `N` that belong to `C`. -/
theorem Formula.Forks.exists_countable [SmallerThan κ C] {n m : ℕ}
    {φ : L.Formula (Fin n ⊕ Fin m)} {b : Fin m → 𝕄} (h : φ.Forks b C) :
    ∃ S : Set 𝕄, S.Countable ∧ ∀ (N : Type (max u v)) [L.Structure N] (f : N ↪ₑ[L] 𝕄),
      S ⊆ range f → ∀ (b' : Fin m → N) (C' : Set N), f ∘ b' = b → f '' C' ⊆ C →
        φ.Forks b' C' := by
  obtain ⟨r, K, ψ, d, hd, hφ⟩ := forks_iff_exists_divides.1 h
  choose k c hc hk using fun l => Formula.divides_iff_exists_conjOver.1 (hd l)
  refine ⟨(range fun p : Σ l, Fin (K l) => d p.1 p.2) ∪
    range fun p : Σ l, ℕ × Fin (K l) => c p.1 p.2.1 p.2.2,
    (countable_range _).union (countable_range _), fun N _ f hS b' C' hb hC => ?_⟩
  choose d' hd' using fun l j => hS (.inl ⟨⟨l, j⟩, rfl⟩)
  choose c' hc' using fun l i j => hS (.inr ⟨⟨l, i, j⟩, rfl⟩)
  replace hd' (l : Fin r) : f ∘ d' l = d l := funext (hd' l)
  replace hc' (l : Fin r) (i : ℕ) : f ∘ c' l i = c l i := funext (hc' l i)
  refine Formula.forks_of_forall_exists ψ d' (fun l => ?_) fun x hx => ?_
  · refine Formula.divides_of_forall_sameTypeOver (k l) (c' l) (fun i => ?_) fun s hs ⟨x, hx⟩ => ?_
    · rw [← sameTypeOver_comp_iff f, hc', hd']
      exact (hc l i).symm.sameTypeOver.mono hC
    · refine hk l s hs ⟨f ∘ x, fun i hi => ?_⟩
      rw [← hc', ← Sum.comp_elim, f.map_formula]
      exact hx i hi
  · obtain ⟨l, hl⟩ := hφ (f ∘ x) (by rwa [← hb, ← Sum.comp_elim, f.map_formula])
    exact ⟨l, by rwa [← hd', ← Sum.comp_elim, f.map_formula] at hl⟩

/-- If a monster model is a model of a supersimple theory, then every finite set is independent from
every set `B` over a finite subset of `B`, where `B` can be large. -/
theorem Theory.IsSupersimple.isSupersimpleIn {T : L.Theory} (hT : T.IsSupersimple) [Nonempty 𝕄]
    [𝕄 ⊨ T] : IsSupersimpleIn L 𝕄 := by
  refine { hT.isSimple.isSimpleIn with exists_finite := fun A B hA => ?_ }
  obtain ⟨m, a, -, rfl⟩ := hA.fin_param
  by_contra! h
  -- for every finite subset `C` of `B` there is a formula that shows that the type forks over `C`
  have key (C : {C : Set 𝕄 // C ⊆ B ∧ C.Finite}) : ∃ (k : ℕ) (φ : L.Formula (Fin m ⊕ Fin k))
      (b : Fin k → 𝕄), (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim a b) ∧ φ.Forks b C.1 := by
    have := h C.1 C.2.1 C.2.2
    rwa [forkIndep_range_iff, not_not, union_eq_right.2 C.2.1] at this
  choose k φ b hb ha hφ using key
  -- we add the parameters of these formulas, one after the other
  let C : ℕ → {C : Set 𝕄 // C ⊆ B ∧ C.Finite} := fun n =>
    Nat.rec ⟨∅, empty_subset B, finite_empty⟩ (fun _ C => ⟨C.1 ∪ range (b C),
      union_subset C.2.1 (range_subset_iff.2 (hb C)), C.2.2.union (finite_range _)⟩) n
  have hC (n : ℕ) : (C (n + 1)).1 = (C n).1 ∪ range (b (C n)) := rfl
  have hmono : Monotone fun n => (C n).1 := monotone_nat_of_le_succ fun n => by
    rw [hC]
    exact subset_union_left
  have hsmall (n : ℕ) : SmallerThan κ (C n).1 :=
    have := (C n).2.2.to_subtype
    inferInstance
  choose S hS hN using fun n => (hφ (C n)).exists_countable
  -- all of this happens in a small elementary substructure
  obtain ⟨N, _, f, hf⟩ := exists_elementaryEmbedding_of_countable (L := L) 𝕄
    (s := range a ∪ ((⋃ n, (C n).1) ∪ ⋃ n, S n))
    ((countable_range a).union ((countable_iUnion fun n => (C n).2.2.countable).union
      (countable_iUnion hS)))
  choose a' ha' using fun i => hf (.inl ⟨i, rfl⟩)
  replace ha' : f ∘ a' = a := funext ha'
  have hCf (n : ℕ) : (C n).1 ⊆ range f := (subset_iUnion (fun n => (C n).1) n).trans
    ((subset_union_left.trans subset_union_right).trans hf)
  have hbf (n : ℕ) (i : Fin (k (C n))) : b (C n) i ∈ (C (n + 1)).1 := .inr ⟨i, rfl⟩
  choose b' hb' using fun n i => hCf (n + 1) (hbf n i)
  have : Nonempty N := (f.elementarilyEquivalent.nonempty_iff).2 inferInstance
  have : N ⊨ T := (f.theory_model_iff T).2 inferInstance
  obtain ⟨F, hF, hfin, hnot⟩ := hT.2 N m a' (⋃ n, f ⁻¹' (C n).1)
  obtain ⟨_, d, -, rfl⟩ := hfin.fin_param
  obtain ⟨n, hn⟩ := exists_forall_mem_of_monotone (fun i j hij => preimage_mono (hmono hij))
    (range_subset_iff.1 hF)
  refine hnot ⟨_, φ (C n), b' n, fun i => mem_iUnion.2 ⟨n + 1, ?_⟩, ?_, ?_⟩
  · rw [mem_preimage, hb']
    exact hbf n i
  · rw [← f.map_formula, Sum.comp_elim, ha', show f ∘ b' n = b (C n) from funext (hb' n)]
    exact ha (C n)
  · exact (hN n N f ((subset_iUnion S n).trans ((subset_union_right.trans
      subset_union_right).trans hf)) (b' n) (f ⁻¹' (C n).1) (funext (hb' n))
        (image_preimage_subset f _)).mono (range_subset_iff.2 hn)

end FirstOrder.Language
