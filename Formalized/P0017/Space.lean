module

public import Formalized.P0017.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Polish
import Mathlib.SetTheory.Cardinal.Free

/-!
# The Polish space of finitely generated groups with a marked generating tuple

A tuple `(g₀, …, gₘ₋₁)` of generators is identified with `(g₀, …, gₘ₋₁, 1)`. So a marked group is a
sequence `(g₀, g₁, …)` of generators that is equal to `1` from some place on, in other words a
normal subgroup of the free group on `0, 1, 2, …` that contains almost all letters.

## Main definitions

* `P0017.MarkedGroup`: the finitely generated marked groups.
* `P0017.MarkedGroup.withGenerators m`: those with at most `m` marked generators.
* The topology of `MarkedGroup`: a subbase consists of the sets `{G | w ∈ G.ker}`, their
  complements, and the sets `withGenerators m`. So the sets `withGenerators m` are open and closed,
  and in each of them a sequence `(Gₙ)` converges to `G` if every word that is trivial in `G` is
  trivial in almost all `Gₙ`, and every other word is nontrivial in almost all `Gₙ`.

## Main results

* `P0017.MarkedGroup.polishSpace`: this is a Polish space.
* `P0017.MarkedGroup.measurable_iff`, `P0017.MarkedGroup.continuous_of_isClopen`: criteria for
  Borel maps and for continuous maps into it.
-/

@[expose] public section

open Set Topology

namespace P0017

/-- A finitely generated group with a marked finite tuple of generators, where a tuple is identified
with the one that is obtained by appending the identity: the kernel of the map from the free group
on the letters `0, 1, 2, …`, which contains almost all letters. -/
@[ext] structure MarkedGroup where
  /-- The words that are trivial in the group. -/
  ker : Subgroup (FreeGroup ℕ)
  normal : ker.Normal
  almost_all : ∃ m, ∀ k ≥ m, FreeGroup.of k ∈ ker

namespace MarkedGroup

/-- The words that are trivial in `G` form a normal subgroup, and so `FreeGroup ℕ ⧸ G.ker` is a
group. It is the group that the point `G` stands for. -/
instance (G : MarkedGroup) : G.ker.Normal := G.normal

/-- The groups with at most `m` marked generators. -/
def withGenerators (m : ℕ) : Set MarkedGroup := {G | ∀ k ≥ m, FreeGroup.of k ∈ G.ker}

/-- The topology of the union of the spaces `withGenerators m`, each of which is open and closed and
has the topology of pointwise convergence. -/
instance : TopologicalSpace MarkedGroup :=
  .generateFrom ({s | ∃ w, s = {G | w ∈ G.ker}} ∪ {s | ∃ w, s = {G | w ∉ G.ker}} ∪
    {s | ∃ m, s = withGenerators m})

instance : MeasurableSpace MarkedGroup := borel _

instance : BorelSpace MarkedGroup := ⟨rfl⟩

theorem isOpen_mem (w : FreeGroup ℕ) : IsOpen {G : MarkedGroup | w ∈ G.ker} :=
  TopologicalSpace.isOpen_generateFrom_of_mem (.inl (.inl ⟨w, rfl⟩))

theorem isOpen_notMem (w : FreeGroup ℕ) : IsOpen {G : MarkedGroup | w ∉ G.ker} :=
  TopologicalSpace.isOpen_generateFrom_of_mem (.inl (.inr ⟨w, rfl⟩))

theorem isOpen_withGenerators (m : ℕ) : IsOpen (withGenerators m) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (.inr ⟨m, rfl⟩)

theorem isClopen_mem (w : FreeGroup ℕ) : IsClopen {G : MarkedGroup | w ∈ G.ker} :=
  ⟨⟨isOpen_notMem w⟩, isOpen_mem w⟩

theorem isClosed_withGenerators (m : ℕ) : IsClosed (withGenerators m) := by
  have : withGenerators m = ⋂ k ≥ m, {G : MarkedGroup | FreeGroup.of k ∈ G.ker} := by
    ext G; simp [withGenerators]
  rw [this]
  exact isClosed_iInter fun k => isClosed_iInter fun _ => (isClopen_mem _).1

theorem withGenerators_mono {m n : ℕ} (h : m ≤ n) : withGenerators m ⊆ withGenerators n :=
  fun _ hG k hk => hG k (h.trans hk)

theorem exists_mem_withGenerators (G : MarkedGroup) : ∃ m, G ∈ withGenerators m := G.almost_all

open Classical in
/-- The least number of marked generators. -/
noncomputable def rank (G : MarkedGroup) : ℕ := Nat.find G.exists_mem_withGenerators

theorem mem_withGenerators_iff {G : MarkedGroup} {m : ℕ} : G ∈ withGenerators m ↔ G.rank ≤ m := by
  classical
  constructor
  · intro h
    exact Nat.find_min' _ h
  · intro h
    exact withGenerators_mono h (Nat.find_spec G.exists_mem_withGenerators)

open Classical in
/-- The characteristic function of the kernel, and the number of marked generators. -/
noncomputable def code (G : MarkedGroup) : (FreeGroup ℕ → Bool) × ℕ :=
  (fun w => decide (w ∈ G.ker), G.rank)

theorem code_fst {G : MarkedGroup} {w : FreeGroup ℕ} : G.code.1 w = true ↔ w ∈ G.ker := by
  simp [code]

theorem code_injective : Function.Injective code := by
  intro G H h
  ext w
  rw [← code_fst, ← code_fst, h]

theorem continuous_code : Continuous code := by
  refine .prodMk (continuous_pi fun w => ?_) ?_
  · refine continuous_discrete_rng.2 fun b => ?_
    cases b
    · convert isOpen_notMem w using 1
      ext G; simp
    · convert isOpen_mem w using 1
      ext G; simp
  · refine continuous_discrete_rng.2 fun m => ?_
    have : rank ⁻¹' {m} = withGenerators m ∩ (⋃ k < m, withGenerators k)ᶜ := by
      ext G
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_withGenerators_iff,
        mem_compl_iff, mem_iUnion, not_exists, not_le]
      constructor
      · rintro rfl
        exact ⟨le_rfl, fun k hk => hk⟩
      · rintro ⟨h1, h2⟩
        by_contra h
        exact lt_irrefl _ (h2 _ (lt_of_le_of_ne h1 h))
    rw [this]
    have h : IsClosed (⋃ k < m, withGenerators k) :=
      (Set.finite_Iio m).isClosed_biUnion fun k _ => isClosed_withGenerators k
    exact (isOpen_withGenerators m).inter h.isOpen_compl

theorem isInducing_code : IsInducing code := by
  refine ⟨le_antisymm continuous_code.le_induced ?_⟩
  have c : ∀ w, Continuous fun p : (FreeGroup ℕ → Bool) × ℕ => p.1 w := fun w =>
    (continuous_apply w).comp continuous_fst
  refine le_generateFrom ?_
  rintro s ((⟨w, rfl⟩ | ⟨w, rfl⟩) | ⟨m, rfl⟩)
  · exact ⟨_, (isOpen_discrete {true}).preimage (c w), ext fun G => code_fst⟩
  · refine ⟨_, (isOpen_discrete {false}).preimage (c w), ext fun G => ?_⟩
    simp [code]
  · exact ⟨_, (isOpen_discrete (Iic m)).preimage continuous_snd,
      ext fun G => mem_withGenerators_iff.symm⟩

theorem isClosed_range_code : IsClosed (range code) := by
  have key : range code = {p : (FreeGroup ℕ → Bool) × ℕ | p.1 1 = true} ∩
      ((⋂ u, ⋂ v, {p | p.1 u = true → p.1 v = true → p.1 (u * v) = true}) ∩
      ((⋂ u, {p | p.1 u = true → p.1 u⁻¹ = true}) ∩
      ((⋂ u, ⋂ v, {p | p.1 u = true → p.1 (v * u * v⁻¹) = true}) ∩
      ((⋂ k, {p | p.2 ≤ k → p.1 (FreeGroup.of k) = true}) ∩
      (⋂ k, {p | p.2 = k + 1 → p.1 (FreeGroup.of k) = false}))))) := by
    ext p
    simp only [mem_range, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨G, rfl⟩
      refine ⟨?_, fun u v hu hv => ?_, fun u hu => ?_, fun u v hu => ?_, fun k hk => ?_,
        fun k hk => ?_⟩
      · exact code_fst.2 (one_mem _)
      · exact code_fst.2 (mul_mem (code_fst.1 hu) (code_fst.1 hv))
      · exact code_fst.2 (inv_mem (code_fst.1 hu))
      · exact code_fst.2 (G.normal.conj_mem _ (code_fst.1 hu) _)
      · exact code_fst.2 (mem_withGenerators_iff.2 le_rfl k hk)
      · by_contra h
        rw [Bool.not_eq_false, code_fst] at h
        have : G ∈ withGenerators k := by
          intro l hl
          rcases Nat.eq_or_lt_of_le hl with rfl | hl
          · exact h
          · exact mem_withGenerators_iff.2 (le_refl _) l (by change G.rank ≤ l; grind [code])
        rw [mem_withGenerators_iff] at this
        grind [code]
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      let G : MarkedGroup :=
        { ker :=
            { carrier := {w | p.1 w = true}
              mul_mem' := fun hu hv => h2 _ _ hu hv
              one_mem' := h1
              inv_mem' := fun hu => h3 _ hu }
          normal := ⟨fun u hu v => h4 u v hu⟩
          almost_all := ⟨p.2, fun k hk => h5 k hk⟩ }
      have hG : ∀ w, w ∈ G.ker ↔ p.1 w = true := fun w => Iff.rfl
      refine ⟨G, Prod.ext (funext fun w => ?_) ?_⟩
      · rw [Bool.eq_iff_iff, code_fst, hG]
      · change G.rank = p.2
        refine le_antisymm (mem_withGenerators_iff.1 fun k hk => h5 k hk) ?_
        by_contra h
        rw [not_le] at h
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
        have h7 : FreeGroup.of (p.2 - 1) ∈ G.ker :=
          mem_withGenerators_iff.2 (le_refl G.rank) _ (by omega)
        rw [hG, h6 (p.2 - 1) (by omega)] at h7
        exact Bool.false_ne_true h7
  have c : ∀ w, Continuous fun p : (FreeGroup ℕ → Bool) × ℕ => p.1 w := fun w =>
    (continuous_apply w).comp continuous_fst
  rw [key]
  refine .inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ ?_))))
  · exact (isClosed_discrete {true}).preimage (c 1)
  · refine isClosed_iInter fun u => isClosed_iInter fun v => ?_
    exact (isClosed_discrete {q : Bool × Bool × Bool | q.1 = true → q.2.1 = true →
      q.2.2 = true}).preimage ((c u).prodMk ((c v).prodMk (c (u * v))))
  · refine isClosed_iInter fun u => ?_
    exact (isClosed_discrete {q : Bool × Bool | q.1 = true → q.2 = true}).preimage
      ((c u).prodMk (c u⁻¹))
  · refine isClosed_iInter fun u => isClosed_iInter fun v => ?_
    exact (isClosed_discrete {q : Bool × Bool | q.1 = true → q.2 = true}).preimage
      ((c u).prodMk (c (v * u * v⁻¹)))
  · refine isClosed_iInter fun k => ?_
    exact (isClosed_discrete {q : ℕ × Bool | q.1 ≤ k → q.2 = true}).preimage
      (continuous_snd.prodMk (c (FreeGroup.of k)))
  · refine isClosed_iInter fun k => ?_
    exact (isClosed_discrete {q : ℕ × Bool | q.1 = k + 1 → q.2 = false}).preimage
      (continuous_snd.prodMk (c (FreeGroup.of k)))

theorem isClosedEmbedding_code : IsClosedEmbedding code :=
  ⟨⟨isInducing_code, code_injective⟩, isClosed_range_code⟩

/-- The finitely generated marked groups form a Polish space. -/
instance polishSpace : PolishSpace MarkedGroup :=
  have : PolishSpace ((FreeGroup ℕ → Bool) × ℕ) := { }
  isClosedEmbedding_code.polishSpace

/-- The space of the groups with at most `m` marked generators is compact. -/
theorem isCompact_withGenerators (m : ℕ) : IsCompact (withGenerators m) := by
  have h : withGenerators m = code ⁻¹' (univ ×ˢ Iic m) := by
    ext G
    simp only [mem_withGenerators_iff, mem_preimage, mem_prod, mem_univ, true_and, mem_Iic]
    rfl
  rw [h]
  exact isClosedEmbedding_code.isCompact_preimage (isCompact_univ.prod (finite_Iic m).isCompact)

/-- A map into the space of marked groups is a Borel map if and only if for every word the set of
the points where the word is trivial is a Borel set. -/
theorem measurable_iff {X : Type*} [MeasurableSpace X] {f : X → MarkedGroup} :
    Measurable f ↔ ∀ w, MeasurableSet {x | w ∈ (f x).ker} := by
  constructor
  · exact fun h w => h (isOpen_mem w).measurableSet
  · intro h
    change @Measurable X MarkedGroup _ (borel MarkedGroup) f
    rw [borel_eq_generateFrom_of_subbasis rfl]
    refine measurable_generateFrom ?_
    rintro s ((⟨w, rfl⟩ | ⟨w, rfl⟩) | ⟨m, rfl⟩)
    · exact h w
    · exact (h w).compl
    · have : f ⁻¹' withGenerators m = ⋂ k ≥ m, {x | FreeGroup.of k ∈ (f x).ker} := by
        ext x; simp [withGenerators]
      rw [this]
      exact .iInter fun k => .iInter fun _ => h _

/-- A map into the space of the groups with at most `m` marked generators is continuous if for every
word the set of the points where the word is trivial is open and closed. -/
theorem continuous_of_isClopen {X : Type*} [TopologicalSpace X] {f : X → MarkedGroup} {m : ℕ}
    (hm : ∀ x, f x ∈ withGenerators m) (h : ∀ w, IsClopen {x | w ∈ (f x).ker}) : Continuous f := by
  refine continuous_generateFrom_iff.2 ?_
  rintro s ((⟨w, rfl⟩ | ⟨w, rfl⟩) | ⟨n, rfl⟩)
  · exact (h w).2
  · exact (h w).compl.2
  · have : f ⁻¹' withGenerators n = ⋂ k ∈ Ico n m, {x | FreeGroup.of k ∈ (f x).ker} := by
      ext x
      simp only [withGenerators, mem_preimage, mem_ofPred_eq, mem_iInter, mem_Ico]
      refine ⟨fun hx k hk => hx k hk.1, fun hx k hk => ?_⟩
      rcases lt_or_ge k m with hkm | hkm
      · exact hx k ⟨hk, hkm⟩
      · exact hm x k hkm
    rw [this]
    exact (finite_Ico n m).isOpen_biInter fun k _ => (h _).2

end MarkedGroup

end P0017
