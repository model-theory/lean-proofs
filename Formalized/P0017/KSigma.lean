module

public import Formalized.P0017.Space
public import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Data.Set.Finite.List

/-!
# Quasi-isometry is a `K_σ` relation

The set of the pairs of marked groups that are quasi-isometric is a countable union of compact sets
(S. Thomas, *On the complexity of the quasi-isometry and virtual isomorphism problems for finitely
generated groups*, Groups Geom. Dyn. 2 (2008), Theorem 3.2). For natural numbers `m` and `K` we take
the pairs of groups with at most `m` marked generators that have a quasi-isometry with the
constant `K`. This set is a projection of a closed set of triples `(G, H, f)`, where `f` is a map of
words with `|f u| ≤ K |u| + K`, and by Tychonoff's theorem the triples form a compact set.

## Main result

* `P0017.isSigmaCompact_quasiIsometric`.
-/

@[expose] public section

open Set Topology

namespace P0017

open MarkedGroup

/-- The words of length at most `r` in the first `m` letters. -/
def words (m r : ℕ) : Set (FreeGroup ℕ) :=
  (fun L : List (Fin m × Bool) => FreeGroup.mk (L.map fun p => ((p.1 : ℕ), p.2))) ''
    {L | L.length ≤ r}

theorem finite_words (m r : ℕ) : (words m r).Finite :=
  (List.finite_length_le (Fin m × Bool) r).image _

theorem norm_le_of_mem_words {m r : ℕ} {w : FreeGroup ℕ} (h : w ∈ words m r) : w.norm ≤ r := by
  obtain ⟨L, hL, rfl⟩ := h
  refine FreeGroup.norm_mk_le.trans ?_
  simpa using hL

theorem words_mono (m : ℕ) {r s : ℕ} (h : r ≤ s) : words m r ⊆ words m s :=
  image_mono fun _ hL => le_trans hL h

/-- In a group with at most `m` marked generators the other letters are not needed. -/
theorem exists_mem_words {m : ℕ} {G : MarkedGroup} (hG : G ∈ withGenerators m)
    (w : FreeGroup ℕ) : ∃ v ∈ words m w.norm, (v : FreeGroup ℕ ⧸ G.ker) = w := by
  have key : ∀ L : List (ℕ × Bool), ∃ L' : List (Fin m × Bool), L'.length ≤ L.length ∧
      ((FreeGroup.mk (L'.map fun p => ((p.1 : ℕ), p.2)) : FreeGroup ℕ) : FreeGroup ℕ ⧸ G.ker) =
        (FreeGroup.mk L : FreeGroup ℕ) := by
    intro L
    induction L with
    | nil => exact ⟨[], le_rfl, rfl⟩
    | cons p L ih =>
      obtain ⟨L', h1, h2⟩ := ih
      obtain ⟨k, b⟩ := p
      have e : ∀ (q : ℕ × Bool) (L : List (ℕ × Bool)),
          FreeGroup.mk (q :: L) = FreeGroup.mk [q] * FreeGroup.mk L := fun q L => by
        rw [FreeGroup.mul_mk]; rfl
      by_cases hk : k < m
      · refine ⟨(⟨k, hk⟩, b) :: L', by simpa using h1, ?_⟩
        rw [List.map_cons, e (k, b) L, e, QuotientGroup.mk_mul, QuotientGroup.mk_mul, h2]
      · refine ⟨L', h1.trans (by simp), ?_⟩
        have h3 : (FreeGroup.mk [(k, b)] : FreeGroup ℕ) ∈ G.ker := by
          have h4 := hG k (not_lt.1 hk)
          cases b
          · exact G.ker.inv_mem h4
          · exact h4
        rw [e (k, b) L, QuotientGroup.mk_mul, h2, (QuotientGroup.eq_one_iff _).2 h3, one_mul]
  obtain ⟨L', h1, h2⟩ := key w.toWord
  rw [FreeGroup.mk_toWord] at h2
  exact ⟨_, ⟨L', h1, rfl⟩, h2⟩

theorem wordLength_le_iff_words {m : ℕ} {G : MarkedGroup} (hG : G ∈ withGenerators m)
    (g : FreeGroup ℕ) (n : ℕ) :
    wordLength G.ker (g : FreeGroup ℕ ⧸ G.ker) ≤ n ↔ ∃ v ∈ words m n, v⁻¹ * g ∈ G.ker := by
  rw [wordLength_le_iff]
  constructor
  · rintro ⟨w, h1, h2⟩
    obtain ⟨v, hv, h3⟩ := exists_mem_words hG w
    exact ⟨v, words_mono m h2 hv, QuotientGroup.eq.1 (h3.trans h1)⟩
  · rintro ⟨v, hv, h⟩
    exact ⟨v, QuotientGroup.eq.2 h, norm_le_of_mem_words hv⟩

/-- On the groups with at most `m` marked generators the length of an element is continuous. -/
theorem continuousOn_wordLength (m : ℕ) (g : FreeGroup ℕ) :
    ContinuousOn (fun G : MarkedGroup => wordLength G.ker (g : FreeGroup ℕ ⧸ G.ker))
      (withGenerators m) := by
  have h : ∀ n, IsClopen {G : MarkedGroup | ∃ v ∈ words m n, v⁻¹ * g ∈ G.ker} := by
    intro n
    have : {G : MarkedGroup | ∃ v ∈ words m n, v⁻¹ * g ∈ G.ker} =
        ⋃ v ∈ words m n, {G : MarkedGroup | v⁻¹ * g ∈ G.ker} := by
      ext G; simp
    rw [this]
    exact (finite_words m n).isClopen_biUnion fun v _ => isClopen_mem _
  intro G hG
  rw [ContinuousWithinAt, nhds_discrete, Filter.tendsto_pure]
  set n := wordLength G.ker (g : FreeGroup ℕ ⧸ G.ker) with hn
  have h1 : ∀ᶠ H in 𝓝[withGenerators m] G, ∃ v ∈ words m n, v⁻¹ * g ∈ H.ker :=
    mem_nhdsWithin_of_mem_nhds
      ((h n).2.mem_nhds ((wordLength_le_iff_words hG g n).1 hn.ge))
  have h2 : ∀ᶠ H in 𝓝[withGenerators m] G, ∀ k ∈ Iio n,
      ¬ ∃ v ∈ words m k, v⁻¹ * g ∈ H.ker := by
    refine (Filter.eventually_all_finite (finite_Iio n)).2 fun k hk => ?_
    refine mem_nhdsWithin_of_mem_nhds ((h k).compl.2.mem_nhds ?_)
    exact fun h3 => (not_le.2 hk) ((wordLength_le_iff_words hG g k).2 h3)
  filter_upwards [h1, h2, self_mem_nhdsWithin] with H h1 h2 h3
  refine le_antisymm ((wordLength_le_iff_words h3 g n).2 h1) ?_
  by_contra hlt
  rw [not_le] at hlt
  exact h2 _ hlt ((wordLength_le_iff_words h3 g _).1 le_rfl)

/-- The length of the element of a marked group that a word represents. -/
noncomputable def len (G : MarkedGroup) (g : FreeGroup ℕ) : ℕ :=
  wordLength G.ker (g : FreeGroup ℕ ⧸ G.ker)

/-- The words carry the discrete topology. -/
local instance instTopologicalSpaceWords : TopologicalSpace (FreeGroup ℕ) := ⊥

local instance instDiscreteTopologyWords : DiscreteTopology (FreeGroup ℕ) := ⟨rfl⟩

/-- Two groups with at most `m` marked generators, and a map `f` of words such that `f u` is a word
of length at most `K |u| + K` in the first `m` letters. -/
def boundedTriples (m K : ℕ) : Set ((MarkedGroup × MarkedGroup) × (FreeGroup ℕ → FreeGroup ℕ)) :=
  (withGenerators m ×ˢ withGenerators m) ×ˢ univ.pi fun u => words m (K * u.norm + K)

theorem isCompact_boundedTriples (m K : ℕ) : IsCompact (boundedTriples m K) :=
  ((isCompact_withGenerators m).prod (isCompact_withGenerators m)).prod
    (isCompact_univ_pi fun _ => (finite_words m _).isCompact)

/-- The triples `(G, H, f)` in `boundedTriples m K` such that `f` is a quasi-isometry from `G` to
`H` with the constant `K`. -/
def triples (m K : ℕ) : Set ((MarkedGroup × MarkedGroup) × (FreeGroup ℕ → FreeGroup ℕ)) :=
  (⋂ u, ⋂ v, boundedTriples m K ∩
    {p | len p.1.2 (p.2 u * (p.2 v)⁻¹) ≤ K * len p.1.1 (u * v⁻¹) + K}) ∩
  ((⋂ u, ⋂ v, boundedTriples m K ∩
    {p | len p.1.1 (u * v⁻¹) ≤ K * len p.1.2 (p.2 u * (p.2 v)⁻¹) + K}) ∩
  ⋂ v, ⋃ u ∈ words m (K * (K + v.norm) + K), boundedTriples m K ∩
    {p | len p.1.2 (p.2 u * v⁻¹) ≤ K})

theorem continuousOn_len (m : ℕ) :
    ContinuousOn (fun q : MarkedGroup × FreeGroup ℕ => len q.1 q.2)
      (withGenerators m ×ˢ univ) := by
  refine continuousOn_prod_of_discrete_right.2 fun g => ?_
  have h : {G : MarkedGroup | (G, g) ∈ withGenerators m ×ˢ (univ : Set (FreeGroup ℕ))} =
      withGenerators m := by
    ext G; simp
  rw [h]
  exact continuousOn_wordLength m g

theorem isCompact_triples (m K : ℕ) : IsCompact (triples m K) := by
  have hB := (isCompact_boundedTriples m K).isClosed
  have h1 : ∀ g : FreeGroup ℕ, ContinuousOn
      (fun p : (MarkedGroup × MarkedGroup) × (FreeGroup ℕ → FreeGroup ℕ) => len p.1.1 g)
      (boundedTriples m K) := fun g =>
    (continuousOn_len m).comp
      (f := fun p : (MarkedGroup × MarkedGroup) × (FreeGroup ℕ → FreeGroup ℕ) => (p.1.1, g))
      ((continuous_fst.comp continuous_fst).prodMk continuous_const).continuousOn
      fun p hp => ⟨hp.1.1, trivial⟩
  have h2 : ∀ (F : (FreeGroup ℕ → FreeGroup ℕ) → FreeGroup ℕ), Continuous F → ContinuousOn
      (fun p : (MarkedGroup × MarkedGroup) × (FreeGroup ℕ → FreeGroup ℕ) => len p.1.2 (F p.2))
      (boundedTriples m K) := fun F hF =>
    (continuousOn_len m).comp
      (f := fun p : (MarkedGroup × MarkedGroup) × (FreeGroup ℕ → FreeGroup ℕ) => (p.1.2, F p.2))
      ((continuous_snd.comp continuous_fst).prodMk (hF.comp continuous_snd)).continuousOn
      fun p hp => ⟨hp.1.2, trivial⟩
  have h3 : ∀ u v : FreeGroup ℕ,
      Continuous fun f : FreeGroup ℕ → FreeGroup ℕ => f u * (f v)⁻¹ := fun u v =>
    (continuous_of_discreteTopology (f := fun q : FreeGroup ℕ × FreeGroup ℕ => q.1 * q.2⁻¹)).comp
      (f := fun f : FreeGroup ℕ → FreeGroup ℕ => (f u, f v))
      ((continuous_apply u).prodMk (continuous_apply v))
  have h4 : ∀ u v : FreeGroup ℕ,
      Continuous fun f : FreeGroup ℕ → FreeGroup ℕ => f u * v⁻¹ := fun u v =>
    (continuous_of_discreteTopology (f := fun q : FreeGroup ℕ => q * v⁻¹)).comp (continuous_apply u)
  refine (isCompact_boundedTriples m K).of_isClosed_subset ?_
    fun p hp => (mem_iInter.1 (mem_iInter.1 hp.1 1) 1).1
  refine .inter ?_ (.inter ?_ ?_)
  · refine isClosed_iInter fun u => isClosed_iInter fun v => ?_
    exact ((h2 _ (h3 u v)).prodMk (h1 (u * v⁻¹))).preimage_isClosed_of_isClosed hB
      (isClosed_discrete {q : ℕ × ℕ | q.1 ≤ K * q.2 + K})
  · refine isClosed_iInter fun u => isClosed_iInter fun v => ?_
    exact ((h1 (u * v⁻¹)).prodMk (h2 _ (h3 u v))).preimage_isClosed_of_isClosed hB
      (isClosed_discrete {q : ℕ × ℕ | q.1 ≤ K * q.2 + K})
  · refine isClosed_iInter fun v => (finite_words m _).isClosed_biUnion fun u _ => ?_
    exact (h2 _ (h4 u v)).preimage_isClosed_of_isClosed hB (isClosed_discrete (Iic K))

theorem quasiIsometric_iff_exists_triple (G H : MarkedGroup) :
    QuasiIsometric G.ker H.ker ↔ ∃ m K f, ((G, H), f) ∈ triples m K := by
  constructor
  · intro h
    obtain ⟨K, φ, h1, h2, h3⟩ := quasiIsometric_iff.1 h
    obtain ⟨m₁, hm₁⟩ := G.exists_mem_withGenerators
    obtain ⟨m₂, hm₂⟩ := H.exists_mem_withGenerators
    have hG : G ∈ withGenerators (max m₁ m₂) := withGenerators_mono (le_max_left _ _) hm₁
    have hH : H ∈ withGenerators (max m₁ m₂) := withGenerators_mono (le_max_right _ _) hm₂
    have e : ∀ u : FreeGroup ℕ, ∃ w ∈ words (max m₁ m₂) (K * u.norm + K),
        (w : FreeGroup ℕ ⧸ H.ker) = φ u * (φ 1)⁻¹ := by
      intro u
      have h4 : wordLength H.ker (φ u * (φ 1)⁻¹) ≤ K * u.norm + K := by
        refine (h1 _ _).trans ?_
        gcongr
        simpa using wordLength_mk_le G.ker u
      obtain ⟨w, hw, h5⟩ := (wordLength_le_iff H.ker).1 h4
      obtain ⟨v, hv, h6⟩ := exists_mem_words hH w
      exact ⟨v, words_mono _ h5 hv, h6.trans hw⟩
    choose f hf1 hf2 using e
    have hB : ((G, H), f) ∈ boundedTriples (max m₁ m₂) K := ⟨⟨hG, hH⟩, fun u _ => hf1 u⟩
    have e1 : ∀ u v, ((f u * (f v)⁻¹ : FreeGroup ℕ) : FreeGroup ℕ ⧸ H.ker) = φ u * (φ v)⁻¹ := by
      intro u v
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hf2, hf2]
      group
    refine ⟨max m₁ m₂, K, f, ?_, ?_, ?_⟩
    · refine mem_iInter.2 fun u => mem_iInter.2 fun v => ⟨hB, ?_⟩
      change wordLength H.ker _ ≤ K * wordLength G.ker _ + K
      rw [e1]
      exact h1 _ _
    · refine mem_iInter.2 fun u => mem_iInter.2 fun v => ⟨hB, ?_⟩
      change wordLength G.ker _ ≤ K * wordLength H.ker _ + K
      rw [e1, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      exact h2 _ _
    · refine mem_iInter.2 fun v => ?_
      obtain ⟨x, hx⟩ := h3 (v * φ 1)
      have h4 : wordLength H.ker (φ x * (φ 1)⁻¹) ≤ K + v.norm := by
        have h5 := wordLength_mul_le H.ker (φ x * (v * φ 1)⁻¹) v
        have h6 := wordLength_mk_le H.ker v
        have h7 : φ x * (v * φ 1)⁻¹ * (v : FreeGroup ℕ ⧸ H.ker) = φ x * (φ 1)⁻¹ := by group
        rw [h7] at h5
        omega
      have h8 : wordLength G.ker x ≤ K * (K + v.norm) + K := by
        have h9 := h2 x 1
        rw [inv_one, mul_one] at h9
        exact h9.trans (by gcongr)
      obtain ⟨w, hw, h10⟩ := (wordLength_le_iff G.ker).1 h8
      obtain ⟨u, hu, h11⟩ := exists_mem_words hG w
      refine mem_iUnion₂.2 ⟨u, words_mono _ h10 hu, hB, ?_⟩
      change wordLength H.ker _ ≤ K
      have h12 : ((f u * v⁻¹ : FreeGroup ℕ) : FreeGroup ℕ ⧸ H.ker) = φ x * (v * φ 1)⁻¹ := by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hf2, h11, hw]
        group
      rw [h12]
      exact hx
  · rintro ⟨m, K, f, h1, h2, h3⟩
    have h1 : ∀ u v, len H (f u * (f v)⁻¹) ≤ K * len G (u * v⁻¹) + K := fun u v =>
      (mem_iInter.1 (mem_iInter.1 h1 u) v).2
    have h2 : ∀ u v, len G (u * v⁻¹) ≤ K * len H (f u * (f v)⁻¹) + K := fun u v =>
      (mem_iInter.1 (mem_iInter.1 h2 u) v).2
    have h3 : ∀ v, ∃ u, len H (f u * v⁻¹) ≤ K := fun v => by
      obtain ⟨u, _, hu⟩ := mem_iUnion₂.1 (mem_iInter.1 h3 v)
      exact ⟨u, hu.2⟩
    have out : ∀ x : FreeGroup ℕ ⧸ G.ker, ((Quotient.out x : FreeGroup ℕ) : _ ⧸ G.ker) = x :=
      fun x => QuotientGroup.out_eq' x
    refine quasiIsometric_iff.2 ⟨K + K, fun x => (f (Quotient.out x) : FreeGroup ℕ),
      fun x y => ?_, fun x y => ?_, fun y => ?_⟩
    · have := h1 (Quotient.out x) (Quotient.out y)
      simp only [len, QuotientGroup.mk_mul, QuotientGroup.mk_inv, out] at this
      refine this.trans ?_
      gcongr <;> omega
    · have := h2 (Quotient.out x) (Quotient.out y)
      simp only [len, QuotientGroup.mk_mul, QuotientGroup.mk_inv, out] at this
      refine this.trans ?_
      gcongr <;> omega
    · obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨u, hu⟩ := h3 v
      refine ⟨u, ?_⟩
      have h4 := h1 (Quotient.out (u : FreeGroup ℕ ⧸ G.ker)) u
      have h5 : len G (Quotient.out (u : FreeGroup ℕ ⧸ G.ker) * u⁻¹) = 0 := by
        rw [len, QuotientGroup.mk_mul, QuotientGroup.mk_inv, out, mul_inv_cancel, wordLength_one]
      rw [h5] at h4
      have h6 := wordLength_mul_le H.ker
        ((f (Quotient.out (u : FreeGroup ℕ ⧸ G.ker)) * (f u)⁻¹ : FreeGroup ℕ) : _ ⧸ H.ker)
        ((f u * v⁻¹ : FreeGroup ℕ) : _ ⧸ H.ker)
      have h7 : ((f (Quotient.out (u : FreeGroup ℕ ⧸ G.ker)) * (f u)⁻¹ : FreeGroup ℕ) : _ ⧸ H.ker) *
          ((f u * v⁻¹ : FreeGroup ℕ) : _ ⧸ H.ker) =
            (f (Quotient.out (u : FreeGroup ℕ ⧸ G.ker)) : _ ⧸ H.ker) *
              (v : FreeGroup ℕ ⧸ H.ker)⁻¹ := by
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        group
      rw [h7] at h6
      have h8 : wordLength H.ker
          ((f (Quotient.out (u : FreeGroup ℕ ⧸ G.ker)) * (f u)⁻¹ : FreeGroup ℕ) : _ ⧸ H.ker) ≤
            K * 0 + K := h4
      have h9 : wordLength H.ker ((f u * v⁻¹ : FreeGroup ℕ) : _ ⧸ H.ker) ≤ K := hu
      exact h6.trans (by omega)

/-- **Quasi-isometry of finitely generated groups is a `K_σ` relation.** -/
theorem isSigmaCompact_quasiIsometric :
    IsSigmaCompact {p : MarkedGroup × MarkedGroup | QuasiIsometric p.1.ker p.2.ker} := by
  have h : {p : MarkedGroup × MarkedGroup | QuasiIsometric p.1.ker p.2.ker} =
      ⋃ q : ℕ × ℕ, Prod.fst '' triples q.1 q.2 := by
    ext ⟨G, H⟩
    rw [mem_iUnion]
    change QuasiIsometric G.ker H.ker ↔ _
    rw [quasiIsometric_iff_exists_triple]
    constructor
    · rintro ⟨m, K, f, h⟩
      exact ⟨(m, K), _, h, rfl⟩
    · rintro ⟨⟨m, K⟩, ⟨_, f⟩, h, rfl⟩
      exact ⟨m, K, f, h⟩
  rw [h]
  exact isSigmaCompact_iUnion_of_isCompact _ fun q =>
    (isCompact_triples q.1 q.2).image continuous_fst

end P0017
