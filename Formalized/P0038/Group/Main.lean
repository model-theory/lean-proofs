module

public import Formalized.P0038.Defs
public import Formalized.P0038.Group.Stages

/-!
# A nonabelian group with a homogeneous pregeometry

This file constructs a countable group that is not abelian and that has a homogeneous pregeometry in
the sense of `P0038.IsHomogeneousPregeometry`. The group is the union of a sequence of good pairs.
In every step the partial isomorphisms of the last pair are extended, and an element is added that
is independent of the last group.

* `P0038.exists_homogeneous_pair`: the pair.
* `P0038.exists_isHomogeneousPregeometry`: the group with its pregeometry.
-/

@[expose] public section

namespace P0038

namespace Pair

variable {G H : Type} [Group G] [Group H]

/-- The graph of a partial isomorphism, as a subgroup of `H × H` for a group `H` that contains the
group of the pair. -/
def PartialIso.graph {P : Pair G} (φ : P.PartialIso) (s : G →* H) : Subgroup (H × H) :=
  ((s.comp φ.a).prod (s.comp φ.b)).range

theorem PartialIso.mem_graph {P : Pair G} {φ : P.PartialIso} {s : G →* H} {u v : H} :
    (u, v) ∈ φ.graph s ↔ ∃ t, s (φ.a t) = u ∧ s (φ.b t) = v :=
  ⟨fun ⟨t, ht⟩ => ⟨t, congrArg Prod.fst ht, congrArg Prod.snd ht⟩,
    fun ⟨t, h₁, h₂⟩ => ⟨t, Prod.ext h₁ h₂⟩⟩

end Pair

/-- There is a good pair for a countable group that is not abelian, such that the closure operator
of the pair has an infinite independent set and is homogeneous: for every finite set `A` and all `x`
and `y` outside of the closure of `A` some automorphism of the group fixes `A` pointwise and maps
`x` to `y`. -/
theorem exists_homogeneous_pair :
    ∃ (G : Type) (_ : Group G) (P : Pair G), Countable G ∧ P.frame.Good ∧
      (∃ I : Set G, I.Infinite ∧ P.cl.IsIndependentOver ∅ I) ∧
      (∀ A : Set G, A.Finite → ∀ x y : G, x ∉ P.cl A → y ∉ P.cl A →
        ∃ σ : G ≃* G, (∀ a ∈ A, σ a = a) ∧ σ x = y) ∧ ∃ a b : G, a * b ≠ b * a := by
  obtain ⟨S, i, f, r, hf, hr, ht⟩ := exists_stages
  choose t ht using ht
  obtain ⟨G, _, P, s, hP, hs, hG⟩ := exists_union_pair (Gn := fun n => (S n).G)
    (fun n => (S n).P) (fun n => (S n).good) i
  have hfaith := hP.faithful .refl
  have hmono : Monotone fun n => Set.range (s n).i := monotone_nat_of_le_succ fun n => by
    rintro _ ⟨x, rfl⟩
    exact ⟨(i n).i x, hs n x⟩
  -- the independent sequence
  let u : ℕ → G := fun n => (s (n + 1)).i (t n)
  have hu : ∀ n, u n ∉ P.cl (Set.range (s n).i) := fun n h => ht n <|
    ((s (n + 1)).mem_cl_iff hfaith).1 (by
      rwa [← Set.range_comp, show (s (n + 1)).i ∘ (i n).i = (s n).i from funext (hs n)])
  have hu' : ∀ n, u n ∉ P.cl (u '' Set.Iio n) := fun n h => hu n (P.cl.monotone (by
    rintro _ ⟨m, hm, rfl⟩
    exact hmono (Nat.succ_le_of_lt hm) ⟨t m, rfl⟩) h)
  have huinj : Function.Injective u := Function.Injective.of_lt_imp_ne fun m n hmn h =>
    hu' n (P.cl.le_closure _ ⟨m, hmn, h⟩)
  refine ⟨G, inferInstance, P, ?_, hP, ⟨Set.range u, Set.infinite_range_of_injective huinj,
    isIndependentOver_range_seq P.isPregeometry_cl hu'⟩, fun A hA x y hx hy => ?_, u 0, u 1, ?_⟩
  · exact Function.Surjective.countable (f := fun x : Σ n, (S n).G => (s x.1).i x.2)
      fun x => have ⟨n, y, h⟩ := hG x; ⟨⟨n, y⟩, h⟩
  · obtain ⟨n, hn⟩ : ∃ n, insert x (insert y A) ⊆ Set.range (s n).i := by
      choose m z hz using hG
      obtain ⟨n, hn⟩ := (((hA.insert y).insert x).image m).bddAbove
      exact ⟨n, fun g hg => hmono (hn ⟨g, hg, rfl⟩) ⟨z g, hz g⟩⟩
    obtain ⟨x₀, rfl⟩ := hn (Or.inl rfl)
    obtain ⟨y₀, rfl⟩ := hn (Or.inr (Or.inl rfl))
    have hA₀ : (s n).i '' ((s n).i ⁻¹' A) = A :=
      Set.image_preimage_eq_of_subset fun g hg => hn (Or.inr (Or.inr hg))
    rw [← hA₀, (s n).mem_cl_iff hfaith] at hx hy
    obtain ⟨k₀, hk₁, t₀, htx, hty⟩ := (S n).isFull _ (hA.preimage (s n).injective.injOn) _ _ hx hy
    -- the partial isomorphisms: every one is the inverse of an extension of the last one
    let k : ℕ → ℕ := Nat.rec k₀ fun j => r (n + j)
    have hstep : ∀ j x, ((s (n + j + 1)).i ((f (n + j) (k j)).i x), (s (n + j)).i x) ∈
        ((S (n + (j + 1))).φ (k (j + 1))).graph (s (n + (j + 1))).i := fun j x => by
      change _ ∈ ((S (n + j + 1)).φ (r (n + j) (k j))).graph (s (n + j + 1)).i
      rw [hr]
      exact Pair.PartialIso.mem_graph.2 ⟨x, rfl, hs _ x⟩
    obtain ⟨σ, hσ⟩ : ∃ σ : G ≃* G, ∀ u v, (u, v) ∈ ((S n).φ k₀).graph (s n).i → σ u = v := by
      refine exists_mulEquiv_of_relations (fun j => ((S (n + j)).φ (k j)).graph (s (n + j)).i)
        (fun j u v huv => ?_) (fun j u v v' h h' => ?_) (fun j u u' v h h' => ?_) fun v => ?_
      · obtain ⟨t, rfl, rfl⟩ := Pair.PartialIso.mem_graph.1 huv
        have h := hstep j (((S (n + j)).φ (k j)).a t)
        rwa [hf, hs] at h
      · obtain ⟨t, rfl, rfl⟩ := Pair.PartialIso.mem_graph.1 h
        obtain ⟨t', h₁, rfl⟩ := Pair.PartialIso.mem_graph.1 h'
        rw [((S (n + j)).φ (k j)).injective_a ((s (n + j)).injective h₁)]
      · obtain ⟨t, rfl, rfl⟩ := Pair.PartialIso.mem_graph.1 h
        obtain ⟨t', rfl, h₁⟩ := Pair.PartialIso.mem_graph.1 h'
        rw [((S (n + j)).φ (k j)).injective_b ((s (n + j)).injective h₁)]
      · obtain ⟨m, z, rfl⟩ := hG v
        refine ⟨m + 1, fun j hj => ?_⟩
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
        obtain ⟨z', hz'⟩ := hmono (show m ≤ n + (j + m) by omega) ⟨z, rfl⟩
        exact ⟨_, hz' ▸ hstep (j + m) z'⟩
    refine ⟨σ, fun a ha => ?_, hσ _ _ (Pair.PartialIso.mem_graph.2
      ⟨t₀, congrArg (s n).i htx, congrArg (s n).i hty⟩)⟩
    obtain ⟨a, rfl⟩ := hn (Or.inr (Or.inr ha))
    obtain ⟨t, h₁, h₂⟩ := hk₁ a ((S n).P.cl.le_closure _ ha)
    exact hσ _ _ (Pair.PartialIso.mem_graph.2 ⟨t, congrArg (s n).i h₁, congrArg (s n).i h₂⟩)
  · have h1 : u 0 ≠ 1 := fun h =>
      hu 0 (P.cl.le_closure (Set.range (s 0).i) ⟨1, (map_one _).trans h.symm⟩)
    have h2 : u 1 ∉ P.cl {u 0} := fun h => hu' 1 (P.cl.monotone
      (Set.singleton_subset_iff.2 (Set.mem_image_of_mem u (Set.mem_Iio.2 Nat.zero_lt_one))) h)
    have h3 := Pair.conj_notMem_cl hfaith (P.cl.le_closure {u 0} rfl) h1 h2
    refine fun h => h3 ?_
    rw [← h, mul_inv_cancel_right]
    exact P.cl.le_closure {u 0} rfl

/-- **A nonabelian group with a homogeneous pregeometry.** There are a group that is not abelian
and a closure operator on this group that is a pregeometry of infinite dimension, such that for
every finite set `A` and all `x` and `y` outside of the closure of `A` some automorphism of the
group fixes `A` pointwise and maps `x` to `y`. -/
theorem exists_isHomogeneousPregeometry :
    ∃ (G : Type) (_ : Group G) (cl : ClosureOperator (Set G)),
      IsHomogeneousPregeometry G cl ∧ ∃ a b : G, a * b ≠ b * a :=
  have ⟨G, hG, P, _, _, hI, hσ, hab⟩ := exists_homogeneous_pair
  ⟨G, hG, P.cl, ⟨P.isPregeometry_cl, hI, hσ⟩, hab⟩

end P0038
