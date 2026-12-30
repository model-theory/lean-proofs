module

public import Formalized.P0038.Group.Round

/-!
# The sequence of pairs

This file prepares the construction of the homogeneous pair as the union of a sequence of pairs.

* `P0038.exists_mulEquiv_of_relations`: an automorphism of a group from an increasing sequence of
  partial isomorphisms.
* `P0038.Stage`: a good pair for a countable group with a sequence of partial isomorphisms that
  contains, for every finite set `A` and all `x` and `y` outside of the closure of `A`, a partial
  isomorphism that is the identity on the closure of `A` and maps `x` to `y`.
* `P0038.Stage.exists_next`: the next pair of the sequence.
* `P0038.exists_stages`: the sequence.
* `P0038.isIndependentOver_range_seq`: a sequence whose members are not in
  the closure of the earlier members is independent.
-/

@[expose] public section

namespace P0038

/-- **The union of a sequence of partial isomorphisms.** Let `Γ 0, Γ 1, …` be subgroups of `G × G`
that are graphs of injective partial maps, such that the inverse of the partial map `Γ j` is
contained in `Γ (j + 1)`, and every element of `G` is in the range of all but finitely many of these
partial maps. Then `Γ 0` extends to an automorphism of `G`. -/
theorem exists_mulEquiv_of_relations {G : Type*} [Group G] (Γ : ℕ → Subgroup (G × G))
    (hinv : ∀ j u v, (u, v) ∈ Γ j → (v, u) ∈ Γ (j + 1))
    (hfun : ∀ j u v v', (u, v) ∈ Γ j → (u, v') ∈ Γ j → v = v')
    (hinj : ∀ j u u' v, (u, v) ∈ Γ j → (u', v) ∈ Γ j → u = u')
    (hrange : ∀ v, ∃ m, ∀ j, m ≤ j → ∃ u, (u, v) ∈ Γ j) :
    ∃ σ : G ≃* G, ∀ u v, (u, v) ∈ Γ 0 → σ u = v := by
  have hmono : Monotone fun j => Γ (2 * j) := monotone_nat_of_le_succ fun j x hx =>
    hinv (2 * j + 1) x.2 x.1 (hinv (2 * j) x.1 x.2 hx)
  have hdom : ∀ u, ∃ v j, (u, v) ∈ Γ (2 * j) := fun u => by
    obtain ⟨m, hm⟩ := hrange u
    obtain ⟨v, hv⟩ := hm (2 * m + 1) (by omega)
    exact ⟨v, m + 1, hinv (2 * m + 1) v u hv⟩
  choose σ j hσ using hdom
  have h : ∀ {i u v}, (u, v) ∈ Γ (2 * i) → σ u = v := fun {i u v} huv =>
    hfun (2 * max (j u) i) u _ _ (hmono (le_max_left _ _) (hσ u)) (hmono (le_max_right _ _) huv)
  let τ : G →* G := MonoidHom.mk' σ fun u v => h (i := max (j u) (j v)) <|
    mul_mem (hmono (le_max_left _ _) (hσ u)) (hmono (le_max_right _ _) (hσ v))
  refine ⟨MulEquiv.ofBijective τ ⟨fun u u' huu => ?_, fun v => ?_⟩, fun u v huv => h (i := 0) huv⟩
  · have h1 := hmono (le_max_right (j u) (j u')) (hσ u')
    rw [show σ u' = σ u from huu.symm] at h1
    exact hinj _ _ _ _ (hmono (le_max_left (j u) (j u')) (hσ u)) h1
  · obtain ⟨m, hm⟩ := hrange v
    obtain ⟨u, hu⟩ := hm (2 * m) (by omega)
    exact ⟨u, h hu⟩

/-- A sequence whose members are not in the closure of the earlier members is independent. -/
theorem isIndependentOver_range_seq {X : Type*} {cl : ClosureOperator (Set X)}
    (hcl : cl.IsPregeometry) {u : ℕ → X} (hu : ∀ n, u n ∉ cl (u '' Set.Iio n)) :
    cl.IsIndependentOver ∅ (Set.range u) := by
  have h : ∀ n, cl.IsIndependentOver ∅ (u '' Set.Iio n) := fun n => by
    induction n with
    | zero => simpa using cl.isIndependentOver_empty ∅
    | succ n ih =>
      have h1 : u '' Set.Iio (n + 1) = insert (u n) (u '' Set.Iio n) := by
        rw [← Set.image_insert_eq]
        congr 1
        ext m
        simp
      rw [h1]
      exact ih.insert hcl.hasSteinitzExchange (by simpa using hu n)
  refine hcl.isFinitary.isIndependentOver_iff_finite.2 fun I hI hfin => ?_
  choose! g hg using fun x (hx : x ∈ I) => hI hx
  obtain ⟨n, hn⟩ := (hfin.image g).bddAbove
  exact (h (n + 1)).mono fun x hx => ⟨g x, Nat.lt_succ_of_le (hn ⟨x, hx, rfl⟩), hg x hx⟩

namespace Pair

variable {G : Type} [Group G] {P : Pair G}

/-- The sequence `φ` of partial isomorphisms contains for every finite set `A` and all `x` and `y`
outside of the closure of `A` a partial isomorphism that is the identity on the closure of `A` and
maps `x` to `y`. -/
def IsFull (P : Pair G) (φ : ℕ → P.PartialIso) : Prop :=
  ∀ A : Set G, A.Finite → ∀ x y, x ∉ P.cl A → y ∉ P.cl A →
    ∃ n, (∀ g ∈ P.cl A, ∃ t, (φ n).a t = g ∧ (φ n).b t = g) ∧ ∃ t, (φ n).a t = x ∧ (φ n).b t = y

/-- Every sequence of partial isomorphisms of a good pair for a countable group is part of a full
sequence. -/
theorem exists_isFull [Countable G] (hP : P.frame.Good) (ψ : ℕ → P.PartialIso) :
    ∃ φ : ℕ → P.PartialIso, P.IsFull φ ∧ ∀ k, ∃ n, φ n = ψ k := by
  choose χ hχ hχ' using fun a : {a : Finset G × G × G // a.2.1 ∉ P.cl a.1 ∧ a.2.2 ∉ P.cl a.1} =>
    exists_partialIso hP (a.1.1 : Set G) a.2.1 a.2.2
  obtain ⟨e, he⟩ := exists_surjective_nat
    (ℕ ⊕ {a : Finset G × G × G // a.2.1 ∉ P.cl a.1 ∧ a.2.2 ∉ P.cl a.1})
  refine ⟨fun n => Sum.elim ψ χ (e n), fun A hA x y hx hy => ?_, fun k => ?_⟩
  · lift A to Finset G using hA
    obtain ⟨n, hn⟩ := he (.inr ⟨(A, x, y), hx, hy⟩)
    refine ⟨n, ?_⟩
    beta_reduce
    rw [hn]
    exact ⟨hχ ⟨(A, x, y), hx, hy⟩, hχ' ⟨(A, x, y), hx, hy⟩⟩
  · obtain ⟨n, hn⟩ := he (.inl k)
    exact ⟨n, congrArg (Sum.elim ψ χ) hn⟩

end Pair

/-- A good pair for a countable group with a full sequence of partial isomorphisms. -/
structure Stage where
  /-- the group -/
  G : Type
  [grp : Group G]
  [countable : Countable G]
  /-- the pair -/
  P : Pair G
  good : P.frame.Good
  /-- the partial isomorphisms -/
  φ : ℕ → P.PartialIso
  isFull : P.IsFull φ

attribute [instance] Stage.grp Stage.countable

theorem exists_stage : Nonempty Stage := by
  have : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  obtain ⟨P, hP⟩ := exists_cyclic_pair
  obtain ⟨φ, hφ, -⟩ := Pair.exists_isFull hP fun _ =>
    (Pair.StrongEmb.refl P).inverseExtension (Pair.StrongEmb.refl P)
  exact ⟨⟨_, P, hP, φ, hφ⟩⟩

/-- **The next pair.** The partial isomorphisms `a t ↦ b t` of the first pair extend to strong
embeddings `f k`, and the inverse maps `f k x ↦ i x` of these strong embeddings are among the
partial isomorphisms of the next pair. -/
theorem Stage.exists_next (S : Stage) :
    ∃ (S' : Stage) (i : S.P.StrongEmb S'.P) (f : ℕ → S.P.StrongEmb S'.P) (r : ℕ → ℕ),
      (∀ k t, (f k).i ((S.φ k).a t) = i.i ((S.φ k).b t)) ∧
        (∀ k, S'.φ (r k) = (f k).inverseExtension i) ∧ ∃ t, t ∉ S'.P.cl (Set.range i.i) := by
  obtain ⟨K, _, _, Q, i, f, hQ, hf, ht⟩ := Pair.exists_round S.good S.φ
  obtain ⟨φ, hφ, hr⟩ := Pair.exists_isFull hQ fun k => (f k).inverseExtension i
  choose r hr using hr
  exact ⟨⟨K, Q, hQ, φ, hφ⟩, i, f, r, hf, hr, ht⟩

/-- **The sequence of pairs.** -/
theorem exists_stages :
    ∃ (S : ℕ → Stage) (i : ∀ n, (S n).P.StrongEmb (S (n + 1)).P)
      (f : ∀ n, ℕ → (S n).P.StrongEmb (S (n + 1)).P) (r : ℕ → ℕ → ℕ),
      (∀ n k t, (f n k).i (((S n).φ k).a t) = (i n).i (((S n).φ k).b t)) ∧
        (∀ n k, (S (n + 1)).φ (r n k) = (f n k).inverseExtension (i n)) ∧
          ∀ n, ∃ t, t ∉ (S (n + 1)).P.cl (Set.range (i n).i) := by
  obtain ⟨S₀⟩ := exists_stage
  choose next i f r hf hr ht using Stage.exists_next
  exact ⟨Nat.rec S₀ fun _ => next, fun n => i _, fun n => f _, fun n => r _, fun n => hf _,
    fun n => hr _, fun n => ht _⟩

end P0038
