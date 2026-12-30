module

public import Formalized.P0038.Amalgam.Cyclic
public import Formalized.P0038.Amalgam.Step
public import Formalized.P0038.Amalgam.Union
public import Formalized.P0038.Group.Type

/-!
# Extension of partial isomorphisms

* `P0038.Pair.exists_extension`: two good pairs that have a common tower-strong subgroup with
  equivalent restrictions have strong embeddings in a third good pair that agree on this subgroup.
* `P0038.Pair.Extension`: a good pair for a countable group with a strong embedding of a given pair.
* `P0038.Pair.exists_round_aux`: the partial isomorphisms of a sequence are extended one after the
  other, and the result is the union of the sequence of pairs.
* `P0038.Pair.exists_notMem_cl_range`: the amalgamated product with the infinite cyclic group over
  the trivial group contains an element that is not in the closure of the given group.
* `P0038.Pair.exists_round`: for a sequence of partial isomorphisms of a good pair there is a strong
  embedding `i` in a good pair such that every partial isomorphism `a t ↦ b t` extends to a strong
  embedding `f` with `f (a t) = i (b t)`. The larger group contains an element that is not in the
  closure of the image of `i`.
-/

@[expose] public section

namespace P0038.Pair

variable {G R T : Type} [Group G] [Group R] [Group T]

/-- **One extension.** -/
theorem exists_extension [Countable G] [Countable R] {P : Pair G} {P' : Pair R}
    (hP : P.frame.Good) (hP' : P'.frame.Good) {a : T →* G} {b : T →* R}
    (ha : Function.Injective a) (hb : Function.Injective b) (hsa : P.frame.TowerStrong a)
    (hsb : P'.frame.TowerStrong b) (E : (P.frame.res a).Equiv (P'.frame.res b)) :
    ∃ (K : Type) (_ : Group K) (_ : Countable K) (Q : Pair K) (i : P'.StrongEmb Q)
      (f : P.StrongEmb Q), Q.frame.Good ∧ ∀ t, f.i (a t) = i.i (b t) := by
  obtain ⟨K, _, ψ₁, ψ₂, hK⟩ := exists_isAmalgam ha hb
  obtain ⟨Q, e₁, e₂, hQ, h₁, h₂⟩ := exists_amalgam_pair hK ha hb hP hP' hsa hsb E
  refine ⟨K, inferInstance, hK.countable, Q, e₂, e₁, hQ, fun t => ?_⟩
  rw [h₁, h₂]
  exact DFunLike.congr_fun hK.comm t

/-- A good pair for a countable group with a strong embedding of the pair `P`. -/
structure Extension (P : Pair G) where
  /-- the group -/
  R : Type
  [grp : Group R]
  [countable : Countable R]
  /-- the pair -/
  pair : Pair R
  good : pair.frame.Good
  /-- the embedding of `P` -/
  i : P.StrongEmb pair

attribute [instance] Extension.grp Extension.countable

/-- An extension of `P` can be enlarged such that a given partial isomorphism `a t ↦ b t` of `P`
extends to a strong embedding of `P`. -/
theorem Extension.exists_step [Countable G] {P : Pair G} (hP : P.frame.Good) (S : Extension P)
    (φ : P.PartialIso) : ∃ (S' : Extension P) (e : S.pair.StrongEmb S'.pair)
      (f : P.StrongEmb S'.pair), (∀ x, S'.i.i x = e.i (S.i.i x)) ∧
        ∀ t, f.i (φ.a t) = S'.i.i (φ.b t) := by
  obtain ⟨K, _, _, Q, e, f, hQ, h⟩ := exists_extension hP S.good φ.injective_a
    (b := S.i.i.comp φ.b) (S.i.injective.comp φ.injective_b) φ.towerStrong_a
    (S.i.towerStrong.comp S.good S.i.injective ((S.i.equiv.towerStrong_iff φ.b).1 φ.towerStrong_b))
    (φ.equiv.trans (S.i.equiv.res φ.b))
  exact ⟨⟨K, Q, hQ, e.comp S.i hQ⟩, e, f, fun _ => rfl, h⟩

/-- For a sequence of partial isomorphisms of a good pair there is a good pair with a strong
embedding `i` such that every partial isomorphism `a t ↦ b t` of the sequence extends to a strong
embedding `f` with `f (a t) = i (b t)`. -/
theorem exists_round_aux [Countable G] {P : Pair G} (hP : P.frame.Good) (φ : ℕ → P.PartialIso) :
    ∃ (S : Extension P) (f : ℕ → P.StrongEmb S.pair),
      ∀ k t, (f k).i ((φ k).a t) = S.i.i ((φ k).b t) := by
  choose next e f he hf using fun (k : ℕ) (S : Extension P) => S.exists_step hP (φ k)
  obtain ⟨S, e, f, he, hf⟩ : ∃ (S : ℕ → Extension P)
      (e : ∀ k, (S k).pair.StrongEmb (S (k + 1)).pair) (f : ∀ k, P.StrongEmb (S (k + 1)).pair),
        (∀ k x, (S (k + 1)).i.i x = (e k).i ((S k).i.i x)) ∧
          ∀ k t, (f k).i ((φ k).a t) = (S (k + 1)).i.i ((φ k).b t) :=
    ⟨Nat.rec ⟨G, P, hP, StrongEmb.refl P⟩ next, fun k => e k _, fun k => f k _, fun k => he k _,
      fun k => hf k _⟩
  obtain ⟨K, _, Q, s, hQ, hs, hK⟩ := exists_union_pair (Gn := fun k => (S k).R)
    (fun k => (S k).pair) (fun k => (S k).good) e
  have : Countable K := Function.Surjective.countable (f := fun x : Σ n, (S n).R => (s x.1).i x.2)
    fun x => have ⟨n, y, h⟩ := hK x; ⟨⟨n, y⟩, h⟩
  have hi : ∀ k x, (s k).i ((S k).i.i x) = (s 0).i ((S 0).i.i x) := fun k x => by
    induction k with
    | zero => rfl
    | succ k ih => rw [← ih, he, hs]
  refine ⟨⟨K, Q, hQ, (s 0).comp (S 0).i hQ⟩, fun k => (s (k + 1)).comp (f k) hQ, fun k t => ?_⟩
  change (s (k + 1)).i ((f k).i ((φ k).a t)) = (s 0).i ((S 0).i.i ((φ k).b t))
  rw [hf, ← hi (k + 1)]

/-- Every good pair for a countable group has a strong embedding `i` in a good pair for a countable
group with an element that is not in the closure of the image of `i`. -/
theorem exists_notMem_cl_range [Countable G] {P : Pair G} (hP : P.frame.Good) :
    ∃ (S : Extension P) (t : S.R), t ∉ S.pair.cl (Set.range S.i.i) := by
  have : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  obtain ⟨Z, hZ⟩ := exists_cyclic_pair
  let u₁ : Unit →* G := 1
  let u₂ : Unit →* Multiplicative ℤ := 1
  have h₁ : Function.Injective u₁ := Function.injective_of_subsingleton _
  have h₂ : Function.Injective u₂ := Function.injective_of_subsingleton _
  obtain ⟨K, _, ψ₁, ψ₂, hK⟩ := exists_isAmalgam h₁ h₂
  obtain ⟨Q, i, j, hQ, rfl, rfl⟩ := exists_amalgam_pair hK h₁ h₂ hP hZ Frame.towerStrong_one
    Frame.towerStrong_one (nonempty_equiv_of_subsingleton P Z u₁ u₂).some
  have := hK.countable
  refine ⟨⟨K, Q, hQ, i⟩, j.i cyc, fun h => ?_⟩
  -- a cocycle that vanishes on the first factor and has the value `1` at the generator
  have h0 : Q.γ (j.i cyc) - 1 ≠ 0 := fun h => by
    have h' := j.injective (γ_injective (hQ.faithful .refl) ((sub_eq_zero.1 h).trans
      ((map_one Q.γ).symm.trans (congrArg Q.γ (map_one j.i).symm))))
    exact absurd h' (by decide)
  obtain ⟨c, hc, hc₁, hc₂⟩ := hK.exists_cocycle Q (V := Q.D) (fun _ => 0)
    (fun x => (Q.γ (j.i x) - 1) * (Q.γ (j.i cyc) - 1)⁻¹) (fun x y => by simp) (fun x y => by
      rw [map_mul, map_mul, smul_eq_mul, ← mul_assoc, ← add_mul]
      congr 1
      noncomm_ring) fun u => by simp [u₂]
  have h1 := h c hc (by rintro _ ⟨x, rfl⟩; exact hc₁ x)
  rw [hc₂, mul_inv_cancel₀ h0] at h1
  exact one_ne_zero h1

/-- **One round.** -/
theorem exists_round [Countable G] {P : Pair G} (hP : P.frame.Good) (φ : ℕ → P.PartialIso) :
    ∃ (K : Type) (_ : Group K) (_ : Countable K) (Q : Pair K) (i : P.StrongEmb Q)
      (f : ℕ → P.StrongEmb Q), Q.frame.Good ∧ (∀ k t, (f k).i ((φ k).a t) = i.i ((φ k).b t)) ∧
        ∃ t : K, t ∉ Q.cl (Set.range i.i) := by
  obtain ⟨S, f, hf⟩ := exists_round_aux hP φ
  obtain ⟨S', t, ht⟩ := exists_notMem_cl_range S.good
  refine ⟨S'.R, inferInstance, inferInstance, S'.pair, S'.i.comp S.i S'.good,
    fun k => S'.i.comp (f k) S'.good, S'.good, fun k t => congrArg S'.i.i (hf k t), t,
    fun h => ht (S'.pair.cl.monotone ?_ h)⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨S.i.i x, rfl⟩

end P0038.Pair
