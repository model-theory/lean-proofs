module

public import Mathlib.GroupTheory.Nilpotent
public import Formalized.P0128.GroupsTheory
public import Formalized.Vendor.PaperLib.ModelTheory.RyllNardzewski
import Formalized.P0128.GroupsOrder
import Mathlib.Order.Filter.Finite

/-!
# P0128: the question of Macpherson and Tent

Let `G` be a finite nilpotent group of class 2, and let `K` be a subgroup with `G' ≤ K ≤ Z(G)`. Let
`G(ω; K)` and `G(n; K)` be the central products of countably infinitely many copies and of `n`
copies of `G`, amalgamated over `K`. Question 2.15 in H. D. Macpherson and K. Tent,
*Omega-categorical pseudofinite groups* (arXiv:2403.17684), asks: is `G(ω; K)` always pseudofinite,
does it satisfy the limit theory of the groups `G(n; K)`, and is it smoothly approximated by the
groups `G(n; K)`?

* `P0128.question_macpherson_tent`: **the answer to all three questions is negative.** For every odd
  prime `p` there is an example with `p ^ 3` elements. It is a nonabelian group `G` of exponent
  `p ^ 2`, and `K = Z(G)`.
* `P0128.eventually_realize_iff`: let a structure be the union of an increasing sequence of
  homogeneous substructures, and suppose that its automorphism group has only finitely many orbits
  on `n`-tuples for every `n`. Then every sentence that is true in the structure is true in almost
  all substructures. So if the structure is infinite and the substructures are finite, then the
  structure is pseudofinite. This is well known.
* `P0128.PowerNotInner.hasFinitelyManyOrbits`: the automorphism group of a countable group with the
  property `P0128.PowerNotInner` has only finitely many orbits on `n`-tuples, for every `n`.

The condition on the orbits in `P0128.eventually_realize_iff` cannot be omitted. The Prüfer
`p`-group is the union of an increasing sequence of finite subgroups that are preserved by all
automorphisms, and so they are homogeneous. But this group is not pseudofinite, because the map
`x ↦ x ^ p` is surjective and not injective.
-/

@[expose] public section

namespace P0128

open Subgroup FirstOrder Language PaperLib.ModelTheory

attribute [local instance] TauCeti.Group.structureOfGroup

/-! ### Chains of homogeneous substructures -/

/-- **Chains of homogeneous substructures.** Let `M` be the union of an increasing sequence of
substructures `S i`. We suppose that tuples in `S i` that are conjugate under the automorphism group
of `M` are conjugate by an automorphism of `M` that maps `S i` into itself, and that there are only
finitely many orbits on `n`-tuples for every `n`. Then for every formula `φ` and for almost all `i`,
a tuple in `S i` satisfies `φ` in `S i` if and only if it satisfies `φ` in `M`. -/
theorem eventually_realize_iff {L : Language} {M : Type*} [L.Structure M]
    (horb : HasFinitelyManyOrbits L M) {S : ℕ → Type*} [∀ i, L.Structure (S i)]
    (e : ∀ i, S i ↪[L] M) (hmono : ∀ i j, i ≤ j → Set.range (e i) ⊆ Set.range (e j))
    (hunion : ∀ x, ∃ i, x ∈ Set.range (e i))
    (hhom : ∀ (i n : ℕ) (a b : Fin n → S i), (∃ g : M ≃[L] M, g ∘ e i ∘ a = e i ∘ b) →
      ∃ g : M ≃[L] M, (∀ x, g (e i x) ∈ Set.range (e i)) ∧ g ∘ e i ∘ a = e i ∘ b)
    {n : ℕ} (φ : L.BoundedFormula Empty n) : ∀ᶠ i in Filter.atTop, ∀ xs : Fin n → S i,
      φ.Realize (default : Empty → S i) xs ↔ φ.Realize (default : Empty → M) (e i ∘ xs) := by
  have hqf {n : ℕ} {φ : L.BoundedFormula Empty n} (hφ : φ.IsQF) (i : ℕ) (xs : Fin n → S i) :
      φ.Realize (default : Empty → S i) xs ↔ φ.Realize (default : Empty → M) (e i ∘ xs) := by
    rw [← hφ.realize_embedding (e i), Subsingleton.elim (e i ∘ default) default]
  induction φ with
  | falsum => exact .of_forall fun i xs => Iff.rfl
  | equal s t => exact .of_forall fun i => hqf (.of_isAtomic (.equal s t)) i
  | rel R ts => exact .of_forall fun i => hqf (.of_isAtomic (.rel R ts)) i
  | imp _ _ ih₁ ih₂ => exact (ih₁.and ih₂).mono fun i h xs => imp_congr (h.1 xs) (h.2 xs)
  | @all n φ ih =>
    have := horb (n + 1)
    -- representatives of the orbits
    have hr : ∀ᶠ i in Filter.atTop, ∀ (q : Quotient (autOrbitSetoid L M (Fin (n + 1)))) k,
        q.out k ∈ Set.range (e i) := Filter.eventually_all.2 fun q => Filter.eventually_all.2
      fun k => (hunion (q.out k)).elim fun j hj =>
        (Filter.eventually_ge_atTop j).mono fun i hi => hmono j i hi hj
    refine (ih.and hr).mono fun i ⟨h, hr⟩ xs => ?_
    have hsnoc (z : S i) : e i ∘ (Fin.snoc xs z : Fin (n + 1) → S i) =
        Fin.snoc (e i ∘ xs) (e i z) := Fin.comp_snoc ..
    refine ⟨fun hS y => ?_, fun hM z => (h _).2 (hsnoc z ▸ hM (e i z))⟩
    -- the tuple `(xs, y)` is conjugate to a tuple `r` in `S i`
    let c : Fin (n + 1) → M := Fin.snoc (e i ∘ xs) y
    obtain ⟨g, hg⟩ : ∃ g : M ≃[L] M, g ∘ (⟦c⟧ : Quotient (autOrbitSetoid L M _)).out = c :=
      Quotient.mk_out (s := autOrbitSetoid L M _) c
    choose r hr using hr ⟦c⟧
    have hr' : e i ∘ r = (⟦c⟧ : Quotient (autOrbitSetoid L M _)).out := funext hr
    rw [← hr'] at hg
    -- so the entry `y` can be replaced by an element of `S i`
    obtain ⟨g', hg', hg''⟩ := hhom i n (r ∘ Fin.castSucc) xs ⟨g, by
      funext k
      exact (congrFun hg k.castSucc).trans (Fin.snoc_castSucc ..)⟩
    obtain ⟨z, hz⟩ := hg' (r (Fin.last n))
    have hz' : g' ∘ e i ∘ r = Fin.snoc (e i ∘ xs) (e i z) := by
      funext k
      refine Fin.lastCases ?_ (fun k => ?_) k
      · exact hz.symm.trans (Fin.snoc_last (α := fun _ => M) _ _).symm
      · exact (congrFun hg'' k).trans (Fin.snoc_castSucc (α := fun _ => M) _ _ _).symm
    have h₁ := (h _).1 (hS z)
    rw [hsnoc, ← hz', ← Subsingleton.elim (g' ∘ default) default,
      StrongHomClass.realize_boundedFormula] at h₁
    change φ.Realize default c
    rw [← hg, ← Subsingleton.elim (g ∘ default) default, StrongHomClass.realize_boundedFormula]
    exact h₁

/-! ### The groups are homogeneous -/

/-- **Finitely many orbits.** Let `G` be a countable group with the property `P0128.PowerNotInner`.
Then the automorphism group of `G` has only finitely many orbits on `n`-tuples, for every `n`. The
image of a tuple in the space has one of finitely many isometry types, and if the images are given,
then only the central factors of the entries are left. -/
theorem PowerNotInner.hasFinitelyManyOrbits {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {G : Type} [Group G]
    [Countable G] (hG : PowerNotInner p G) : HasFinitelyManyOrbits Language.group G := by
  intro n
  obtain ⟨V, _, _, F, π, ι, h, hF⟩ := hG.exists_extension hp
  have : Finite (center G) := Nat.finite_of_card_ne_zero
    (hG.card_center ▸ (Fact.out : p.Prime).ne_zero)
  have : Finite (Fin n → ZMod p) := inferInstance
  -- the isometry type of the image of a tuple
  let v (x : Fin n → G) (i : Fin n) : V := (π (x i)).toAdd
  let t (x : Fin n → G) : Set (Fin n → ZMod p) × (Fin 1 → Fin n → Fin n → ZMod p) ×
      (Fin 1 → Fin n → ZMod p) := ({c | ∑ j, c j • v x j = 0}, fun i j j' => F.B i (v x j) (v x j'),
    fun i j => F.f i (v x j))
  refine Finite.of_surjective (α := _ × (Fin n → center G)) (fun d =>
    (⟦fun i => Function.invFun t d.1 i * d.2 i⟧ : Quotient (autOrbitSetoid _ G _))) fun q => ?_
  induction q using Quotient.inductionOn with | _ x
  set r := Function.invFun t (t x) with hr
  have ht : t r = t x := Function.invFun_eq ⟨x, rfl⟩
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 ht
  obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h₂
  obtain ⟨Φ, hΦ⟩ := h.exists_mulEquiv_of_isometric hF h hF (x := r) (y := x)
    ⟨⟨fun c => Set.ext_iff.1 h₁ c, fun i j j' => congrFun (congrFun (congrFun h₂ i) j) j'⟩,
      fun i j => congrFun (congrFun h₃ i) j⟩
  -- the entries of `Φ(r)` and `x` differ by central elements
  have hz (i : Fin n) : Φ.symm ((Φ (r i))⁻¹ * x i) ∈ center G := by
    obtain ⟨c, hc⟩ := (h.exact ((Φ (r i))⁻¹ * x i)).1 (by
      rw [map_mul, map_inv, hΦ, inv_mul_cancel])
    refine mem_center_iff.2 fun g => Φ.injective ?_
    rw [← hc, map_mul, map_mul, Φ.apply_symm_apply]
    exact (h.central c (Φ g)).eq.symm
  refine ⟨(t x, fun i => ⟨_, hz i⟩), Quotient.sound ⟨Φ.groupLanguageEquiv, funext fun i => ?_⟩⟩
  refine (Φ.groupLanguageEquiv_apply _).trans ?_
  rw [map_mul, Φ.apply_symm_apply, mul_inv_cancel_left]

/-! ### Smooth approximation -/

/-- A subgroup `S` of a group `G` is *homogeneous* if any two finite tuples of elements of `S` that
are conjugate under the automorphism group of `G` are conjugate under an automorphism of `G` that
maps `S` onto itself. -/
def IsHomogeneous {G : Type*} [Group G] (S : Subgroup G) : Prop :=
  ∀ (n : ℕ) (a b : Fin n → S), (∃ g : G ≃* G, ∀ i, g (a i) = b i) →
    ∃ g : G ≃* G, S.map g.toMonoidHom = S ∧ ∀ i, g (a i) = b i

/-- A group is *smoothly approximated* if it is the union of an increasing sequence of finite
homogeneous subgroups. This notion is used for countable groups with a countably categorical
theory, and usually this is a part of the definition. It is not a part of the definition here. So
a group that is not smoothly approximated in the sense of this definition is not smoothly
approximated in the usual sense either. -/
def IsSmoothlyApproximated (G : Type*) [Group G] : Prop :=
  ∃ S : ℕ → Subgroup G, Monotone S ∧ (∀ x, ∃ i, x ∈ S i) ∧ ∀ i, Finite (S i) ∧ IsHomogeneous (S i)

/-- The countable groups with the property `P0128.PowerNotInner` are not smoothly approximated.
The automorphism group of such a group has only finitely many orbits on `n`-tuples. So every
sentence that is true in the group would be true in almost all subgroups of the sequence. But the
theory of the group is axiomatized by one sentence that has only infinite models. -/
theorem PowerNotInner.not_isSmoothlyApproximated {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {G : Type}
    [Group G] [Countable G] (hG : PowerNotInner p G) : ¬ IsSmoothlyApproximated G := by
  rintro ⟨S, hS, hS', h⟩
  obtain ⟨φ, h₁, -, h₂, -⟩ := hG.exists_axiom hp
  let e (i : ℕ) : S i ↪[Language.group] G :=
    (S i).subtype.groupLanguageEmbedding (S i).subtype_injective
  have he (i : ℕ) (x : S i) : e i x = x := (S i).subtype.groupLanguageEmbedding_apply _ x
  have he' (i : ℕ) (x : G) : x ∈ Set.range (e i) ↔ x ∈ S i :=
    ⟨fun ⟨y, hy⟩ => hy ▸ (he i y).symm ▸ y.2, fun hx => ⟨⟨x, hx⟩, he i _⟩⟩
  have hhom (i n : ℕ) (a b : Fin n → S i)
      (hab : ∃ g : G ≃[Language.group] G, g ∘ e i ∘ a = e i ∘ b) :
      ∃ g : G ≃[Language.group] G, (∀ x, g (e i x) ∈ Set.range (e i)) ∧ g ∘ e i ∘ a = e i ∘ b := by
    obtain ⟨g, hg⟩ := hab
    have hmul (x y : G) : g (x * y) = g x * g y := by
      simpa using g.map_fun TauCeti.Group.mulFunc ![x, y]
    have hg' (k : Fin n) : g (a k) = b k := by simpa [he] using congrFun hg k
    obtain ⟨g', h₃, h₄⟩ := (h i).2 n a b ⟨MulEquiv.mk' g.toEquiv hmul, hg'⟩
    refine ⟨g'.groupLanguageEquiv, fun x => (he' i _).2 ?_, funext fun k => ?_⟩
    · rw [g'.groupLanguageEquiv_apply, he]
      exact h₃.le (mem_map_of_mem g'.toMonoidHom x.2)
    · simpa [he] using h₄ k
  obtain ⟨i, hi⟩ := (eventually_realize_iff (hG.hasFinitelyManyOrbits hp) e
    (fun i j hij x hx => (he' j x).2 (hS hij ((he' i x).1 hx)))
    (fun x => (hS' x).imp fun i => (he' i x).2) hhom φ).exists
  refine not_finite_iff_infinite.2 (h₂ (S i) ((hi default).2 ?_)) (h i).1
  rw [Subsingleton.elim (e i ∘ default) default]
  exact (h₁ G).2 hG

/-! ### The question of Macpherson and Tent -/

/-- **The question of Macpherson and Tent has a negative answer.** Question 2.15 in their paper
*Omega-categorical pseudofinite groups* is about finite nilpotent groups `G` of class 2 and
subgroups `K` with `G' ≤ K ≤ Z(G)`. Let `G(ω; K)` and `G(n; K)` be the central products of countably
infinitely many copies and of `n` copies of `G`, amalgamated over `K`. The question is whether the
following statements are always true.

1. The group `G(ω; K)` is pseudofinite.
2. It satisfies the limit theory of the groups `G(n; K)`.
3. It is smoothly approximated by the groups `G(n; K)`.

For every odd prime `p` there is an example of order `p ^ 3` for which all three statements are
false. The third one is false in a strong sense: the group `G(ω; K)` is not smoothly approximated by
any finite subgroups, whether they are isomorphic to the groups `G(n; K)` or not.

In the question the third statement has the addition "and hence supersimple of finite rank". Nothing
is said here about this property of the groups `G(ω; K)`. -/
theorem question_macpherson_tent (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ (G : Type) (_ : Group G) (K : Subgroup G) (hK : K ≤ center G),
      Nat.card G = p ^ 3 ∧ Group.IsNilpotent G ∧ Group.nilpotencyClass G = 2 ∧ commutator G ≤ K ∧
      ¬ IsPseudofinite (CentralPower ℕ K hK) ∧
      ¬ CentralPower ℕ K hK ⊨ limitTheory K hK ∧
      ¬ IsSmoothlyApproximated (CentralPower ℕ K hK) := by
  obtain ⟨M, _, hM, hexp, hne⟩ := exists_card_eq_cube hp
  have : Finite M := Nat.finite_of_card_ne_zero (hM ▸ pow_ne_zero 3 (Fact.out : p.Prime).ne_zero)
  obtain ⟨-, -, hcomm⟩ := center_of_card_eq_cube hM hne
  obtain ⟨h₁, h₂⟩ := not_isPseudofinite_centralPower hp hM hexp hne
  have hnil : Group.IsNilpotent M := (IsPGroup.of_card hM).isNilpotent
  refine ⟨M, _, center M, le_rfl, hM, hnil, le_antisymm ?_ ?_, ?_, h₁, h₂,
    (powerNotInner_centralPower hp hM hexp hne ℕ).not_isSmoothlyApproximated hp⟩
  · refine upperCentralSeries_eq_top_iff_nilpotencyClass_le.1 (eq_top_iff.2 fun x _ =>
      mem_upperCentralSeries_succ_iff.2 fun y => ?_)
    rw [upperCentralSeries_one]
    exact hcomm x y
  · by_contra! h
    obtain ⟨x, y, hxy⟩ := hne
    have := Group.IsNilpotent.nilpotencyClass_le_one_iff.1 (Nat.le_of_lt_succ h)
    exact hxy (mul_comm' x y)
  · exact commutator_le.2 fun x _ y _ => hcomm x y

end P0128
