module

public import Formalized.P0095.Sorts
public import Mathlib.GroupTheory.FreeAbelianGroup

/-!
# P0095: consequences of the theorem on cofinal families, in an elementary form

Let the field `K` be a definable subset of a structure `M`, for example one of several sorts, and
let the operations of `K` be definable (`P0095.IsDefinableRing`). Suppose that `K` is not locally
finite and that some uniformly definable family of finite subsets of `K` is cofinal. This file
proves Corollary 3.1 of the paper once more, with definitions that need nothing besides definable
sets:

* `P0095.IsDefinableRing.exists_definable_shift`: some definable set `D ⊆ K` is infinite, has an
  infinite complement in `K` and is in definable bijection with `D` without one point;
* `P0095.IsDefinableRing.exists_formula_patterns`: **there is a formula `ψ(x, z)`, where `x` is a
  single variable for elements of `K`, that has the independence property, the strict order property
  and the tree property of the second kind.** The three properties are stated with finite patterns
  in `M` (`P0095.HasIndependencePropertyOn`, `P0095.HasStrictOrderPropertyOn`,
  `P0095.HasTreePropertyTwoOn`). By compactness there are then infinite patterns in an elementary
  extension of `M`;
* `P0095.IsDefinableRing.grothendieckRelations_eq_top`: **the Grothendieck ring of `M` is the zero
  ring.** The additive group of this ring is the free abelian group over the definable sets of
  tuples of elements of `M`, divided by the subgroup `P0095.grothendieckRelations L M`.

In `Formalized.P0095.Sorts.Consequences` and `Formalized.P0095.Sorts.Grothendieck` the same is
proved with the notions of the library, also for fields that are interpretable in `M`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v w w'

namespace P0095

/-! ### Patterns for a formula -/

section Patterns

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {N : ℕ}

/-- The formula `ψ(x, z)`, where `x` is a variable for elements of the set `P`, has the
**independence property**: for every `n` there are tuples `b₁, …, bₙ` such that for every set `S` of
indices some element `a` of `P` satisfies exactly the formulas `ψ(x, bᵢ)` with `i ∈ S`. -/
def HasIndependencePropertyOn (P : Set M) (ψ : L.Formula (Fin 1 ⊕ Fin N)) : Prop :=
  ∀ n : ℕ, ∃ b : Fin n → Fin N → M, ∀ S : Set (Fin n), ∃ a ∈ P, ∀ i,
    ψ.Realize (Sum.elim (fun _ => a) (b i)) ↔ i ∈ S

/-- The formula `ψ(x, z)`, where `x` is a variable for elements of the set `P`, has the **strict
order property**: for every `n` there are tuples `b₁, …, bₙ` such that the subsets of `P` that are
defined by `ψ(x, b₁), …, ψ(x, bₙ)` form a strictly increasing sequence. -/
def HasStrictOrderPropertyOn (P : Set M) (ψ : L.Formula (Fin 1 ⊕ Fin N)) : Prop :=
  ∀ n : ℕ, ∃ b : Fin n → Fin N → M, ∀ i j, i < j →
    {a ∈ P | ψ.Realize (Sum.elim (fun _ => a) (b i))} ⊂
      {a ∈ P | ψ.Realize (Sum.elim (fun _ => a) (b j))}

/-- The formula `ψ(x, z)`, where `x` is a variable for elements of the set `P`, has the **tree
property of the second kind**: for every `n` there are tuples `bᵢⱼ`, for `1 ≤ i, j ≤ n`, such that
no element of `P` satisfies two of the formulas `ψ(x, bᵢ₁), …, ψ(x, bᵢₙ)` of one row, but for every
function `f` some element of `P` satisfies all formulas `ψ(x, b₁f₍₁₎), …, ψ(x, bₙf₍ₙ₎)`. -/
def HasTreePropertyTwoOn (P : Set M) (ψ : L.Formula (Fin 1 ⊕ Fin N)) : Prop :=
  ∀ n : ℕ, ∃ b : Fin n → Fin n → Fin N → M,
    (∀ i j j', j ≠ j' → ¬∃ a ∈ P, ψ.Realize (Sum.elim (fun _ => a) (b i j)) ∧
      ψ.Realize (Sum.elim (fun _ => a) (b i j'))) ∧
    ∀ f : Fin n → Fin n, ∃ a ∈ P, ∀ i, ψ.Realize (Sum.elim (fun _ => a) (b i (f i)))

/-- Let `ψ(x, z)` be a formula such that every finite subset of the infinite set `P` is defined by
`ψ(x, b)` for some tuple `b`. Then `ψ` has the three properties. -/
theorem patterns_of_finite {P : Set M} (hP : P.Infinite) {ψ : L.Formula (Fin 1 ⊕ Fin N)}
    (h : ∀ S ⊆ P, S.Finite → ∃ b : Fin N → M, ∀ a, ψ.Realize (Sum.elim (fun _ => a) b) ↔ a ∈ S) :
    HasIndependencePropertyOn P ψ ∧ HasStrictOrderPropertyOn P ψ ∧ HasTreePropertyTwoOn P ψ := by
  have key (X : Type) [Finite X] : ∃ g : X → M, Function.Injective g ∧ ∀ x, g x ∈ P := by
    have := hP.to_subtype
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X
    exact ⟨fun x => Infinite.natEmbedding P (e x), Subtype.val_injective.comp
      ((Infinite.natEmbedding P).injective.comp (Fin.val_injective.comp e.injective)),
      fun x => (Infinite.natEmbedding P (e x)).2⟩
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_⟩
  · obtain ⟨g, hg, hgP⟩ := key (Set (Fin n))
    choose b hb using fun i : Fin n => h (g '' {S | i ∈ S})
      (image_subset_iff.2 fun S _ => hgP S) (toFinite _)
    exact ⟨b, fun S => ⟨g S, hgP S, fun i => by rw [hb, hg.mem_set_image]; rfl⟩⟩
  · obtain ⟨g, hg, hgP⟩ := key (Fin n)
    choose b hb using fun i : Fin n => h (g '' {j | j ≤ i})
      (image_subset_iff.2 fun j _ => hgP j) (toFinite _)
    have hb' (i : Fin n) : {a ∈ P | ψ.Realize (Sum.elim (fun _ => a) (b i))} =
        g '' {j | j ≤ i} := by
      ext a
      exact ⟨fun ha => (hb i a).1 ha.2, fun ha => ⟨image_subset_iff.2 (fun j _ => hgP j) ha,
        (hb i a).2 ha⟩⟩
    refine ⟨b, fun i j hij => ?_⟩
    rw [hb', hb', hg.injOn.image_ssubset_image_iff (subset_univ _) (subset_univ _)]
    exact ⟨fun k hk => le_trans hk hij.le, fun hji => hij.not_ge (hji (le_refl j))⟩
  · obtain ⟨g, hg, hgP⟩ := key (Fin n → Fin n)
    choose b hb using fun i j : Fin n => h (g '' {f | f i = j})
      (image_subset_iff.2 fun f _ => hgP f) (toFinite _)
    refine ⟨b, fun i j j' hjj' => ?_, fun f => ⟨g f, hgP f, fun i => ?_⟩⟩
    · rintro ⟨a, -, h₁, h₂⟩
      rw [hb] at h₁ h₂
      obtain ⟨f, hf, rfl⟩ := h₁
      obtain ⟨f', hf', hff'⟩ := h₂
      obtain rfl := hg hff'
      exact hjj' (hf.symm.trans hf')
    · rw [hb, hg.mem_set_image]
      rfl

/-- A uniformly definable family of sets is contained in a family that is given by one formula. -/
theorem IsUniformlyDefinable.exists_formula {𝓕 : Set (Set M)} (h : IsUniformlyDefinable L 𝓕) :
    ∃ (N : ℕ) (ψ : L.Formula (Fin 1 ⊕ Fin N)), ∀ S ∈ 𝓕, ∃ b : Fin N → M, ∀ a,
      ψ.Realize (Sum.elim (fun _ => a) b) ↔ a ∈ S := by
  obtain ⟨n, Y, Φ, -, hΦ, h⟩ := h
  obtain ⟨m, p, φ, hφ⟩ := exists_formula_of_definable (J := Unit) (S := fun _ => Φ) fun _ => hΦ
  -- the variables of `φ` are `m` parameters and `x, c₁, …, cₙ`
  refine ⟨m + n, (φ ()).relabel (Sum.elim (fun i => .inr (Fin.castAdd n i))
    (Fin.cases (.inl 0) fun i => .inr (Fin.natAdd m i))), fun S hS => ?_⟩
  obtain ⟨c, -, rfl⟩ := (h S).1 hS
  refine ⟨Fin.append p c, fun a => ?_⟩
  rw [Formula.realize_relabel, Set.mem_ofPred_eq, hφ ()]
  refine iff_of_eq (congrArg (φ ()).Realize (funext ?_))
  rintro (i | i)
  · exact Fin.append_left ..
  · exact Fin.cases rfl (fun i => Fin.append_right ..) i

end Patterns

/-! ### The Grothendieck ring -/

section Grothendieck

/-- The set `X` of `m`-tuples and the set `Y` of `n`-tuples of elements of `M` are in **definable
bijection**: there is a definable set `G` of pairs that is the graph of a bijection between them. -/
def InDefinableBijection (L : Language.{u, v}) {M : Type w} [L.Structure M] {m n : ℕ}
    (X : Set (Fin m → M)) (Y : Set (Fin n → M)) : Prop :=
  ∃ G : Set (Fin m ⊕ Fin n → M), (univ : Set M).Definable L G ∧
    (∀ x ∈ X, ∃! y, y ∈ Y ∧ Sum.elim x y ∈ G) ∧ ∀ y ∈ Y, ∃! x, x ∈ X ∧ Sum.elim x y ∈ G

/-- The **definable sets** of a structure `M`: the pairs of a number `n` and a definable set of
`n`-tuples of elements of `M`. -/
def DefinableSets (L : Language.{u, v}) (M : Type w) [L.Structure M] : Type w :=
  {X : Σ n : ℕ, Set (Fin n → M) // (univ : Set M).Definable L X.2}

/-- The relations of the **Grothendieck ring** of `M`. The additive group of this ring is generated
by symbols `[X]` for the definable sets `X` of `M`, with the relations `[X] = [Y]` if `X` and `Y`
are in definable bijection, and `[X ∪ Y] = [X] + [Y]` if `X` and `Y` are disjoint sets of
`n`-tuples. So it is the free abelian group over the definable sets, divided by the subgroup that is
defined here. The multiplication is given by `[X] [Y] = [X × Y]`. -/
def grothendieckRelations (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    AddSubgroup (FreeAddCommGroup (DefinableSets L M)) :=
  AddSubgroup.closure
    ({z | ∃ X Y : DefinableSets L M, InDefinableBijection L X.1.2 Y.1.2 ∧
        z = FreeAddCommGroup.of X - FreeAddCommGroup.of Y} ∪
      {z | ∃ (n : ℕ) (X Y : Set (Fin n → M)) (hX : (univ : Set M).Definable L X)
        (hY : (univ : Set M).Definable L Y), Disjoint X Y ∧
          z = FreeAddCommGroup.of ⟨⟨n, X ∪ Y⟩, hX.union hY⟩ -
            (FreeAddCommGroup.of ⟨⟨n, X⟩, hX⟩ + FreeAddCommGroup.of ⟨⟨n, Y⟩, hY⟩)})

private theorem mem_of_sub_mem_of_sub_mem {G : Type*} [AddCommGroup G] {R : AddSubgroup G}
    {x a b c : G} (h₁ : x - c ∈ R) (h₂ : a - b ∈ R) (h₃ : a - (b + c) ∈ R) : x ∈ R := by
  have h := add_mem h₁ (sub_mem h₂ h₃)
  rwa [show x - c + (a - b - (a - (b + c))) = x by abel] at h

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Let `D` be a definable subset of `M` that is in definable bijection with `D` without one point
`p`. Then the Grothendieck ring is zero. For every definable set `X` the sets `X × D` and
`X × (D \ {p})` are in definable bijection, and so the class of `X × {p}` is zero. This is the class
of `X`. -/
theorem grothendieckRelations_eq_top {D : Set M} {p : M} {r : M → M → Prop}
    (hD : (univ : Set M).Definable₁ L D)
    (hr : (univ : Set M).Definable L {v : Fin 2 → M | r (v 0) (v 1)}) (hp : p ∈ D)
    (h₁ : ∀ x ∈ D, ∃! y, (y ∈ D ∧ y ≠ p) ∧ r x y) (h₂ : ∀ y ∈ D, y ≠ p → ∃! x, x ∈ D ∧ r x y) :
    grothendieckRelations L M = ⊤ := by
  have hbij {X Y : DefinableSets L M} (h : InDefinableBijection L X.1.2 Y.1.2) :
      FreeAddCommGroup.of X - FreeAddCommGroup.of Y ∈ grothendieckRelations L M :=
    AddSubgroup.subset_closure (Or.inl ⟨X, Y, h, rfl⟩)
  suffices h : ∀ X : DefinableSets L M, FreeAddCommGroup.of X ∈ grothendieckRelations L M by
    refine eq_top_iff.2 fun z hz => ?_
    clear hz
    induction z using FreeAddCommGroup.induction_on with
    | zero => exact zero_mem _
    | of X => exact h X
    | neg X hX => exact neg_mem hX
    | add x y hx hy => exact add_mem hx hy
  rintro ⟨⟨n, X⟩, hX⟩
  have hX' := DefinableMap.const_set (L := L) (M := M) (X := Fin (n + 1) → M)
    (isDefinableSet_iff_definable.2 hX)
  have hD' := DefinableMap.const_set (L := L) (M := M) (X := Fin (n + 1) → M)
    (isDefinableSet_iff_definable₁.2 hD)
  let A : Set (Fin (n + 1) → M) := {v | (fun i : Fin n => v i.castSucc) ∈ X ∧ v (Fin.last n) ∈ D}
  let B : Set (Fin (n + 1) → M) :=
    {v | (fun i : Fin n => v i.castSucc) ∈ X ∧ v (Fin.last n) ∈ D ∧ v (Fin.last n) ≠ p}
  let C : Set (Fin (n + 1) → M) := {v | (fun i : Fin n => v i.castSucc) ∈ X ∧ v (Fin.last n) = p}
  have hA : (univ : Set M).Definable L A := definableMap_iff_definable.1 (by fun_prop)
  have hB : (univ : Set M).Definable L B := definableMap_iff_definable.1 (by fun_prop)
  have hC : (univ : Set M).Definable L C := definableMap_iff_definable.1 (by fun_prop)
  have hr' := definableMap_of_definable₂ hr
  have hG : (univ : Set M).Definable L {w : Fin (n + 1) ⊕ Fin (n + 1) → M |
      (∀ i : Fin n, w (.inr i.castSucc) = w (.inl i.castSucc)) ∧
        r (w (.inl (Fin.last n))) (w (.inr (Fin.last n)))} :=
    definableMap_iff_definable.1 (.and (by fun_prop) (hr'.comp
      (g := fun w : Fin (n + 1) ⊕ Fin (n + 1) → M => (w (.inl (Fin.last n)), w (.inr (Fin.last n))))
      (by fun_prop)))
  have hG' : (univ : Set M).Definable L {w : Fin n ⊕ Fin (n + 1) → M |
      ∀ i : Fin n, w (.inr i.castSucc) = w (.inl i)} := definableMap_iff_definable.1 (by fun_prop)
  have hsnoc (v : Fin n → M) (y : M) :
      ∃ w : Fin (n + 1) → M, (fun i : Fin n => w i.castSucc) = v ∧ w (Fin.last n) = y :=
    ⟨Fin.snoc v y, funext fun i => Fin.snoc_castSucc (α := fun _ => M) ..,
      Fin.snoc_last (α := fun _ => M) ..⟩
  have hext {v w : Fin (n + 1) → M} (h : ∀ i : Fin n, v i.castSucc = w i.castSucc)
      (h' : v (Fin.last n) = w (Fin.last n)) : v = w := funext (Fin.lastCases h' h)
  -- the sets `X × D` and `X × (D \ {p})`
  have hAB : InDefinableBijection L A B := by
    refine ⟨_, hG, fun v hv => ?_, fun w hw => ?_⟩
    · obtain ⟨y, ⟨hy, hvy⟩, huniq⟩ := h₁ _ hv.2
      obtain ⟨w, hw, rfl⟩ := hsnoc (fun i => v i.castSucc) y
      refine ⟨w, ⟨⟨(congrArg (· ∈ X) hw).mpr hv.1, hy⟩, congrFun hw, hvy⟩, ?_⟩
      rintro w' ⟨hw', hvw', hr⟩
      exact hext (fun i => (hvw' i).trans (congrFun hw i).symm) (huniq _ ⟨hw'.2, hr⟩)
    · obtain ⟨x, ⟨hx, hxw⟩, huniq⟩ := h₂ _ hw.2.1 hw.2.2
      obtain ⟨v, hv, rfl⟩ := hsnoc (fun i => w i.castSucc) x
      refine ⟨v, ⟨⟨(congrArg (· ∈ X) hv).mpr hw.1, hx⟩, fun i => (congrFun hv i).symm, hxw⟩, ?_⟩
      rintro v' ⟨hv', hvw', hr⟩
      exact hext (fun i => (hvw' i).symm.trans (congrFun hv i).symm) (huniq _ ⟨hv'.2, hr⟩)
  -- the sets `X` and `X × {p}`
  have hXC : InDefinableBijection L X C := by
    refine ⟨_, hG', fun v hv => ?_, fun w hw =>
      ⟨fun i => w i.castSucc, ⟨hw.1, fun i => rfl⟩, ?_⟩⟩
    · obtain ⟨w, rfl, hw⟩ := hsnoc v p
      refine ⟨w, ⟨⟨hv, hw⟩, fun i => rfl⟩, ?_⟩
      rintro w' ⟨hw', hvw'⟩
      exact hext hvw' (hw'.2.trans hw.symm)
    · rintro v ⟨-, hvw⟩
      exact funext fun i => (hvw i).symm
  have hdisj : Disjoint B C := Set.disjoint_left.2 fun v hv hv' => hv.2.2 hv'.2
  have hunion : B ∪ C = A := by
    ext v
    constructor
    · rintro (hv | hv)
      exacts [⟨hv.1, hv.2.1⟩, ⟨hv.1, (congrArg (· ∈ D) hv.2).mpr hp⟩]
    · intro hv
      by_cases hvp : v (Fin.last n) = p
      exacts [.inr ⟨hv.1, hvp⟩, .inl ⟨hv.1, hv.2, hvp⟩]
  have h₃ : FreeAddCommGroup.of (⟨⟨n + 1, A⟩, hA⟩ : DefinableSets L M) -
      (FreeAddCommGroup.of ⟨⟨n + 1, B⟩, hB⟩ + FreeAddCommGroup.of ⟨⟨n + 1, C⟩, hC⟩) ∈
        grothendieckRelations L M := by
    have (A' : Set (Fin (n + 1) → M)) (hA' : (univ : Set M).Definable L A') (h : B ∪ C = A') :
        FreeAddCommGroup.of (⟨⟨n + 1, A'⟩, hA'⟩ : DefinableSets L M) -
          (FreeAddCommGroup.of ⟨⟨n + 1, B⟩, hB⟩ + FreeAddCommGroup.of ⟨⟨n + 1, C⟩, hC⟩) ∈
            grothendieckRelations L M := by
      subst h
      exact AddSubgroup.subset_closure (Or.inr ⟨n + 1, B, C, hB, hC, hdisj, rfl⟩)
    exact this A hA hunion
  have h₄ := hbij (X := ⟨⟨n + 1, A⟩, hA⟩) (Y := ⟨⟨n + 1, B⟩, hB⟩) hAB
  have h₅ := hbij (X := ⟨⟨n, X⟩, hX⟩) (Y := ⟨⟨n + 1, C⟩, hC⟩) hXC
  exact mem_of_sub_mem_of_sub_mem h₅ h₄ h₃

end Grothendieck

/-! ### Fields that are a part of a structure -/

namespace IsDefinableRing

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {K : Type w'} [Field K] {e : K → M}

omit [Field K] in
private theorem definable_graph {op : K → K → K} (he : Function.Injective e)
    (h : (univ : Set M).Definable L
      {v : Fin 3 → M | ∃ a b, v 0 = e a ∧ v 1 = e b ∧ v 2 = e (op a b)}) (c : K) :
    (univ : Set M).Definable L {v : Fin 2 → M | ∃ a, v 0 = e a ∧ v 1 = e (op c a)} := by
  have h₁ := (definableMap_iff_definable.2 h).comp
    (g := fun v : Fin 2 → M => ![e c, v 0, v 1]) (by fun_prop)
  refine (congrArg _ (Set.ext fun v => ?_)).mp (definableMap_iff_definable.1 h₁)
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    obtain rfl := he ha
    exact ⟨b, hb, hab⟩
  · rintro ⟨a, ha, hab⟩
    exact ⟨c, a, rfl, ha, hab⟩

omit [Field K] in
/-- Let `f(0), f(1), …` be different elements of `K` with `f(n + 1) = s(f(n))`, where `s` is an
injective function. Then `s` gives a bijection between the set of all `f(n)` and the set of all
`f(n)` with `n > 0`. Here the sets are regarded as subsets of `M`. -/
private theorem bijection_of_iterates (he : Function.Injective e) {s : K → K} {f : ℕ → K}
    (hf : Function.Injective f) (hs : ∀ n, f (n + 1) = s (f n)) :
    (∀ x ∈ range (e ∘ f), ∃! y, (y ∈ range (e ∘ f) ∧ y ≠ e (f 0)) ∧
      ∃ a, x = e a ∧ y = e (s a)) ∧
    ∀ y ∈ range (e ∘ f), y ≠ e (f 0) → ∃! x, x ∈ range (e ∘ f) ∧
      ∃ a, x = e a ∧ y = e (s a) := by
  constructor
  · rintro _ ⟨n, rfl⟩
    refine ⟨e (f (n + 1)), ⟨⟨⟨n + 1, rfl⟩, fun h => ?_⟩, f n, rfl, by rw [hs]⟩, ?_⟩
    · exact n.succ_ne_zero (hf (he h))
    · rintro y ⟨-, a, ha, rfl⟩
      rw [hs, ← he ha]
  · rintro _ ⟨m, rfl⟩ hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h => hm (by rw [h]; rfl)
    refine ⟨e (f n), ⟨⟨n, rfl⟩, f n, rfl, congrArg e (hs n)⟩, ?_⟩
    rintro _ ⟨⟨k, rfl⟩, a, ha, hk⟩
    obtain rfl := he ha
    rw [← hs] at hk
    have := hf (he hk)
    rw [Nat.succ_injective this]
    rfl

/-- **An infinite set in bijection with itself without one point.** Let the field `K` be a definable
subset of the structure `M` with definable operations. Suppose that `K` is not locally finite and
that some uniformly definable family of finite subsets of `K` is cofinal. Then there are a definable
set `D ⊆ K` that is infinite and has an infinite complement in `K`, an element `p` of `D` and a
definable relation that is the graph of a bijection from `D` to `D \ {p}`. -/
theorem exists_definable_shift (he : IsDefinableRing L e) (hK : ¬IsLocallyFinite K)
    (h : HasCofinalFamilyOn L (range e)) :
    ∃ (D : Set M) (p : M) (r : M → M → Prop), (univ : Set M).Definable₁ L D ∧
      (univ : Set M).Definable L {v : Fin 2 → M | r (v 0) (v 1)} ∧ D ⊆ range e ∧ D.Infinite ∧
      (range e \ D).Infinite ∧ p ∈ D ∧ (∀ x ∈ D, ∃! y, (y ∈ D ∧ y ≠ p) ∧ r x y) ∧
      ∀ y ∈ D, y ≠ p → ∃! x, x ∈ D ∧ r x y := by
  obtain ⟨-, ⟨h₀, h₁⟩, -⟩ := he.arithmetic_of_hasCofinalFamilyOn hK h
  have key {s : K → K} {f g : ℕ → K} (hD : (univ : Set M).Definable₁ L (range (e ∘ f)))
      (hr : (univ : Set M).Definable L {v : Fin 2 → M | ∃ a, v 0 = e a ∧ v 1 = e (s a)})
      (hf : Function.Injective f) (hs : ∀ n, f (n + 1) = s (f n)) (hg : Function.Injective g)
      (hfg : ∀ m n, g m ≠ f n) :
      ∃ (D : Set M) (p : M) (r : M → M → Prop), (univ : Set M).Definable₁ L D ∧
        (univ : Set M).Definable L {v : Fin 2 → M | r (v 0) (v 1)} ∧ D ⊆ range e ∧ D.Infinite ∧
        (range e \ D).Infinite ∧ p ∈ D ∧ (∀ x ∈ D, ∃! y, (y ∈ D ∧ y ≠ p) ∧ r x y) ∧
        ∀ y ∈ D, y ≠ p → ∃! x, x ∈ D ∧ r x y := by
    obtain ⟨h₂, h₃⟩ := bijection_of_iterates he.injective hf hs
    refine ⟨range (e ∘ f), e (f 0), _, hD, hr, range_comp_subset_range f e,
      infinite_range_of_injective (he.injective.comp hf), ?_, ⟨0, rfl⟩, h₂, h₃⟩
    refine (infinite_range_of_injective (he.injective.comp hg)).mono ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨⟨g m, rfl⟩, fun ⟨n, hn⟩ => hfg m n (he.injective hn).symm⟩
  obtain h₂ | ⟨θ, hθ⟩ := charZero_or_exists_transcendental hK
  · -- the natural numbers and the negative integers
    refine key (s := fun a => 1 + a) (f := fun n => (n : K)) (g := fun n => -((n : K) + 1)) (h₀ h₂)
      (definable_graph he.injective he.definable_add 1) Nat.cast_injective
      (fun n => by push_cast; ring) (fun m n hmn => ?_) fun m n hmn => ?_
    · exact_mod_cast add_right_cancel (neg_injective hmn)
    · have : ((m + 1 + n : ℕ) : K) = 0 := by
        push_cast
        linear_combination -hmn
      exact absurd (Nat.cast_eq_zero.1 this) (by omega)
  · -- the powers of `θ` with nonnegative and with negative exponents
    have hinj := injective_pow_of_transcendental hθ
    have hθ₀ : θ ≠ 0 := by
      rintro rfl
      exact absurd (hinj (a₁ := 1) (a₂ := 2) (by simp)) (by decide)
    refine key (s := fun a => θ * a) (f := fun n => θ ^ n) (g := fun n => (θ ^ (n + 1))⁻¹)
      (h₁ θ hθ) (definable_graph he.injective he.definable_mul θ) hinj (fun n => pow_succ' θ n)
      (fun m n hmn => ?_) fun m n hmn => ?_
    · exact Nat.succ_injective (hinj (inv_injective hmn))
    · have h₂ : θ ^ (m + 1 + n) = θ ^ 0 := by
        rw [pow_zero, pow_add, ← hmn, mul_inv_cancel₀ (pow_ne_zero _ hθ₀)]
      exact absurd (hinj h₂) (by omega)

/-- **A formula with the independence property, the strict order property and the tree property of
the second kind** (Corollary 3.1 of the paper). Let the field `K` be a definable subset of the
structure `M` with definable operations. Suppose that `K` is not locally finite and that some
uniformly definable family of finite subsets of `K` is cofinal. Then there is a formula `ψ(x, z)`
without parameters, where `x` is a single variable for elements of `K`, that has these three
properties. Moreover, every finite subset of `K` is defined by `ψ(x, b)` for some tuple `b`. -/
theorem exists_formula_patterns (he : IsDefinableRing L e) (hK : ¬IsLocallyFinite K)
    (h : HasCofinalFamilyOn L (range e)) : ∃ (N : ℕ) (ψ : L.Formula (Fin 1 ⊕ Fin N)),
      (∀ S ⊆ range e, S.Finite → ∃ b : Fin N → M, ∀ a,
        ψ.Realize (Sum.elim (fun _ => a) b) ↔ a ∈ S) ∧
      HasIndependencePropertyOn (range e) ψ ∧ HasStrictOrderPropertyOn (range e) ψ ∧
      HasTreePropertyTwoOn (range e) ψ := by
  obtain ⟨N, ψ, hψ⟩ := (he.arithmetic_of_hasCofinalFamilyOn hK h).1.exists_formula
  obtain ⟨D, -, -, -, -, hDe, hD, -⟩ := he.exists_definable_shift hK h
  have hψ' : ∀ S ⊆ range e, S.Finite → ∃ b : Fin N → M, ∀ a,
      ψ.Realize (Sum.elim (fun _ => a) b) ↔ a ∈ S := fun S hS hS' => hψ S ⟨hS', hS⟩
  exact ⟨N, ψ, hψ', patterns_of_finite (hD.mono hDe) hψ'⟩

/-- **The Grothendieck ring is zero** (Corollary 3.1 of the paper). Let the field `K` be a definable
subset of the structure `M` with definable operations. Suppose that `K` is not locally finite and
that some uniformly definable family of finite subsets of `K` is cofinal. Then the relations of the
Grothendieck ring of `M` generate the whole free abelian group over the definable sets. So the ring
is the zero ring. -/
theorem grothendieckRelations_eq_top (he : IsDefinableRing L e) (hK : ¬IsLocallyFinite K)
    (h : HasCofinalFamilyOn L (range e)) : grothendieckRelations L M = ⊤ := by
  obtain ⟨D, p, r, hD, hr, -, -, -, hp, h₁, h₂⟩ := he.exists_definable_shift hK h
  exact P0095.grothendieckRelations_eq_top hD hr hp h₁ h₂

end IsDefinableRing

end P0095
