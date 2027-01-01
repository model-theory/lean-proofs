module

public import Formalized.Common.VCMinimal
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.ModelTheory.Order
public import Mathlib.Tactic.Ring

/-!
# First facts on VC-minimality, VC-density and dp-minimality

The definitions are in `Formalized.Common.VCMinimal`.

* `FirstOrder.Language.Theory.isDpMinimal_of_hasVCDensityLE_one`: if every formula `φ(x; y)` in a
  single variable `x` has VC-density at most one, then the theory is dp-minimal. In particular,
  every theory with low VC-density is dp-minimal
  (`FirstOrder.Language.Theory.HasLowVCDensity.isDpMinimal`). See the proof of Proposition 3.2 in
  A. Dolich, J. Goodrick and D. Lippel, *Dp-minimality: basic facts and examples*, Notre Dame
  J. Formal Logic 52 (2011).
* `FirstOrder.Language.IsConvexlyOrderable.exists_ncard_range_typeOver_le`: in a convexly orderable
  structure, there are at most `K * |B|` types over a finite nonempty set `B` in a formula `φ(x; y)`
  in a single variable `x`, where the constant `K` depends only on `φ`. So every convexly orderable
  theory is dp-minimal (`FirstOrder.Language.Theory.IsConvexlyOrderable.isDpMinimal`). These are
  Proposition 2.8 and Corollary 2.9 of V. Guingona and M. C. Laskowski, *On VC-minimal theories and
  variants*, Arch. Math. Logic 52 (2013).
* `FirstOrder.Language.Theory.exists_not_isDpMinimal`,
  `FirstOrder.Language.Theory.exists_not_isConvexlyOrderable`: these three notions are not trivial.
  The theory of the product order on `ℕ × ℕ` is not dp-minimal. So it does not have low VC-density,
  and it is not convexly orderable.
* `FirstOrder.Language.Theory.isVCMinimal_of_finite_or_finite_compl`: if all definable sets in one
  variable are finite or cofinite, as in a strongly minimal theory, then the theory is VC-minimal.
  As an example, every theory in the language without symbols is VC-minimal
  (`FirstOrder.Language.Theory.isVCMinimal_of_empty`). This also checks that the definitions of
  VC-minimal and of weakly VC-minimal theories are not too strong.
* `FirstOrder.Language.Formula.definable₁_unarySet`: the instances of a formula in a single variable
  are definable sets.
* `FirstOrder.Language.Formula.finite_range_typeOver`, `Set.ncard_range_le_of_factorsThrough`,
  `Set.exists_position_of_ordConnected`: tools for counting types over finite sets.
-/

@[expose] public section

universe u v w

/-- If a function `f` factors through a function to a finite type `γ`, then `f` has at most as many
values as `γ` has elements. -/
theorem Set.ncard_range_le_of_factorsThrough {α β γ : Type*} [Finite γ] {f : α → β} {g : α → γ}
    (h : Function.FactorsThrough f g) : (Set.range f).ncard ≤ Nat.card γ := by
  obtain ⟨e, he⟩ : ∃ e : Set.range f → γ, Function.Injective e := by
    choose a ha using fun y : Set.range f => y.2
    exact ⟨fun y => g (a y), fun y z hyz => Subtype.ext ((ha y).symm.trans ((h hyz).trans (ha z)))⟩
  exact Nat.card_le_card_of_injective e he

/-- **Finitely many convex sets divide a linear order into few parts.** Let `E` be a finite set of
convex subsets of a linear order. One can assign one of `2 * |E| + 1` numbers to every point such
that two points with the same number lie in the same members of `E`.

The number of `x` is the number of members of `E` that begin at or before `x` plus the number of
members of `E` that end before `x`. Both summands can only grow with `x`. So if two points have the
same number, then the same sets have begun, and the same sets have ended. -/
theorem Set.exists_position_of_ordConnected {X : Type*} [LinearOrder X] (E : Finset (Set X))
    (hE : ∀ C ∈ E, C.OrdConnected) :
    ∃ pos : X → Fin (2 * E.card + 1), ∀ x y, pos x = pos y → ∀ C ∈ E, (x ∈ C ↔ y ∈ C) := by
  classical
  let begun (x : X) : Finset (Set X) := E.filter fun C => ∃ y ∈ C, y ≤ x
  let ended (x : X) : Finset (Set X) := E.filter fun C => ∀ y ∈ C, y < x
  have hbegun {x y : X} (h : x ≤ y) : begun x ⊆ begun y :=
    Finset.monotone_filter_right _ fun C _ ⟨z, hz, hzx⟩ => ⟨z, hz, hzx.trans h⟩
  have hended {x y : X} (h : x ≤ y) : ended x ⊆ ended y :=
    Finset.monotone_filter_right _ fun C _ hC z hz => (hC z hz).trans_le h
  have hmem (x : X) (C : Set X) (hC : C ∈ E) : x ∈ C ↔ C ∈ begun x ∧ C ∉ ended x := by
    simp only [begun, ended, Finset.mem_filter, hC, true_and, not_forall, not_lt, exists_prop]
    exact ⟨fun hx => ⟨⟨x, hx, le_rfl⟩, ⟨x, hx, le_rfl⟩⟩,
      fun ⟨⟨y, hy, hyx⟩, ⟨z, hz, hxz⟩⟩ => (hE C hC).out hy hz ⟨hyx, hxz⟩⟩
  have hlt (x : X) : (begun x).card + (ended x).card < 2 * E.card + 1 := by
    have h₁ : (begun x).card ≤ E.card := Finset.card_filter_le _ _
    have h₂ : (ended x).card ≤ E.card := Finset.card_filter_le _ _
    omega
  refine ⟨fun x => ⟨_, hlt x⟩, fun x y hxy => ?_⟩
  wlog hle : x ≤ y generalizing x y
  · exact fun C hC => (this y x hxy.symm (le_of_not_ge hle) C hC).symm
  have h : (begun x).card + (ended x).card = (begun y).card + (ended y).card :=
    congrArg Fin.val hxy
  have h₁ := Finset.card_le_card (hbegun hle)
  have h₂ := Finset.card_le_card (hended hle)
  have h₃ : begun x = begun y := Finset.eq_of_subset_of_card_le (hbegun hle) (by omega)
  have h₄ : ended x = ended y := Finset.eq_of_subset_of_card_le (hended hle) (by omega)
  exact fun C hC => by rw [hmem x C hC, hmem y C hC, h₃, h₄]

namespace FirstOrder.Language

variable {L : Language.{u, v}}

namespace Formula

variable {α β : Type*} {M : Type w} [L.Structure M]

/-- Over a finite set there are only finitely many types in one formula. -/
theorem finite_range_typeOver (φ : L.Formula (α ⊕ β)) {B : Set (β → M)} (hB : B.Finite) :
    (Set.range (φ.typeOver B)).Finite :=
  hB.powerset.subset (Set.range_subset_iff.2 fun _ => Set.sep_subset _ _)

/-- The instances of a formula in a single variable are definable sets. -/
theorem definable₁_unarySet (φ : L.Formula (Fin 1 ⊕ β)) (b : β → M) :
    (Set.univ : Set M).Definable₁ L (φ.unarySet b) := by
  refine Set.definable_iff_exists_formula_sum.2
    ⟨φ.relabel (Sum.elim .inr fun i => .inl ⟨b i, Set.mem_univ _⟩), ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, mem_unarySet, realize_relabel]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  rcases i with i | i
  · simp [Subsingleton.elim i 0]
  · rfl

end Formula

/-! ### Convexly orderable structures -/

/-- **Types in a convexly orderable structure.** Let `φ(x; y)` be a formula in a single variable
`x`, and let `M` be a convexly orderable structure. Then there is a constant `K` such that there are
at most `K * |B|` types over `B` in the formula `φ`, for every finite nonempty set `B` of tuples.
This is Proposition 2.8 of the paper of Guingona and Laskowski for one structure: if every instance
of `φ` is a union of at most `K₀` convex sets, then the instances with parameters in `B` are unions
of members of a set of at most `K₀ * |B|` convex sets, which divide `M` into at most
`2 * K₀ * |B| + 1` parts. -/
theorem IsConvexlyOrderable.exists_ncard_range_typeOver_le {M : Type w} [L.Structure M]
    (h : L.IsConvexlyOrderable M) {n : ℕ} (φ : L.Formula (Fin 1 ⊕ Fin n)) :
    ∃ K : ℕ, ∀ B : Finset (Fin n → M), B.Nonempty →
      (Set.range (φ.typeOver (M := M) B)).ncard ≤ K * B.card := by
  classical
  obtain ⟨_, h⟩ := h
  obtain ⟨K₀, hK₀⟩ := h n φ
  choose 𝒞 hcard hconvex hunion using hK₀
  refine ⟨2 * K₀ + 1, fun B hB => ?_⟩
  obtain ⟨pos, hpos⟩ := Set.exists_position_of_ordConnected (B.biUnion 𝒞) fun C hC => by
    obtain ⟨b, -, hC⟩ := Finset.mem_biUnion.1 hC
    exact hconvex b C hC
  have h₁ : (Set.range (φ.typeOver (M := M) B)).ncard ≤
      Nat.card (Fin (2 * (B.biUnion 𝒞).card + 1)) := by
    refine Set.ncard_range_le_of_factorsThrough (g := fun a => pos (a 0)) fun a a' haa' => ?_
    ext b
    refine and_congr_right fun hb => ?_
    have key (a : Fin 1 → M) : φ.Realize (Sum.elim a b) ↔ a 0 ∈ φ.unarySet b := by
      rw [Formula.mem_unarySet, show ![a 0] = a from funext fun i => by
        rw [Subsingleton.elim i 0]; rfl]
    rw [key, key, hunion b]
    simp only [Set.mem_iUnion, exists_prop]
    exact exists_congr fun C => and_congr_right fun hC =>
      hpos _ _ haa' C (Finset.mem_biUnion.2 ⟨b, hb, hC⟩)
  have h₂ : (B.biUnion 𝒞).card ≤ B.card * K₀ :=
    Finset.card_biUnion_le_card_mul _ _ _ fun b _ => hcard b
  have h₃ : 1 ≤ B.card := hB.card_pos
  rw [Nat.card_fin] at h₁
  nlinarith

namespace Theory

/-! ### VC-density and dp-minimality -/

/-- The next theorem for one structure `M`: if for every formula `φ(x; y)` in a single variable `x`
the number of types over `B` in the formula `φ` is at most linear in `|B|`, then `M` does not
contain a pattern as in the definition of dp-minimal theories. -/
private theorem not_pattern_of_ncard_le {M : Type w} [L.Structure M]
    (h : ∀ (n : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin n)), ∃ K : ℕ, ∀ B : Finset (Fin n → M),
      B.Nonempty → (Set.range (φ.typeOver (M := M) B)).ncard ≤ K * B.card) {m n : ℕ}
    (φ : L.Formula (Fin 1 ⊕ Fin m)) (ψ : L.Formula (Fin 1 ⊕ Fin n)) (b : ℕ → Fin m → M)
    (c : ℕ → Fin n → M) :
    ¬ ∀ i j, ∃ a : M, (∀ k, a ∈ φ.unarySet (b k) ↔ k = i) ∧ ∀ l, a ∈ ψ.unarySet (c l) ↔ l = j := by
  classical
  intro H
  choose a ha hc using H
  let θ : L.Formula (Fin 1 ⊕ Fin (m + n)) :=
    φ.relabel (Sum.map id (Fin.castAdd n)) ⊔ ψ.relabel (Sum.map id (Fin.natAdd m))
  have hθ : ∀ (x : M) (y : Fin m → M) (z : Fin n → M),
      θ.Realize (Sum.elim ![x] (Fin.append y z)) ↔ x ∈ φ.unarySet y ∨ x ∈ ψ.unarySet z := by
    intro x y z
    have h₁ : Fin.append y z ∘ Fin.castAdd n = y := funext fun i => Fin.append_left y z i
    have h₂ : Fin.append y z ∘ Fin.natAdd m = z := funext fun i => Fin.append_right y z i
    simp only [θ, Formula.realize_sup, Formula.realize_relabel, Sum.elim_comp_map, h₁, h₂,
      Function.comp_id, Formula.mem_unarySet]
  obtain ⟨K, hK⟩ := h (m + n) θ
  let N := 2 * K + 1
  let B : Finset (Fin (m + n) → M) :=
    (Finset.range N).image (fun k => Fin.append (b k) (c N)) ∪
      (Finset.range N).image (fun l => Fin.append (b N) (c l))
  have hB : B.card ≤ 2 * N := by
    refine (Finset.card_union_le _ _).trans ?_
    have h₁ := Finset.card_image_le (s := Finset.range N) (f := fun k => Fin.append (b k) (c N))
    have h₂ := Finset.card_image_le (s := Finset.range N) (f := fun l => Fin.append (b N) (c l))
    rw [Finset.card_range] at h₁ h₂
    omega
  have hbB : ∀ k < N, Fin.append (b k) (c N) ∈ B := fun k hk =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hk))
  have hcB : ∀ l < N, Fin.append (b N) (c l) ∈ B := fun l hl =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hl))
  have h₁ : N * N ≤ (Set.range (θ.typeOver (M := M) B)).ncard := by
    rw [← Finset.card_range N, ← Finset.card_product, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun p : ℕ × ℕ => θ.typeOver B ![a p.1 p.2])
      (fun p _ => ⟨_, rfl⟩) ?_ (θ.finite_range_typeOver B.finite_toSet)
    rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' (heq : θ.typeOver B ![a i j] = θ.typeOver B ![a i' j'])
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hij hij'
    have h₁ : Fin.append (b i) (c N) ∈ θ.typeOver B ![a i' j'] :=
      heq ▸ ⟨hbB i hij.1, (hθ _ _ _).2 (.inl ((ha i j i).2 rfl))⟩
    have h₂ : Fin.append (b N) (c j) ∈ θ.typeOver B ![a i' j'] :=
      heq ▸ ⟨hcB j hij.2, (hθ _ _ _).2 (.inr ((hc i j j).2 rfl))⟩
    have h₃ := (hθ _ _ _).1 h₁.2
    have h₄ := (hθ _ _ _).1 h₂.2
    rw [ha, hc] at h₃ h₄
    simp only [Prod.mk.injEq]
    omega
  have h₂ : N * N ≤ 2 * K * N :=
    calc N * N ≤ K * B.card := h₁.trans (hK B ⟨_, hbB 0 (Nat.succ_pos _)⟩)
      _ ≤ K * (2 * N) := Nat.mul_le_mul_left K hB
      _ = 2 * K * N := by ring
  have h₃ := Nat.le_of_mul_le_mul_right h₂ (Nat.succ_pos _)
  omega

/-- If every formula `φ(x; y)` in a single variable `x` has VC-density at most one, then the theory
is dp-minimal.

Suppose that `φ(x; y)`, `ψ(x; z)`, `bᵢ` and `cⱼ` contradict dp-minimality, and let `aᵢⱼ` satisfy
`φ(x; bₖ)` exactly for `k = i` and `ψ(x; cₗ)` exactly for `l = j`. For `N ≥ 1`, consider the formula
`φ(x; y) ∨ ψ(x; z)` and the `2 * N` tuples `(bₖ, c_N)` and `(b_N, cₗ)` with `k, l < N`. The elements
`aᵢⱼ` with `i, j < N` have pairwise different types over them. So there are at least `N ^ 2` types
over at most `2 * N` tuples, which is too much for large `N`. -/
theorem isDpMinimal_of_hasVCDensityLE_one {T : L.Theory}
    (h : ∀ (n : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin n)), T.HasVCDensityLE φ 1) : T.IsDpMinimal :=
  fun M _ _ _ _ _ => not_pattern_of_ncard_le fun n φ =>
    (h n φ).imp fun _ hK B hB => by simpa only [pow_one] using hK M B hB

/-- **Theories with low VC-density are dp-minimal.** -/
theorem HasLowVCDensity.isDpMinimal {T : L.Theory} (h : T.HasLowVCDensity) : T.IsDpMinimal :=
  isDpMinimal_of_hasVCDensityLE_one fun n φ => h 1 n φ

/-- **Convexly orderable theories are dp-minimal.** This is Corollary 2.9 of the paper of Guingona
and Laskowski. -/
theorem IsConvexlyOrderable.isDpMinimal {T : L.Theory} (h : T.IsConvexlyOrderable) :
    T.IsDpMinimal :=
  fun M _ _ _ _ _ => not_pattern_of_ncard_le fun _ φ => (h M).exists_ncard_range_typeOver_le φ

/-- There is a complete theory that is not dp-minimal and does not have low VC-density: the theory
of the product order on `ℕ × ℕ`. The formula `y₁ ≤ x ∧ ¬ y₂ ≤ x` with the parameters `(k, 0)` and
`(k + 1, 0)` says that the first coordinate of `x` is `k`, and with the parameters `(0, l)` and
`(0, l + 1)` it says that the second coordinate of `x` is `l`. -/
theorem exists_not_isDpMinimal :
    ∃ T : Language.order.Theory, T.IsComplete ∧ ¬ T.IsDpMinimal ∧ ¬ T.HasLowVCDensity := by
  let _ : Language.order.Structure (ℕ × ℕ) := orderStructure _
  have : Language.order.OrderedStructure (ℕ × ℕ) := ⟨fun _ => Iff.rfl⟩
  let φ : Language.order.Formula (Fin 1 ⊕ Fin 2) :=
    Term.le (.var (.inl (.inr 0))) (.var (.inl (.inl 0))) ⊓
      ∼(Term.le (.var (.inl (.inr 1))) (.var (.inl (.inl 0))))
  have hφ : ∀ a b c : ℕ × ℕ, a ∈ φ.unarySet ![b, c] ↔ b ≤ a ∧ ¬ c ≤ a := fun a b c => by
    simp [φ, Formula.Realize]
  have h : ¬ (Language.order.completeTheory (ℕ × ℕ)).IsDpMinimal := fun h =>
    h (ℕ × ℕ) 2 2 φ φ (fun k => ![(k, 0), (k + 1, 0)]) (fun l => ![(0, l), (0, l + 1)]) fun i j =>
      ⟨(i, j), fun k => by simp only [hφ, Prod.mk_le_mk]; omega,
        fun l => by simp only [hφ, Prod.mk_le_mk]; omega⟩
  exact ⟨_, completeTheory.isComplete _ _, h, mt HasLowVCDensity.isDpMinimal h⟩

/-- There is a complete theory that is not convexly orderable: the theory of the product order on
`ℕ × ℕ`. -/
theorem exists_not_isConvexlyOrderable :
    ∃ T : Language.order.Theory, T.IsComplete ∧ ¬ T.IsConvexlyOrderable :=
  let ⟨T, hT, h, _⟩ := exists_not_isDpMinimal
  ⟨T, hT, mt IsConvexlyOrderable.isDpMinimal h⟩

/-! ### Theories in which definable sets are finite or cofinite -/

/-- If in all models of `T` the definable sets in one variable are finite or cofinite, for example
if `T` is strongly minimal, then `T` is VC-minimal. The family consists of the formula `x = z`. -/
theorem isVCMinimal_of_finite_or_finite_compl {T : L.Theory}
    (h : ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (D : Set M),
      (Set.univ : Set M).Definable₁ L D → D.Finite ∨ Dᶜ.Finite) : T.IsVCMinimal := by
  let ε : L.Formula (Fin 1 ⊕ Fin 1) := (Term.var (.inl 0)).equal (.var (.inr 0))
  have hε : ∀ (M : Type (max u v)) [L.Structure M] (b : Fin 1 → M), ε.unarySet b = {b 0} := by
    intro M _ b
    ext a
    simp [ε, Formula.realize_equal]
  refine ⟨{⟨1, ε⟩}, fun M _ _ _ => ⟨?_, fun D hD => ?_⟩⟩
  · rintro _ rfl _ rfl b c ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩, -⟩
    simp only [hε, Set.mem_singleton_iff] at hx hx' hy hy'
    exact hy' (hy.trans (hx.symm.trans hx'))
  · have hF : ∀ F : Set M, F.Finite → F ∈ BooleanSubalgebra.closure
        {A : Set M | ∃ φ ∈ ({⟨1, ε⟩} : Set (Σ n : ℕ, L.Formula (Fin 1 ⊕ Fin n))),
          ∃ b : Fin φ.1 → M, A = φ.2.unarySet b} := by
      intro F hF
      induction F, hF using Set.Finite.induction_on with
      | empty => exact BooleanSubalgebra.bot_mem
      | @insert a F _ _ ih =>
        rw [Set.insert_eq]
        exact BooleanSubalgebra.sup_mem (BooleanSubalgebra.mem_closure_of_mem
          ⟨⟨1, ε⟩, rfl, fun _ => a, (hε M fun _ => a).symm⟩) ih
    obtain h | h := h M D hD
    · exact hF D h
    · exact BooleanSubalgebra.compl_mem_iff.1 (hF _ h)

/-- Every theory in the language without symbols is VC-minimal, for example the theory of infinite
sets. If a set is defined with parameters from the finite set `P`, then any two elements outside of
`P` can be exchanged by a permutation that fixes `P`. So the set or its complement is contained
in `P`. -/
theorem isVCMinimal_of_empty (T : Language.empty.Theory) : T.IsVCMinimal := by
  classical
  refine isVCMinimal_of_finite_or_finite_compl fun M _ _ _ D hD => ?_
  obtain ⟨P, -, hP⟩ := Set.definable_iff_finitely_definable.1 hD
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hP
  have hD' : ∀ a, a ∈ D ↔ φ.Realize (Sum.elim (↑) ![a]) := fun a => by
    simpa using Set.ext_iff.1 hφ ![a]
  have key : ∀ a b, a ∉ P → b ∉ P → a ∈ D → b ∈ D := by
    intro a b ha hb haD
    let e : M ≃[Language.empty] M := { Equiv.swap a b with
      map_fun' := fun f => nomatch f
      map_rel' := fun r => nomatch r }
    rw [hD', ← StrongHomClass.realize_formula e] at haD
    rw [hD']
    convert haD using 1
    funext i
    rcases i with ⟨c, hc⟩ | i
    · have hca : c ≠ a := fun h => ha (Finset.mem_coe.1 (h ▸ hc))
      have hcb : c ≠ b := fun h => hb (Finset.mem_coe.1 (h ▸ hc))
      exact (Equiv.swap_apply_of_ne_of_ne hca hcb).symm
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact (Equiv.swap_apply_left a b).symm
  by_cases h : ∃ a, a ∉ P ∧ a ∈ D
  · obtain ⟨a, ha, haD⟩ := h
    exact .inr (P.finite_toSet.subset fun b hb => by_contra fun hbP => hb (key a b ha hbP haD))
  · push Not at h
    exact .inl (P.finite_toSet.subset fun b hb => by_contra fun hbP => h b hbP hb)

end Theory

end FirstOrder.Language
