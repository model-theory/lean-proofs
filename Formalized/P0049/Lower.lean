module

public import Formalized.Common.IndependenceProperty
public import Formalized.Common.OmegaStable
public import Formalized.P0049.Pattern
import Formalized.Common.ElementarilyEquivalentTuples
import Formalized.Common.OmegaStable.Orbits
import Formalized.P0103.TwoInconsistent
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Topology.MetricSpace.Polish

/-!
# Lower bounds: equalities, the independence property, and TP₂

Let `T` be a complete theory with infinite models, and let `κ ≤ λ` be infinite cardinals.

* `FirstOrder.Language.Theory.le_typeCount_self`: the formulas `x = a` show that `λ ≤ f_T(κ, λ)`.
* `FirstOrder.Language.Theory.HasIndependenceProperty.two_power_le_typeCount`: if some formula
  `φ(x; y)` has the independence property, then there are `κ` parameters such that the formulas
  `φ(x; aᵢ)` and `¬ φ(x; aᵢ)` can be prescribed independently. So `2 ^ κ ≤ f_T(κ, λ)`.
* `FirstOrder.Language.Theory.two_power_aleph0_le_typeCount`: if `T` is not ω-stable, then there are
  `2 ^ ℵ₀` types over some countable set. So `2 ^ ℵ₀ ≤ f_T(κ, λ)`.
* `FirstOrder.Language.Theory.HasTreePropertyTwo.power_le_typeCount`: if `T` has the tree property
  of the second kind, then there are a formula `ψ(x; y)` and an array of parameters with `κ` rows
  and `λ` columns such that the paths are consistent and any two formulas in a row are inconsistent.
  So `λ ^ κ ≤ f_T(κ, λ)`.
-/

public section

universe u v

open Cardinal Set

namespace FirstOrder.Language.Theory

variable {L : Language.{u, v}} {T : L.Theory} {kap lam : Cardinal.{max u v}}

/-- There is a function into the natural numbers that is injective on a given finite set. -/
theorem exists_injOn_nat {X : Type*} (W : Finset X) : ∃ f : X → ℕ, InjOn f W := by
  classical
  refine ⟨fun x => if h : x ∈ W then W.equivFin ⟨x, h⟩ else 0, fun x hx y hy hxy => ?_⟩
  simp only [Finset.mem_coe] at hx hy
  simpa [hx, hy, Fin.val_inj] using hxy

/-- Let `Φ k`, for `k ∈ K`, be formulas with parameters, and let `g` be an injective family of
functions from `K` to the truth values such that for every member of `g` finitely many of the
formulas can have the prescribed truth values. Then `f_T(κ, λ)` is at least the size of the
family. -/
theorem le_typeCount_of_bool {𝕄 : Type (max u v)} [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T]
    (hlam : ℵ₀ ≤ lam) (h𝕄 : lam ≤ #𝕄) {n : ℕ} {K : Type (max u v)} (hK : #K ≤ kap)
    (hle : kap ≤ lam) {m : K → ℕ} (Φ : ∀ k, L.Formula (Fin n ⊕ Fin (m k)))
    (d : ∀ k, Fin (m k) → 𝕄) {I : Type (max u v)} {g : I → K → Bool}
    (hg : Function.Injective g) (h : ∀ i (F : Finset K), ∃ x : Fin n → 𝕄, ∀ k ∈ F,
      (Φ k).Realize (Sum.elim x (d k)) ↔ g i k = true) : #I ≤ T.typeCount kap lam := by
  classical
  refine le_typeCount (T := T) (Q := K × Bool) (V := K) (r := Prod.fst)
    (Φ := fun q => if q.2 then Φ q.1 else (Φ q.1).not) hlam h𝕄 (hK.trans hle) d
    (fun i => range fun k => (k, g i k)) (fun i => mk_range_le.trans hK) (fun i F hF => ?_)
    fun i j hij => ?_
  · obtain ⟨x, hx⟩ := h i (F.image Prod.fst)
    refine ⟨x, fun q hq => ?_⟩
    obtain ⟨k, rfl⟩ := hF hq
    have := hx k (Finset.mem_image_of_mem Prod.fst hq)
    dsimp only
    split_ifs with h
    exacts [this.2 h, fun h' => h (this.1 h')]
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 (hg.ne hij)
    refine ⟨{(k, g i k), (k, g j k)}, ?_, fun ⟨x, hx⟩ => ?_⟩
    · rw [Finset.coe_insert, Finset.coe_singleton, insert_subset_iff, singleton_subset_iff]
      exact ⟨.inl ⟨k, rfl⟩, .inr ⟨k, rfl⟩⟩
    · have h₁ := hx (k, g i k) (by simp)
      have h₂ := hx (k, g j k) (by simp)
      rcases hi : g i k with _ | _ <;> rcases hj : g j k with _ | _ <;> simp_all

section

variable (hT : T.IsComplete)
  (hinf : ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T], Infinite M)

include hT hinf

/-- The formulas `x = a`, for `λ` different elements `a`, show that `λ ≤ f_T(κ, λ)`. -/
theorem le_typeCount_self (hkap : 1 ≤ kap) (hlam : ℵ₀ ≤ lam) : lam ≤ T.typeCount kap lam := by
  classical
  obtain ⟨M⟩ := hT.1
  obtain ⟨𝕄, _, _, _, -, κ, _, _, -, h𝕄⟩ := exists_bigMonster_extension hinf M lam
  obtain ⟨e⟩ : #lam.out ≤ #𝕄 := by rwa [mk_out]
  let Φ (q : lam.out) : L.Formula (Fin 1 ⊕ Fin 1) :=
    (Term.var (Sum.inl 0)).equal (Term.var (Sum.inr 0))
  have hΦ (q : lam.out) (x y : Fin 1 → 𝕄) : (Φ q).Realize (Sum.elim x y) ↔ x 0 = y 0 := by
    simp [Φ, Formula.realize_equal]
  have key := le_typeCount (T := T) (Q := lam.out) (V := lam.out) (m := fun _ => 1) (r := id)
    (Φ := Φ) (kap := kap) hlam h𝕄 (mk_out _).le (fun a _ => e a) (fun a => {a})
    (fun a => by rwa [mk_singleton]) (fun a F hF => ⟨fun _ => e a, fun q hq => ?_⟩)
    fun a b hab => ⟨{a, b}, by simp [insert_subset_iff], fun ⟨x, hx⟩ => hab (e.injective ?_)⟩
  · rwa [mk_out] at key
  · rw [mem_singleton_iff.1 (hF hq)]
    exact (hΦ a _ _).2 rfl
  · exact ((hΦ a _ _).1 (hx a (by simp))).symm.trans ((hΦ b _ _).1 (hx b (by simp)))

/-- If some formula has the independence property, then `2 ^ κ ≤ f_T(κ, λ)`. -/
theorem HasIndependenceProperty.two_power_le_typeCount {a b : ℕ} {φ : L.Formula (Fin a ⊕ Fin b)}
    (hφ : T.HasIndependenceProperty φ) (hkap : ℵ₀ ≤ kap) (hle : kap ≤ lam) :
    2 ^ kap ≤ T.typeCount kap lam := by
  classical
  obtain ⟨M⟩ := hT.1
  obtain ⟨𝕄, _, _, _, -, κ, _, _, hκ, h𝕄⟩ := exists_bigMonster_extension hinf M lam
  have hK : SmallerThan κ kap.out := .of_mk_lt (by rw [mk_out]; exact hle.trans_lt hκ)
  let Φ (q : kap.out × Bool) : L.Formula (Fin a ⊕ Fin b) := if q.2 then φ else φ.not
  let S (f : kap.out → Bool) : Set (kap.out × Bool) := range fun k => (k, f k)
  obtain ⟨d, hd, -⟩ := exists_params (Q := kap.out × Bool) (V := kap.out) (m := fun _ => b)
    (r := Prod.fst) (Φ := Φ) hT (𝕄 := 𝕄) {F | ∃ f, ↑F ⊆ S f} ∅ fun 𝒜₀ ℬ₀ h𝒜₀ hℬ₀ => by
      -- the finitely many rows that occur
      obtain ⟨t, ht⟩ : ∃ t : Finset kap.out, ∀ F ∈ 𝒜₀, ∀ q ∈ F, q.1 ∈ t :=
        ⟨𝒜₀.biUnion fun F => F.image Prod.fst, fun F hF q hq =>
          Finset.mem_biUnion.2 ⟨F, hF, Finset.mem_image_of_mem Prod.fst hq⟩⟩
      obtain ⟨N, _, _, _, c, hc⟩ := hφ t.card
      refine ⟨N, inferInstance, inferInstance, inferInstance, fun k => if h : k ∈ t then
        c (t.equivFin ⟨k, h⟩) else fun _ => Classical.arbitrary N, fun F hF => ?_,
        fun F hF => (hℬ₀ hF).elim⟩
      obtain ⟨f, hf⟩ := h𝒜₀ hF
      obtain ⟨x, hx⟩ := hc {i | f (t.equivFin.symm i) = true}
      refine ⟨x, fun q hq => ?_⟩
      obtain ⟨k, rfl⟩ := hf hq
      have hk : k ∈ t := ht F hF _ hq
      have := hx (t.equivFin ⟨k, hk⟩)
      rw [mem_ofPred_eq, _root_.Equiv.symm_apply_apply] at this
      simp only [Φ, hk, dite_true]
      split_ifs with h
      · exact this.2 h
      · exact fun h' => h (this.1 h')
  have key := le_typeCount_of_bool (T := T) (hkap.trans hle) h𝕄 (mk_out _).le hle (fun _ => φ) d
    (I := kap.out → Bool) (g := id) Function.injective_id fun f F => by
      obtain ⟨x, hx⟩ := hd (F.image fun k => (k, f k)) ⟨f, by
        rw [Finset.coe_image]
        rintro _ ⟨k, -, rfl⟩
        exact ⟨k, rfl⟩⟩
      refine ⟨x, fun k hk => ?_⟩
      have := hx (k, f k) (Finset.mem_image_of_mem _ hk)
      rcases hf : f k with _ | _ <;> simp_all [Φ]
  rwa [mk_arrow, mk_bool, mk_out, lift_id'.{0, max u v}, lift_two] at key

/-- If `T` has the tree property of the second kind, then `f_T(κ, λ)` is at least `λ ^ κ`, which is
the largest possible value. -/
theorem HasTreePropertyTwo.power_le_typeCount {a b : ℕ} {φ : L.Formula (Fin a ⊕ Fin b)}
    (hφ : T.HasTreePropertyTwo φ) (hkap : ℵ₀ ≤ kap) (hle : kap ≤ lam) :
    lam ^ kap ≤ T.typeCount kap lam := by
  classical
  obtain ⟨M⟩ := hT.1
  have hlam := hkap.trans hle
  obtain ⟨𝕄, _, _, _, -, κ, _, _, hκ, h𝕄⟩ := exists_bigMonster_extension hinf M lam
  have hK : SmallerThan κ kap.out := .of_mk_lt (by rw [mk_out]; exact hle.trans_lt hκ)
  have hΛ : SmallerThan κ lam.out := .of_mk_lt (by rwa [mk_out])
  obtain ⟨m, ψ, hψ⟩ := hφ.exists_isArray_two
  let S (f : kap.out → lam.out) : Set (kap.out × lam.out) := range fun k => (k, f k)
  obtain ⟨d, hd, hd'⟩ := exists_params (Q := kap.out × lam.out) (V := kap.out × lam.out)
    (m := fun _ => m) (r := id) (Φ := fun _ => ψ) hT (𝕄 := 𝕄) {F | ∃ f, ↑F ⊆ S f}
    {F | ∃ k i j, i ≠ j ∧ F = {(k, i), (k, j)}} fun 𝒜₀ ℬ₀ h𝒜₀ hℬ₀ => by
      -- the finitely many rows and columns that occur
      obtain ⟨t, ht⟩ : ∃ t : Finset kap.out, ∀ F ∈ 𝒜₀ ∪ ℬ₀, ∀ q ∈ F, q.1 ∈ t :=
        ⟨(𝒜₀ ∪ ℬ₀).biUnion fun F => F.image Prod.fst, fun F hF q hq =>
          Finset.mem_biUnion.2 ⟨F, hF, Finset.mem_image_of_mem Prod.fst hq⟩⟩
      obtain ⟨code, hcode⟩ := exists_injOn_nat (ℬ₀.biUnion fun F => F.image Prod.snd)
      obtain ⟨N, _, _, _, c, -, hc, hc'⟩ := hψ t.card
      refine ⟨N, inferInstance, inferInstance, inferInstance, fun q => if h : q.1 ∈ t then
        c (t.equivFin ⟨q.1, h⟩) (code q.2) else fun _ => Classical.arbitrary N, fun F hF => ?_,
        fun F hF => ?_⟩
      · obtain ⟨f, hf⟩ := h𝒜₀ hF
        obtain ⟨x, hx⟩ := hc' fun i => code (f (t.equivFin.symm i))
        refine ⟨x, fun q hq => ?_⟩
        obtain ⟨k, rfl⟩ := hf hq
        have hk : k ∈ t := ht F (Finset.mem_union_left _ hF) _ hq
        simpa [hk] using hx (t.equivFin ⟨k, hk⟩)
      · obtain ⟨k, i, j, hij, rfl⟩ := hℬ₀ hF
        have hk : k ∈ t := ht _ (Finset.mem_union_right _ hF) (k, i) (Finset.mem_insert_self _ _)
        have hne : code i ≠ code j := fun h => hij (hcode
          (Finset.mem_biUnion.2 ⟨_, hF, Finset.mem_image_of_mem Prod.snd
            (Finset.mem_insert_self (k, i) _)⟩)
          (Finset.mem_biUnion.2 ⟨_, hF, Finset.mem_image_of_mem Prod.snd
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self (k, j)))⟩) h)
        rintro ⟨x, hx⟩
        refine hc (t.equivFin ⟨k, hk⟩) {code i, code j} (Finset.card_pair hne) ⟨x, fun l hl => ?_⟩
        rcases Finset.mem_insert.1 hl with rfl | hl
        · simpa [hk] using hx (k, i) (by simp)
        · rw [Finset.mem_singleton.1 hl]
          simpa [hk] using hx (k, j) (by simp)
  have key := le_typeCount (T := T) (kap := kap) (Φ := fun _ => ψ) hlam h𝕄 (by
      rw [mk_prod, lift_id, lift_id, mk_out, mk_out]
      exact mul_le_of_le hlam hle le_rfl) d S (fun f => mk_range_le.trans (mk_out _).le)
    (fun f F hF => hd F ⟨f, hF⟩) fun f g hfg => by
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hfg
      refine ⟨{(k, f k), (k, g k)}, ?_, hd' _ ⟨k, f k, g k, hk, rfl⟩⟩
      rw [Finset.coe_insert, Finset.coe_singleton, insert_subset_iff, singleton_subset_iff]
      exact ⟨.inl ⟨k, rfl⟩, .inr ⟨k, rfl⟩⟩
  rwa [mk_arrow, lift_id, lift_id, mk_out, mk_out] at key

omit hT in
/-- If `T` is not ω-stable, then `2 ^ ℵ₀ ≤ f_T(κ, λ)`. Indeed, over some countable set `A` there are
uncountably many complete types. They correspond to the points of a closed subset of the space
`2 ^ Q`, where `Q` is the countable set of all formulas with parameters from `A`. So there are
`2 ^ ℵ₀` of them. -/
theorem two_power_aleph0_le_typeCount (hL : L.card ≤ ℵ₀) (h : ¬ T.IsOmegaStable)
    (hkap : ℵ₀ ≤ kap) (hle : kap ≤ lam) : 2 ^ (ℵ₀ : Cardinal.{max u v}) ≤ T.typeCount kap lam := by
  classical
  simp only [IsOmegaStable, not_forall] at h
  obtain ⟨M, _, _, _, A, hA, n, hn⟩ := h
  have := hA.to_subtype
  obtain ⟨𝕄, _, _, _, f, κ, _, _, hκ, h𝕄⟩ := exists_bigMonster_extension hinf M lam
  let Q : Type (max u v) := L[[A]].Formula (Fin n)
  have hQ : #Q ≤ ℵ₀ := (mk_formula_withConstants_le A n).trans
    (max_le le_rfl (max_le mk_le_aleph0 hL))
  have : Countable Q := mk_le_aleph0_iff.1 hQ
  -- every formula depends on finitely many parameters
  have hfin (q : Q) : ∃ (m : ℕ) (ψ : L.Formula (Fin n ⊕ Fin m)) (c : Fin m → M),
      ∀ x : Fin n → M, ψ.Realize (Sum.elim x c) ↔ Formula.Realize q x := by
    obtain ⟨r, m, g, h, φ, -, -, hφ⟩ := Formula.exists_fin_sum (Formula.constantsToVars q)
    refine ⟨r, φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ h)), fun i => g i, fun x => ?_⟩
    rw [← Formula.realize_constantsToVars, hφ, Formula.realize_relabel, Sum.comp_elim]
    rfl
  choose m ψ c hc using hfin
  -- the closed set of the complete types
  let C : Set (Q → Bool) := {S | ∀ F : Finset Q, ∃ x : Fin n → M, ∀ q ∈ F,
    Formula.Realize q x ↔ S q = true}
  have hC : IsClosed C := by
    have : C = ⋂ F : Finset Q, (fun (S : Q → Bool) (q : F) => S q) ⁻¹'
        {S | ∃ x : Fin n → M, ∀ q : F, Formula.Realize q.1 x ↔ S q = true} := by
      ext S
      simp [C]
    rw [this]
    exact isClosed_iInter fun F => (isClosed_discrete _).preimage
      (continuous_pi fun q => continuous_apply q.1)
  have hC' : ¬ C.Countable := by
    intro hC'
    have := hC'.to_subtype
    refine hn (Function.Injective.countable (f := fun p =>
      (⟨fun q => decide (Formula.equivSentence q ∈ p), fun F => ?_⟩ : C)) fun p q hpq => ?_)
    · obtain ⟨N, v, rfl⟩ := (L[[A]].completeTheory M).exists_modelType_is_realized_in p
      have hMN : M ≅[L[[A]]] N :=
        (completeTheory.isComplete L[[A]] M).models_elementarily_equivalent M N
      obtain ⟨x, hx⟩ := hMN.exists_forall_realize_iff (fun q : F => q.1) v
      refine ⟨x, fun q hq => ?_⟩
      rw [decide_eq_true_iff, CompleteType.formula_mem_typeOf]
      exact hx ⟨q, hq⟩
    · refine SetLike.ext fun ψ => ?_
      obtain ⟨φ, rfl⟩ := Formula.equivSentence.surjective ψ
      have := congrFun (congrArg Subtype.val hpq) φ
      simpa using this
  have : PolishSpace (Q → Bool) := ⟨⟩
  obtain ⟨g, hgC, -, hg⟩ := hC.exists_nat_bool_injection_of_not_countable hC'
  have key := le_typeCount_of_bool (T := T) (hkap.trans hle) h𝕄 (hQ.trans hkap) hle ψ
    (fun q i => f (c q i)) (I := ULift.{max u v} (ℕ → Bool)) (g := fun i => g i.down)
    (hg.comp ULift.down_injective) fun i F => by
      obtain ⟨x, hx⟩ := hgC (mem_range_self i.down) F
      refine ⟨f ∘ x, fun q hq => ?_⟩
      rw [show Sum.elim (f ∘ x) (fun i => f (c q i)) = f ∘ Sum.elim x (c q) from
        (Sum.comp_elim _ _ _).symm, f.map_formula, hc]
      exact hx q hq
  rw [mk_uLift, mk_arrow, mk_bool, mk_nat] at key
  simpa using key

end

end FirstOrder.Language.Theory
