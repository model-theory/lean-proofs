module

public import Formalized.P0109.General.OMinimal.Components
public import Formalized.P0109.General.OMinimal.Powers
import Mathlib.Tactic.Group

/-!
# Commutative normal subgroups are central

Let `Q` be a definably connected tame group in an o-minimal expansion of a dense linear order
without endpoints. Suppose that `Q` has no nontrivial commutative definable normal subgroup without
elements of finite order. We show that every definable normal subgroup `P` of `Q` whose commutators
lie in the centre of `Q` is contained in the centre
(`IsTameSort.le_center_of_commutator_mem_center`).

First let `P` be commutative. For `g ∈ Q` the map `x ↦ g x g⁻¹ x⁻¹` is a homomorphism from `P` to
`P`. The main point is that its image has no elements of finite order
(`IsTameSort.commutator_eq_one_of_pow_eq_one`). The reason is the following. Finitely many of these
homomorphisms, for elements `g₁, …, gₙ`, give an embedding of `P / (P ∩ Z(Q))` into `Qⁿ`. The image
is a definable group without elements of finite order: if `x ^ j` is central, then all commutators
of `x` have an order that divides `j`, so there are only finitely many of them, and `x` is central
because `Q` is definably connected. Therefore the quotients of `P / (P ∩ Z(Q))` have no elements of
finite order either. The largest definable subgroup of `P` without elements of finite order is
normal in `Q`, so it is trivial, and `P` is central. In the general case the same argument shows
that the identity component of `P` is commutative.
-/

@[expose] public section

-- All statements are about o-minimal expansions of dense linear orders without endpoints.
set_option linter.unusedSectionVars false

open FirstOrder FirstOrder.Language Set

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]

/-! ### Powers and subgroups of tame groups -/

instance instDefinableMulPi {G : Type*} [Group G] [PlotSpace L M G] [DefinableMul L M G] {I : Type}
    [Finite I] : DefinableMul L M (I → G) :=
  ⟨.pi fun i => .mul_group ((DefinableOver.apply i).comp .fst) ((DefinableOver.apply i).comp .snd)⟩

variable {Q : Type w} [Group Q] [PlotSpace L M Q] [IsSort L M Q] [DefinableMul L M Q]

/-- Finite powers of tame groups are tame. -/
theorem IsTameSort.pi (hQ : IsTameSort L M Q) (I : Type) [Finite I] : IsTameSort L M (I → Q) := by
  obtain ⟨G, _, _, f, _, _, _, hf, hfD, hker⟩ := hQ
  refine ⟨I → G, inferInstance, inferInstance, f.compLeft I, inferInstance, inferInstance,
    inferInstance, hf.comp_left, .pi fun i => hfD.comp (.apply i), fun x hx hfin => ?_⟩
  obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  exact funext fun i => hker (x i) (congrFun hx i)
    (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, congrFun hxn i⟩)

/-- Definable subgroups of tame groups are tame. -/
theorem IsTameSort.subgroup (hQ : IsTameSort L M Q) {P : Subgroup Q}
    (hP : L.IsDefinableSetOver (univ : Set M) (P : Set Q)) :
    letI := subgroupPlots L M P; IsTameSort L M P := by
  let := subgroupPlots L M P
  obtain ⟨G, _, _, f, _, _, _, hf, hfD, hker⟩ := hQ
  have hP' : L.IsDefinableSetOver (univ : Set M) (P.comap f : Set G) := hP.comp hfD
  let := subgroupPlots L M (P.comap f)
  refine ⟨P.comap f, inferInstance, inferInstance, f.subgroupComap P, isSort_subgroupPlots hP',
    hasCoordinates_subgroupPlots, definableMul_subgroupPlots, ?_, ?_, ?_⟩
  · rintro ⟨q, hq⟩
    obtain ⟨g, rfl⟩ := hf q
    exact ⟨⟨g, hq⟩, rfl⟩
  · exact definableOver_comap_iff.2 (hfD.comp definableOver_subtype_val)
  · rintro ⟨x, hx⟩ hx' hfin
    exact Subtype.ext (hker x (congrArg Subtype.val hx') (Submonoid.isOfFinOrder_coe.2 hfin))

/-- In a commutative definable subgroup of a tame group there are only finitely many elements `x`
with `x ^ m = 1`. -/
theorem IsTameSort.finite_setOf_mem_pow_eq_one (hQ : IsTameSort L M Q) {P : Subgroup Q}
    (hP : L.IsDefinableSetOver (univ : Set M) (P : Set Q))
    (hcomm : ∀ x ∈ P, ∀ y ∈ P, x * y = y * x) {m : ℕ} (hm : m ≠ 0) :
    {x : Q | x ∈ P ∧ x ^ m = 1}.Finite := by
  let := subgroupPlots L M P
  have := isSort_subgroupPlots hP
  have := definableMul_subgroupPlots (L := L) (M := M) (H := P)
  have h := (hQ.subgroup hP).finite_setOf_pow_eq_one
    (fun x y => Subtype.ext (hcomm x x.2 y y.2)) hm
  refine (h.image Subtype.val).subset fun x hx => ⟨⟨x, hx.1⟩, Subtype.ext hx.2, rfl⟩

/-- Let finitely many definable homomorphisms `ψ i` from a group `R` to a tame group be given.
Suppose that the group `R / ⋂ ker (ψ i)` has no elements of finite order. Then its quotients by
definable normal subgroups have no elements of finite order. -/
theorem IsTameSort.mem_of_pow_mem_of_hom (hQ : IsTameSort L M Q) {R : Type*} [Group R]
    [PlotSpace L M R] [IsSort L M R] {I : Type} [Finite I] {ψ : I → R →* Q}
    (hψ : ∀ i, L.DefinableOver (univ : Set M) (ψ i))
    (htor : ∀ (x : R) (j : ℕ), j ≠ 0 → (∀ i, ψ i x ^ j = 1) → ∀ i, ψ i x = 1) {K : Subgroup R}
    [K.Normal] (hK : L.IsDefinableSetOver (univ : Set M) (K : Set R))
    (hle : ∀ x, (∀ i, ψ i x = 1) → x ∈ K) {x : R} {j : ℕ} (hj : j ≠ 0) (hx : x ^ j ∈ K) :
    x ∈ K := by
  let φ : R →* (I → Q) := MonoidHom.pi ψ
  have hφ : L.DefinableOver (univ : Set M) φ := .pi hψ
  have hR : L.IsDefinableSetOver (univ : Set M) (K.map φ : Set (I → Q)) :=
    .exists_sort (.and (hK.comp .snd) (.eq_sort (hφ.comp .snd) .fst))
  have hnorm : φ.range ≤ Subgroup.normalizer (K.map φ : Set (I → Q)) := by
    rintro _ ⟨r, rfl⟩
    refine Subgroup.mem_normalizer_iff.2 fun y => ⟨?_, ?_⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨r * k * r⁻¹, ‹K.Normal›.conj_mem k hk r, by simp⟩
    · rintro ⟨k, hk, h⟩
      refine ⟨r⁻¹ * k * r, by simpa using ‹K.Normal›.conj_mem k hk r⁻¹, ?_⟩
      rw [map_mul, map_mul, map_inv, h]
      group
  have htor' : ∀ y ∈ φ.range, IsOfFinOrder y → y = 1 := by
    rintro _ ⟨r, rfl⟩ hfin
    obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    exact funext (htor r n hn.ne' fun i => congrFun h i)
  obtain ⟨k, hk, hkx⟩ := (hQ.pi I).mem_of_pow_mem hR (Subgroup.map_le_range φ K) hnorm htor'
    (x := φ x) ⟨x, rfl⟩ hj ⟨x ^ j, hx, map_pow φ x j⟩
  have h : k⁻¹ * x ∈ K := by
    refine hle _ fun i => ?_
    rw [map_mul, map_inv, show ψ i k = ψ i x from congrFun hkx i, inv_mul_cancel]
  simpa using K.mul_mem hk h

/-! ### Elements with finitely many conjugates -/

variable (L M) in
/-- The subgroup `P` has no proper definable subgroup of finite index. -/
def IsConnectedSubgroup (P : Subgroup Q) : Prop :=
  ∀ H ≤ P, L.IsDefinableSetOver (univ : Set M) (H : Set Q) → H.relIndex P ≠ 0 → H = P

/-- Let `P` be a definable subgroup without proper definable subgroups of finite index. If `x` has
only finitely many conjugates under `P`, then `x` commutes with all elements of `P`. -/
theorem mem_centralizer_of_finite_conj {P : Subgroup Q}
    (hP : L.IsDefinableSetOver (univ : Set M) (P : Set Q)) (hc : IsConnectedSubgroup L M P) {x : Q}
    (hx : ((fun g => g * x * g⁻¹) '' (P : Set Q)).Finite) :
    x ∈ Subgroup.centralizer (P : Set Q) := by
  classical
  let C : Subgroup Q := P ⊓ Subgroup.centralizer (({x} : Finset Q) : Set Q)
  have hC : L.IsDefinableSetOver (univ : Set M) (C : Set Q) :=
    hP.and (isDefinableSetOver_centralizer {x})
  -- The index of the centralizer is finite.
  have hfin : C.relIndex P ≠ 0 := by
    have := hx.to_subtype
    choose r hr hr' using fun y : (fun g => g * x * g⁻¹) '' (P : Set Q) => y.2
    have : Finite (P ⧸ C.subgroupOf P) := by
      refine Finite.of_surjective (fun y => ((⟨r y, hr y⟩ : P) : P ⧸ C.subgroupOf P)) fun q => ?_
      obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk_surjective q
      refine ⟨⟨_, g, hg, rfl⟩, QuotientGroup.eq.2 ?_⟩
      have h := hr' ⟨_, g, hg, rfl⟩
      set s := r ⟨_, g, hg, rfl⟩
      have h : s * x * s⁻¹ = g * x * g⁻¹ := h
      refine ⟨P.mul_mem (P.inv_mem (hr _)) hg, ?_⟩
      intro y hy
      rw [Finset.coe_singleton, mem_singleton_iff] at hy
      subst hy
      change y * (s⁻¹ * g) = s⁻¹ * g * y
      calc y * (s⁻¹ * g) = s⁻¹ * (s * y * s⁻¹) * g := by group
        _ = s⁻¹ * g * y := by rw [h]; group
    exact Subgroup.index_ne_zero_of_finite
  have h := hc C inf_le_left hC hfin
  intro g hg
  have hg' : g ∈ C := h ▸ hg
  exact (hg'.2 x (by simp)).symm

/-! ### Commutators -/

/-- The map `x ↦ a x a⁻¹ x⁻¹` on a subgroup `P`. It is a homomorphism if all its values commute with
the elements of `P`. -/
def commutatorHom (P : Subgroup Q) (a : Q)
    (h : ∀ x ∈ P, ∀ y ∈ P, x * (a * y * a⁻¹ * y⁻¹) = a * y * a⁻¹ * y⁻¹ * x) : P →* Q where
  toFun x := a * x * a⁻¹ * (x : Q)⁻¹
  map_one' := by simp
  map_mul' x y := by
    have h₁ := h (x⁻¹ : P) (x⁻¹ : P).2 y y.2
    rw [Subgroup.coe_inv] at h₁
    calc a * ((x * y : P) : Q) * a⁻¹ * ((x * y : P) : Q)⁻¹ =
        a * x * a⁻¹ * (a * y * a⁻¹ * (y : Q)⁻¹ * (x : Q)⁻¹) := by
          rw [Subgroup.coe_mul]
          group
      _ = _ := by
        rw [← h₁]
        group

theorem definableOver_commutatorHom {P : Subgroup Q} {a : Q}
    {h : ∀ x ∈ P, ∀ y ∈ P, x * (a * y * a⁻¹ * y⁻¹) = a * y * a⁻¹ * y⁻¹ * x} :
    letI := subgroupPlots L M P; L.DefinableOver (univ : Set M) (commutatorHom P a h) := by
  let := subgroupPlots L M P
  have hval := definableOver_subtype_val (L := L) (M := M) (H := P)
  exact .mul_group (.mul_group (.mul_group (.const_sort a) hval) (.const_sort a⁻¹))
    (.inv_group hval)

theorem commutator_eq_one_iff {a x : Q} : a * x * a⁻¹ * x⁻¹ = 1 ↔ a * x = x * a := by
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]

/-- Let `P` be a definable subgroup of a tame group and let `S` be a set of elements `a` such that
the values of the map `x ↦ a x a⁻¹ x⁻¹` on `P` commute with `P`. Suppose that an element `x` of `P`
commutes with all elements of `S` if all commutators of `x` with elements of `S` have an order that
divides a number `j ≠ 0`. Then for every `a ∈ S` the group of the commutators `a x a⁻¹ x⁻¹` with
`x ∈ P` has no elements of finite order. -/
theorem IsTameSort.commutator_eq_one_of_pow_eq_one (hQ : IsTameSort L M Q) {P : Subgroup Q}
    (hP : L.IsDefinableSetOver (univ : Set M) (P : Set Q)) {S : Set Q}
    (h : ∀ a ∈ S, ∀ x ∈ P, ∀ y ∈ P, x * (a * y * a⁻¹ * y⁻¹) = a * y * a⁻¹ * y⁻¹ * x)
    (hS : ∀ x ∈ P, ∀ j : ℕ, j ≠ 0 → (∀ a ∈ S, (a * x * a⁻¹ * x⁻¹) ^ j = 1) →
      ∀ a ∈ S, a * x = x * a) {a : Q} (ha : a ∈ S) {x : Q} (hx : x ∈ P) {j : ℕ} (hj : j ≠ 0)
    (hxj : (a * x * a⁻¹ * x⁻¹) ^ j = 1) : a * x * a⁻¹ * x⁻¹ = 1 := by
  let := subgroupPlots L M P
  have := isSort_subgroupPlots hP
  -- An element of `P` that commutes with a suitable finite subset of `S` commutes with `S`.
  obtain ⟨F, hF, hFS⟩ := hQ.exists_finset_centralizer_eq S
  let ψ (i : Fin F.card) : P →* Q :=
    commutatorHom P (F.equivFin.symm i : Q) (h _ (hF (F.equivFin.symm i).2))
  have hψ (y : P) (hy : ∀ i, ψ i y = 1) (b : Q) (hb : b ∈ S) : b * y = y * b := by
    have h₁ : (y : Q) ∈ Subgroup.centralizer (F : Set Q) := by
      intro c hc
      have h₂ := hy (F.equivFin ⟨c, hc⟩)
      simp only [ψ, Equiv.symm_apply_apply] at h₂
      exact commutator_eq_one_iff.1 h₂
    rw [hFS] at h₁
    exact h₁ b hb
  let φ : P →* Q := commutatorHom P a (h a ha)
  have hφ : L.IsDefinableSetOver (univ : Set M) (φ.ker : Set P) :=
    .eq_sort definableOver_commutatorHom (.const_sort (1 : Q))
  have h₁ : (⟨x, hx⟩ : P) ∈ φ.ker := by
    refine hQ.mem_of_pow_mem_of_hom (ψ := ψ) (fun i => definableOver_commutatorHom)
      (fun y k hk hy i => ?_) hφ (fun y hy => commutator_eq_one_iff.2 (hψ y hy a ha)) hj ?_
    · have h₂ := hψ (y ^ k) fun i => by rw [map_pow, hy i]
      refine commutator_eq_one_iff.2 (hS y y.2 k hk (fun b hb => ?_) _ (hF (F.equivFin.symm i).2))
      have h₃ : commutatorHom P b (h b hb) (y ^ k) = 1 := commutator_eq_one_iff.2 (h₂ b hb)
      rwa [map_pow] at h₃
    · rw [MonoidHom.mem_ker, map_pow]
      exact hxj
  exact h₁

/-- The centre of a group is definable. -/
theorem isDefinableSetOver_center :
    L.IsDefinableSetOver (univ : Set M) (Subgroup.center Q : Set Q) := by
  have h : L.DefinableOver (univ : Set M) fun x : Q => ∀ g : Q, g * x = x * g :=
    .forall_sort (.eq_sort (by fun_prop) (by fun_prop))
  exact (congrArg (L.DefinableOver (univ : Set M))
    (funext fun x => propext Subgroup.mem_center_iff)).mpr h

theorem isDefinableSetOver_range_commutatorHom {P : Subgroup Q}
    (hP : L.IsDefinableSetOver (univ : Set M) (P : Set Q)) {a : Q}
    {h : ∀ x ∈ P, ∀ y ∈ P, x * (a * y * a⁻¹ * y⁻¹) = a * y * a⁻¹ * y⁻¹ * x} :
    L.IsDefinableSetOver (univ : Set M) ((commutatorHom P a h).range : Set Q) := by
  let := subgroupPlots L M P
  have := isSort_subgroupPlots hP
  exact .exists_sort (.eq_sort (definableOver_commutatorHom.comp .snd) .fst)

/-! ### Normal subgroups -/

variable (L M Q) in
/-- The group has no nontrivial commutative definable normal subgroup without elements of finite
order. -/
def HasNoTorsionFreeNormalSubgroup : Prop :=
  ∀ N : Subgroup Q, N.Normal → L.IsDefinableSetOver (univ : Set M) (N : Set Q) →
    (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) → (∀ x ∈ N, IsOfFinOrder x → x = 1) → N = ⊥

/-- Let `Q` be a definably connected tame group that has no nontrivial commutative definable normal
subgroup without elements of finite order. Then all commutative definable normal subgroups of `Q`
are central. -/
theorem IsTameSort.le_center_of_commute (hQ : IsTameSort L M Q)
    (hc : IsConnectedSubgroup L M (⊤ : Subgroup Q)) (hr : HasNoTorsionFreeNormalSubgroup L M Q)
    {A : Subgroup Q} [A.Normal] (hA : L.IsDefinableSetOver (univ : Set M) (A : Set Q))
    (hcomm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) : A ≤ Subgroup.center Q := by
  have hconj (a : Q) {x : Q} (hx : x ∈ A) : a * x * a⁻¹ ∈ A := ‹A.Normal›.conj_mem x hx a
  have h : ∀ a ∈ (univ : Set Q), ∀ x ∈ A, ∀ y ∈ A,
      x * (a * y * a⁻¹ * y⁻¹) = a * y * a⁻¹ * y⁻¹ * x :=
    fun a _ x hx y hy => hcomm x hx _ (A.mul_mem (hconj a hy) (A.inv_mem hy))
  -- The groups of commutators have no elements of finite order.
  have htor (a : Q) {x : Q} (hx : x ∈ A) {j : ℕ} (hj : j ≠ 0)
      (hxj : (a * x * a⁻¹ * x⁻¹) ^ j = 1) : a * x * a⁻¹ * x⁻¹ = 1 := by
    refine hQ.commutator_eq_one_of_pow_eq_one hA h (fun x hx j hj hxj a _ => ?_) (mem_univ a) hx hj
      hxj
    have hfin : ((fun g => g * x * g⁻¹) '' ((⊤ : Subgroup Q) : Set Q)).Finite := by
      refine ((hQ.finite_setOf_mem_pow_eq_one hA hcomm hj).image (· * x)).subset ?_
      rintro _ ⟨g, -, rfl⟩
      exact ⟨g * x * g⁻¹ * x⁻¹, ⟨A.mul_mem (hconj g hx) (A.inv_mem hx), hxj g (mem_univ g)⟩,
        inv_mul_cancel_right _ x⟩
    have htop : L.IsDefinableSetOver (univ : Set M) ((⊤ : Subgroup Q) : Set Q) := .const_prop True
    exact mem_centralizer_of_finite_conj htop hc hfin a trivial
  -- Let `N` be a maximal definable subgroup of `A` without elements of finite order.
  let 𝓕 : Set (Subgroup Q) := {B | B ≤ A ∧ L.IsDefinableSetOver (univ : Set M) (B : Set Q) ∧
    ∀ x ∈ B, IsOfFinOrder x → x = 1}
  obtain ⟨N, hN, hmax⟩ := hQ.exists_maximal_torsionFree (F := 𝓕)
    ⟨⊥, bot_le, .eq_sort .id (.const_sort 1), fun x hx _ => hx⟩ fun N hN => hN.2
  have hle : ∀ B ∈ 𝓕, B ≤ N := by
    intro B hB
    have hn : N ≤ Subgroup.normalizer (B : Set Q) := by
      intro n hn
      refine Subgroup.mem_normalizer_iff.2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩
      · rwa [hcomm n (hN.1 hn) z (hB.1 hz), mul_inv_cancel_right]
      · have h₁ := hcomm n (hN.1 hn) _ (hB.1 hz)
        have h₂ : n * z * n⁻¹ = z := by
          have h₃ := congrArg (n⁻¹ * ·) h₁
          simpa [mul_assoc] using h₃
        rwa [h₂] at hz
    have h₁ := hmax (N ⊔ B) ⟨sup_le hN.1 hB.1, hQ.torsionFree_sup_of_le_normalizer hn hN.2.1 hB.2.1
      hN.2.2 hB.2.2⟩ le_sup_left
    exact h₁ ▸ le_sup_right
  -- It is normal, so it is trivial.
  have hNn : N.Normal := by
    refine ⟨fun n hn g => ?_⟩
    have h₁ : N.comap (MulAut.conj g⁻¹).toMonoidHom ∈ 𝓕 := by
      refine ⟨fun x hx => ?_, ?_, fun x hx hfin => ?_⟩
      · have h₂ := hconj g (hN.1 hx)
        have h₃ : g * (g⁻¹ * x * g⁻¹⁻¹) * g⁻¹ = x := by group
        exact h₃ ▸ h₂
      · exact hN.2.1.comp (g := fun x : Q => g⁻¹ * x * g⁻¹⁻¹) (by fun_prop)
      · have h₂ := hN.2.2 _ hx ((MulAut.conj g⁻¹).toMonoidHom.isOfFinOrder hfin)
        exact (MulAut.conj g⁻¹).injective (h₂.trans (map_one _).symm)
    refine hle _ h₁ ?_
    change g⁻¹ * (g * n * g⁻¹) * g⁻¹⁻¹ ∈ N
    have h₂ : g⁻¹ * (g * n * g⁻¹) * g⁻¹⁻¹ = n := by group
    rwa [h₂]
  have hN₀ := hr N hNn hN.2.1 (fun x hx y hy => hcomm x (hN.1 hx) y (hN.1 hy)) hN.2.2
  -- So all commutators with elements of `A` are trivial.
  intro x hx
  refine Subgroup.mem_center_iff.2 fun g => commutator_eq_one_iff.1 ?_
  have h₁ : (commutatorHom A g (h g (mem_univ g))).range ∈ 𝓕 := by
    refine ⟨?_, isDefinableSetOver_range_commutatorHom hA, ?_⟩
    · rintro _ ⟨y, rfl⟩
      exact A.mul_mem (hconj g y.2) (A.inv_mem y.2)
    · rintro _ ⟨y, rfl⟩ hfin
      obtain ⟨j, hj, hyj⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
      exact htor g y.2 hj.ne' hyj
  have h₂ := hle _ h₁ ⟨⟨x, hx⟩, rfl⟩
  rw [hN₀] at h₂
  exact h₂

/-- Let `Q` be a tame group that has no nontrivial commutative definable normal subgroup without
elements of finite order. A definable subgroup of `Q` whose commutators lie in the centre of `Q` is
commutative if it has no proper definable subgroup of finite index. -/
theorem IsTameSort.commute_of_commutator_mem_center (hQ : IsTameSort L M Q)
    (hr : HasNoTorsionFreeNormalSubgroup L M Q) {P : Subgroup Q}
    (hP : L.IsDefinableSetOver (univ : Set M) (P : Set Q)) (hc : IsConnectedSubgroup L M P)
    (h : ∀ x ∈ P, ∀ y ∈ P, x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center Q) :
    ∀ x ∈ P, ∀ y ∈ P, x * y = y * x := by
  have h' : ∀ a ∈ (P : Set Q), ∀ x ∈ P, ∀ y ∈ P,
      x * (a * y * a⁻¹ * y⁻¹) = a * y * a⁻¹ * y⁻¹ * x :=
    fun a ha x _ y hy => Subgroup.mem_center_iff.1 (h a ha y hy) x
  intro a ha x hx
  refine commutator_eq_one_iff.1 ?_
  -- The group of the commutators with `a` lies in the centre and has no elements of finite order.
  have h₁ : (commutatorHom P a (h' a ha)).range = ⊥ := by
    have hle : (commutatorHom P a (h' a ha)).range ≤ Subgroup.center Q := by
      rintro _ ⟨y, rfl⟩
      exact h a ha y y.2
    refine hr _ ⟨fun n hn g => ?_⟩ (isDefinableSetOver_range_commutatorHom hP)
      (fun y _ z hz => Subgroup.mem_center_iff.1 (hle hz) y) ?_
    · rwa [Subgroup.mem_center_iff.1 (hle hn) g, mul_inv_cancel_right]
    · rintro _ ⟨y, rfl⟩ hfin
      obtain ⟨j, hj, hyj⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
      refine hQ.commutator_eq_one_of_pow_eq_one hP h' (fun x hx j hj hxj b hb => ?_) ha y.2 hj.ne'
        hyj
      have hfin : ((fun g => g * x * g⁻¹) '' (P : Set Q)).Finite := by
        refine ((hQ.finite_setOf_mem_pow_eq_one isDefinableSetOver_center
          (fun x _ y hy => Subgroup.mem_center_iff.1 hy x) hj).image (· * x)).subset ?_
        rintro _ ⟨g, hg, rfl⟩
        exact ⟨g * x * g⁻¹ * x⁻¹, ⟨h g hg x hx, hxj g hg⟩, inv_mul_cancel_right _ x⟩
      exact mem_centralizer_of_finite_conj hP hc hfin b hb
  have h₂ : commutatorHom P a (h' a ha) ⟨x, hx⟩ ∈ (commutatorHom P a (h' a ha)).range := ⟨_, rfl⟩
  rw [h₁] at h₂
  exact h₂

/-- A definable subgroup `P` of a tame group contains a smallest definable subgroup of finite index
in `P`. -/
theorem IsTameSort.exists_smallest_relIndex (hQ : IsTameSort L M Q) {P : Subgroup Q}
    (hP : L.IsDefinableSetOver (univ : Set M) (P : Set Q)) :
    ∃ P₀ ≤ P, L.IsDefinableSetOver (univ : Set M) (P₀ : Set Q) ∧ P₀.relIndex P ≠ 0 ∧
      ∀ H ≤ P, L.IsDefinableSetOver (univ : Set M) (H : Set Q) → H.relIndex P ≠ 0 → P₀ ≤ H := by
  let := subgroupPlots L M P
  have := isSort_subgroupPlots hP
  have := definableMul_subgroupPlots (L := L) (M := M) (H := P)
  obtain ⟨H₀, hH₀, h₀, hmin⟩ := (hQ.subgroup hP).exists_smallest_finiteIndex
  refine ⟨H₀.map P.subtype, Subgroup.map_subtype_le H₀, ?_, ?_, fun H hH hHD h => ?_⟩
  · exact (isDefinableSetOver_subgroupPlots_iff hP).1 hH₀
  · rwa [Subgroup.relIndex, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective P.subtype_injective]
  · have h₁ := hmin (H.subgroupOf P) (hHD.comp definableOver_subtype_val) h
    rintro _ ⟨x, hx, rfl⟩
    exact h₁ hx

/-- Let `Q` be a definably connected tame group that has no nontrivial commutative definable normal
subgroup without elements of finite order. If the commutators of a definable normal subgroup `P` lie
in the centre of `Q`, then `P` lies in the centre of `Q`. -/
theorem IsTameSort.le_center_of_commutator_mem_center (hQ : IsTameSort L M Q)
    (hc : IsConnectedSubgroup L M (⊤ : Subgroup Q)) (hr : HasNoTorsionFreeNormalSubgroup L M Q)
    {P : Subgroup Q} [P.Normal] (hP : L.IsDefinableSetOver (univ : Set M) (P : Set Q))
    (h : ∀ x ∈ P, ∀ y ∈ P, x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center Q) : P ≤ Subgroup.center Q := by
  -- The smallest definable subgroup `P₀` of finite index in `P` is central.
  obtain ⟨P₀, hle, hP₀, h₀, hmin⟩ := hQ.exists_smallest_relIndex hP
  have hc₀ : IsConnectedSubgroup L M P₀ := fun H hH hHD hfin =>
    hH.antisymm (hmin H (hH.trans hle) hHD (Subgroup.relIndex_ne_zero_trans hfin h₀))
  have hn : P₀.Normal := by
    refine ⟨fun n hn g => hmin (P₀.comap (MulAut.conj g).toMonoidHom) (fun x hx => ?_) ?_ ?_ hn⟩
    · have h₁ := ‹P.Normal›.conj_mem _ (hle hx) g⁻¹
      have h₂ : g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x := by group
      exact h₂ ▸ h₁
    · exact hP₀.comp (g := fun x : Q => g * x * g⁻¹) (by fun_prop)
    · have h₁ : (P₀.comap (MulAut.conj g).toMonoidHom).subgroupOf P =
          (P₀.subgroupOf P).comap (MulAut.conjNormal g : MulAut P).toMonoidHom := by
        ext x
        change g * x * g⁻¹ ∈ P₀ ↔ ((MulAut.conjNormal g x : P) : Q) ∈ P₀
        rw [MulAut.conjNormal_apply]
      rwa [Subgroup.relIndex, h₁, Subgroup.index_comap_of_surjective _ (MulEquiv.surjective _)]
  have hcen : P₀ ≤ Subgroup.center Q := hQ.le_center_of_commute hc hr hP₀
    (hQ.commute_of_commutator_mem_center hr hP₀ hc₀ fun x hx y hy => h x (hle hx) y (hle hy))
  -- So every element `x` of `P` has only finitely many conjugates: all conjugates `y` satisfy
  -- `y ^ e = x ^ e`, where `e` is the index of `P₀` in `P`.
  intro x hx
  set e := P₀.relIndex P
  have hxe : x ^ e ∈ Subgroup.center Q := hcen (P₀.pow_relIndex_mem hx)
  have hconj (g : Q) : (g * x * g⁻¹) ^ e = x ^ e := by
    rw [conj_pow, Subgroup.mem_center_iff.1 hxe g, mul_inv_cancel_right]
  have hT := hQ.finite_setOf_mem_pow_eq_one isDefinableSetOver_center
    (fun x _ y hy => Subgroup.mem_center_iff.1 hy x) h₀
  have hs : {y : P | ∃ g : Q, g * x * g⁻¹ = y}.Finite := by
    have := Subgroup.index_ne_zero_iff_finite.1 h₀
    refine Set.Finite.of_finite_fibers (fun y : P => (y : P ⧸ P₀.subgroupOf P)) (Set.toFinite _) ?_
    rintro _ ⟨y₀, ⟨g₀, hg₀⟩, rfl⟩
    refine Finite.of_finite_image ((hT.image ((y₀ : Q) * ·)).subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨y, ⟨⟨g, hg⟩, hy⟩, rfl⟩
    have h₀ : y₀⁻¹ * y ∈ P₀.subgroupOf P := QuotientGroup.eq.1 (Eq.symm hy)
    have h₁ : (y₀ : Q)⁻¹ * y ∈ Subgroup.center Q := hcen h₀
    refine ⟨_, ⟨h₁, ?_⟩, mul_inv_cancel_left _ _⟩
    have h₂ : (y : Q) ^ e = (y₀ : Q) ^ e := by rw [← hg, ← hg₀, hconj, hconj]
    have h₃ : (y : Q) ^ e = (y₀ : Q) ^ e * ((y₀ : Q)⁻¹ * y) ^ e := by
      rw [← Commute.mul_pow (Subgroup.mem_center_iff.1 h₁ _), mul_inv_cancel_left]
    exact mul_eq_left.1 (h₃.symm.trans h₂)
  have htop : L.IsDefinableSetOver (univ : Set M) ((⊤ : Subgroup Q) : Set Q) := .const_prop True
  rw [← Subgroup.centralizer_univ]
  refine mem_centralizer_of_finite_conj htop hc ((hs.image Subtype.val).subset ?_)
  rintro _ ⟨g, -, rfl⟩
  exact ⟨⟨_, ‹P.Normal›.conj_mem x hx g⟩, ⟨g, rfl⟩, rfl⟩

end P0109.General
