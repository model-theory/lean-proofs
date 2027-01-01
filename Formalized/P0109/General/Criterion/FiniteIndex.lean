module

public import Formalized.P0109.General.OMinimal.Sorts
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Group

/-!
# Subgroups of finite index of definable groups

An interpretable group `Q` has the property `FiniteIndexDefinable` if every abstract subgroup of
finite index of a definable finite extension of `Q` is definable. For example, all finite groups
have this property (`finiteIndexDefinable_of_finite`). We show three facts.

* `FiniteIndexDefinable.eq_one`: if `Q` is definably connected, then every homomorphism from `Q` to
  a finite group is trivial.
* `finiteIndexDefinable_of_pow`: the property follows, if finitely many translates of the set of all
  products of `l` elements that are `m`-th powers cover `Q`, for every `m > 0` and some `l` that
  depends on `m`. Here one can work modulo a normal subgroup that has the property.
* `finiteIndexDefinable_of_generated`: the property follows, if every element of `Q` is a product of
  `l` elements of finitely many definable subgroups that have the property.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set
open scoped Pointwise

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {Q : Type w} [Group Q]
  {D : L.InterpGroup M Q}

/-- Let `Q` be definably connected, and let all subgroups of finite index of finite extensions of
`Q` be definable. Then every homomorphism from `Q` to a finite group is trivial. -/
theorem FiniteIndexDefinable.eq_one (hU : FiniteIndexDefinable D) (hc : IsDefinablyConnected D)
    {A : Type*} [Group A] [Finite A] (f : Q →* A) : f = 1 := by
  have h₁ : f.ker.FiniteIndex := Subgroup.finiteIndex_ker f
  have h₂ : Finite (MonoidHom.id Q).ker := by
    rw [MonoidHom.ker_id]
    infer_instance
  have h₃ := hc f.ker (hU Q D (MonoidHom.id Q) Function.surjective_id isDefinableHom_id h₂ _ h₁) h₁
  exact MonoidHom.ker_eq_top_iff.1 h₃

/-- Let `ψ : P → Q` be a definable finite extension, let `N` be a definable subgroup of `Q` that has
the property `FiniteIndexDefinable`, and let `H` be a subgroup of `P` whose intersection with the
preimage of `N` has finite index in this preimage. Then the intersection is definable. -/
theorem FiniteIndexDefinable.isDefinable_inter' {N : Subgroup Q} {hN : D.IsDefinable (N : Set Q)}
    (hU : FiniteIndexDefinable (D.subgroup N hN)) {P : Type w} [Group P] {DP : L.InterpGroup M P}
    {ψ : P →* Q} (hψ : Function.Surjective ψ) (hψD : IsDefinableHom DP D ψ) (hψf : Finite ψ.ker)
    (H : Subgroup P) (hH : (H.subgroupOf (N.comap ψ)).FiniteIndex) :
    DP.IsDefinable {x | ψ x ∈ N ∧ x ∈ H} := by
  have h₁ : Finite (ψ.subgroupComap N).ker := by
    refine Finite.of_injective (β := ψ.ker)
      (fun x => ⟨((x : N.comap ψ) : P), congrArg Subtype.val x.2⟩) fun x y hxy => ?_
    exact Subtype.ext (Subtype.ext (congrArg (fun z : ψ.ker => (z : P)) hxy))
  have h₂ : Function.Surjective (ψ.subgroupComap N) := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hψ y
    exact ⟨⟨x, hy⟩, rfl⟩
  have h₃ := hU _ (DP.subgroup (N.comap ψ) (hψD.preimage hN)) (ψ.subgroupComap N) h₂
    (hψD.subgroupComap hN) h₁ (H.subgroupOf (N.comap ψ)) hH
  convert (InterpGroup.isDefinable_subgroup_iff (hψD.preimage hN)).1 h₃ using 1
  ext x
  constructor
  · rintro ⟨hx, hxH⟩
    exact ⟨⟨x, hx⟩, hxH, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩

/-- Let `ψ : P → Q` be a definable finite extension, let `N` be a definable subgroup of `Q` that has
the property `FiniteIndexDefinable`, and let `H` be a subgroup of finite index of `P`. Then the
intersection of `H` with the preimage of `N` is definable. -/
theorem FiniteIndexDefinable.isDefinable_inter {N : Subgroup Q} {hN : D.IsDefinable (N : Set Q)}
    (hU : FiniteIndexDefinable (D.subgroup N hN)) {P : Type w} [Group P] {DP : L.InterpGroup M P}
    {ψ : P →* Q} (hψ : Function.Surjective ψ) (hψD : IsDefinableHom DP D ψ) (hψf : Finite ψ.ker)
    (H : Subgroup P) (hH : H.FiniteIndex) : DP.IsDefinable {x | ψ x ∈ N ∧ x ∈ H} :=
  hU.isDefinable_inter' hψ hψD hψf H inferInstance

/-- All subgroups of finite index of finite extensions of a finite group are definable. -/
theorem finiteIndexDefinable_of_finite [Finite Q] : FiniteIndexDefinable D := by
  intro P _ DP ψ _ _ hψf H _
  have : Finite P := by
    refine Set.finite_univ_iff.1 (Set.Finite.of_finite_fibers ψ (Set.toFinite _) ?_)
    rintro _ ⟨p, -, rfl⟩
    refine (Set.finite_range fun k : ψ.ker => p * k).subset fun p' hp' => ?_
    refine ⟨⟨p⁻¹ * p', ?_⟩, mul_inv_cancel_left p p'⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, mem_singleton_iff.1 hp'.2, inv_mul_cancel]
  let := plots DP
  have := isSort_plots DP
  exact isDefinable_iff_plots.2 (.of_finite (Set.toFinite _) fun s _ =>
    .eq_sort .id (.const_sort s))

/-- If the intersection of the subgroup `H` with a subgroup `N` is definable, then the intersections
of the left cosets of `H` with `N` are definable. -/
theorem isDefinable_coset_inter {H N : Subgroup Q} (h : D.IsDefinable {x | x ∈ N ∧ x ∈ H}) (g : Q) :
    D.IsDefinable {x | x ∈ N ∧ g * x ∈ H} := by
  by_cases hg : ∃ x₀ ∈ N, g * x₀ ∈ H
  · obtain ⟨x₀, hx₀, hx₀'⟩ := hg
    convert h.preimage_mul_left x₀⁻¹ using 1
    ext x
    refine and_congr (N.mul_mem_cancel_left (N.inv_mem hx₀)).symm ?_
    rw [← H.mul_mem_cancel_left (H.inv_mem hx₀'), mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  · convert isDefinable_univ.compl using 1
    ext x
    simpa using fun h₁ h₂ => hg ⟨x, h₁, h₂⟩

/-- **A criterion for the definability of the subgroups of finite index.** Let `N` be a definable
normal subgroup that has the property `FiniteIndexDefinable`. Suppose that for every `m > 0` there
are a number `l` and a finite set `T` such that every element of `Q` is of the form
`t * (y₁ ^ m * ⋯ * yₗ ^ m) * n` with `t ∈ T` and `n ∈ N`. Then `Q` has the property. -/
theorem finiteIndexDefinable_of_pow {N : Subgroup Q} [N.Normal] {hN : D.IsDefinable (N : Set Q)}
    (hU : FiniteIndexDefinable (D.subgroup N hN))
    (h : ∀ m : ℕ, 0 < m → ∃ (l : ℕ) (T : Set Q), T.Finite ∧ ∀ g : Q,
      ∃ t ∈ T, ∃ y : Fin l → Q, ∃ n ∈ N, g = t * (List.ofFn fun i => y i ^ m).prod * n) :
    FiniteIndexDefinable D := by
  intro P _ DP ψ hψ hψD hψf H hH
  let := plots DP
  have := isSort_plots DP
  have := definableMul_plots DP
  let Φ := H.normalCore
  have hΦH : Φ ≤ H := H.normalCore_le
  obtain ⟨l, T, hT, hcov⟩ := h Φ.index (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
  have hpow (y : Fin l → P) : (List.ofFn fun i => y i ^ Φ.index).prod ∈ Φ := by
    refine Subgroup.list_prod_mem _ fun x hx => ?_
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    exact Φ.pow_index_mem (y i)
  have hconj {p : P} (hp : p ∈ Φ) (n : P) : n⁻¹ * p * n ∈ H := by
    have := hΦH (H.normalCore_normal.conj_mem p hp n⁻¹)
    rwa [inv_inv] at this
  choose σ hσ using hψ
  -- The elements `n` over `N` such that `σ t * n` belongs to `H`.
  have hB (t : Q) : L.DefinableOver (univ : Set M) fun n : P => ψ n ∈ N ∧ σ t * n ∈ H :=
    isDefinable_iff_plots.1 (isDefinable_coset_inter (N := N.comap ψ)
      (hU.isDefinable_inter (fun q => ⟨σ q, hσ q⟩) hψD hψf H hH) (σ t))
  have := hT.to_subtype
  have hdef : L.DefinableOver (univ : Set M) fun x : P => ∃ t : T, ∃ y : Fin l → P, ∃ n : P,
      (ψ n ∈ N ∧ σ t * n ∈ H) ∧ x = σ t * (List.ofFn fun i => y i ^ Φ.index).prod * n := by
    refine .exists_finite fun t => .exists_sort (.exists_sort (.and ((hB t).comp .snd) ?_))
    refine .eq_sort (by fun_prop) (.mul_group (.mul_group (.const_sort _) (.prod_ofFn ?_)) .snd)
    fun_prop
  refine isDefinable_iff_plots.2 ((congrArg _ (funext fun x => propext ?_)).mp hdef)
  constructor
  · rintro ⟨t, y, n, ⟨-, hn⟩, rfl⟩
    have h₁ := H.mul_mem hn (hconj (hpow y) n)
    rwa [mul_assoc (n⁻¹), mul_assoc (σ t), mul_inv_cancel_left, ← mul_assoc] at h₁
  · intro hx
    obtain ⟨t, ht, y, n, hn, hxn⟩ := hcov (ψ x)
    let p := (List.ofFn fun i => σ (y i) ^ Φ.index).prod
    have hp : ψ p = (List.ofFn fun i => y i ^ Φ.index).prod := by
      simp only [p, map_list_prod, List.map_ofFn, Function.comp_def, map_pow, hσ]
    have hψn : ψ ((σ t * p)⁻¹ * x) = n := by
      rw [map_mul, map_inv, map_mul, hσ, hp, hxn, inv_mul_cancel_left]
    refine ⟨⟨t, ht⟩, fun i => σ (y i), (σ t * p)⁻¹ * x, ⟨hψn ▸ hn, ?_⟩,
      (mul_inv_cancel_left _ _).symm⟩
    have h₁ := H.mul_mem hx (hconj (Φ.inv_mem (hpow fun i => σ (y i))) ((σ t)⁻¹ * x))
    have h₂ : σ t * ((σ t * p)⁻¹ * x) = x * (((σ t)⁻¹ * x)⁻¹ * p⁻¹ * ((σ t)⁻¹ * x)) := by group
    exact h₂ ▸ h₁

/-- If every element of `Q` is a product of `l` elements of finitely many definable subgroups with
the property `FiniteIndexDefinable`, then `Q` has this property as well. -/
theorem finiteIndexDefinable_of_generated {ι : Type*} [Finite ι] {K : ι → Subgroup Q}
    {hK : ∀ i, D.IsDefinable (K i : Set Q)}
    (hU : ∀ i, FiniteIndexDefinable (D.subgroup (K i) (hK i)))
    {l : ℕ} (hl : (⋃ i, (K i : Set Q)) ^ l = univ) : FiniteIndexDefinable D := by
  intro P _ DP ψ hψ hψD hψf H hH
  let := plots DP
  have := isSort_plots DP
  have := definableMul_plots DP
  let Φ := H.normalCore
  have hΦH : Φ ≤ H := H.normalCore_le
  let T : Set P := ⋃ i, {x | ψ x ∈ K i}
  have hK' (i : ι) (q : P ⧸ Φ) : L.DefinableOver (univ : Set M) fun x : P =>
      ψ x ∈ K i ∧ (x : P ⧸ Φ) = q := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine (congrArg _ (funext fun x => propext (and_congr_right fun _ => ?_))).mp
      (isDefinable_iff_plots.1 (isDefinable_coset_inter (N := (K i).comap ψ)
        ((hU i).isDefinable_inter hψ hψD hψf Φ inferInstance) g⁻¹))
    rw [eq_comm, QuotientGroup.eq]
  -- The elements of a product of preimages with a given class modulo `Φ`.
  have hT (j : ℕ) : ∀ q : P ⧸ Φ, L.DefinableOver (univ : Set M) fun x : P =>
      x ∈ T ^ j ∧ (x : P ⧸ Φ) = q := by
    induction j with
    | zero =>
      intro q
      refine (congrArg _ (funext fun x => propext ?_)).mp (.and
        (.eq_sort .id (.const_sort 1)) (.const_prop (((1 : P) : P ⧸ Φ) = q)) :
          L.DefinableOver (univ : Set M) fun x : P => x = 1 ∧ ((1 : P) : P ⧸ Φ) = q)
      rw [pow_zero, Set.mem_one]
      exact and_congr_right fun hx => by rw [hx]
    | succ j ih =>
      intro q
      have h₁ : L.DefinableOver (univ : Set M) fun x : P => ∃ (q' : P ⧸ Φ) (i : ι) (p : P × P),
          ((p.1 ∈ T ^ j ∧ (p.1 : P ⧸ Φ) = q') ∧ ψ p.2 ∈ K i ∧ (p.2 : P ⧸ Φ) = q'⁻¹ * q) ∧
            p.1 * p.2 = x :=
        .exists_finite fun q' => .exists_finite fun i => .exists_sort (.and
          (.and ((ih q').comp (.comp .fst .snd)) ((hK' i (q'⁻¹ * q)).comp (.comp .snd .snd)))
            (.eq_sort (.mul_group (.comp .fst .snd) (.comp .snd .snd)) .fst))
      refine (congrArg _ (funext fun x => propext ?_)).mp h₁
      rw [pow_succ, Set.mem_mul]
      constructor
      · rintro ⟨q', i, ⟨a, b⟩, ⟨⟨ha, rfl⟩, hb, hb'⟩, rfl⟩
        refine ⟨⟨a, ha, b, mem_iUnion.2 ⟨i, hb⟩, rfl⟩, ?_⟩
        rw [QuotientGroup.mk_mul, hb', mul_inv_cancel_left]
      · rintro ⟨⟨a, ha, b, hb, rfl⟩, rfl⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 hb
        refine ⟨a, i, (a, b), ⟨⟨ha, rfl⟩, hi, ?_⟩, rfl⟩
        rw [QuotientGroup.mk_mul, inv_mul_cancel_left]
  have hψT : ψ '' (T ^ l) = univ := by
    rw [Set.image_pow, ← hl]
    congr 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨i, hi⟩
    · intro hy
      obtain ⟨x, rfl⟩ := hψ y
      obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      exact ⟨x, mem_iUnion.2 ⟨i, hi⟩, rfl⟩
  have hdef : L.DefinableOver (univ : Set M) fun x : P => ∃ (k : ψ.ker) (q : P ⧸ Φ),
      (∃ h ∈ H, q * ((k : P) : P ⧸ Φ) = h) ∧ ∃ a : P, (a ∈ T ^ l ∧ (a : P ⧸ Φ) = q) ∧ x = a * k :=
    .exists_finite fun k => .exists_finite fun q => .and (.const_prop _) (.exists_sort (.and
      ((hT l q).comp .snd) (.eq_sort .fst (.mul_group .snd (.const_sort (k : P))))))
  refine isDefinable_iff_plots.2 ((congrArg _ (funext fun x => propext ?_)).mp hdef)
  constructor
  · rintro ⟨k, q, ⟨h, hh, hq⟩, a, ⟨-, rfl⟩, rfl⟩
    rw [← QuotientGroup.mk_mul, eq_comm, QuotientGroup.eq] at hq
    have := H.mul_mem hh (hΦH hq)
    rwa [mul_inv_cancel_left] at this
  · intro hx
    obtain ⟨a, ha, hax⟩ := hψT.ge (mem_univ (ψ x))
    refine ⟨⟨a⁻¹ * x, ?_⟩, a, ⟨x, hx, ?_⟩, a, ⟨ha, rfl⟩, (mul_inv_cancel_left a x).symm⟩
    · rw [MonoidHom.mem_ker, map_mul, map_inv, hax, inv_mul_cancel]
    · rw [← QuotientGroup.mk_mul, mul_inv_cancel_left]

end P0109.General
