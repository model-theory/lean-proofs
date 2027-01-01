module

public import Formalized.P0049.Tree
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# Trees with few nodes and many branches

Let `κ ≤ λ` be infinite cardinals. We look for trees with at most `κ` levels, at most `λ` nodes and
many branches.

* `P0049.exists_tree_of_two_power_lt`: if `2 ^ κ < λ ^ κ`, then there is such a tree with at least
  `λ ^ κ` branches. This is Proposition 10.9 in the paper of Chernikov and Jiang.
* `P0049.exists_tree_of_aleph0_le`: there is always a tree with at most `κ` levels, at most `κ`
  nodes and more than `κ` branches.

For the first statement let `μ` be the least cardinal such that `λ ≤ μ ^ κ`. Then `ν ^ κ < μ` for
all `ν < μ`. If `λ < λ ^ κ`, then `μ < μ ^ κ`, and so some function `f₀` from `κ` to `μ` is
unbounded, since there are only `μ` bounded functions. The levels of the tree are the values of
`f₀`. The branches are the functions `f` from `κ` to `μ`, and the node at the level `c` of such a
branch is the restriction of `f` to the set of all arguments at which its value is at most `c`.
-/

public section

universe w

open Cardinal FirstOrder.Language Set

namespace P0049

/-- Initial segments of the well-order that belongs to an infinite cardinal `μ` have fewer than `μ`
elements. -/
theorem mk_Iic_lt {μ : Cardinal.{w}} (hμ : ℵ₀ ≤ μ) (x : μ.ord.ToType) : #(Iic x) < μ := by
  have h : #(Iio x) < μ := (mk_Iio_lt x (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
    (mk_ord_toType μ)
  rw [← insert_Iio]
  exact mk_insert_le.trans_lt (add_lt_of_lt hμ h (one_lt_aleph0.trans_le hμ))

/-- If `2 ^ κ < λ ^ κ`, then there is a tree with at most `κ` levels, at most `λ` nodes and at least
`λ ^ κ` branches. -/
theorem exists_tree_of_two_power_lt {kap lam : Cardinal.{w}} (hkap : ℵ₀ ≤ kap) (hle : kap ≤ lam)
    (h : 2 ^ kap < lam ^ kap) : ∃ (Θ Λ : Type w) (_ : LinearOrder Θ) (_ : WellFoundedLT Θ)
      (𝓑 : Set (Θ → Λ)), #Θ ≤ kap ∧
        #{v : TreeNode Θ Λ | ∃ η ∈ 𝓑, ∃ j, nodeAt η j = v} ≤ lam ∧ lam ^ kap ≤ #𝓑 := by
  classical
  have hlam : ℵ₀ ≤ lam := hkap.trans hle
  rcases le_or_gt (lam ^ kap) lam with h₀ | h₀
  · -- a tree with one level
    refine ⟨PUnit, lam.out, inferInstance, inferInstance, univ, ?_, ?_, ?_⟩
    · rw [mk_punit]
      exact one_le_aleph0.trans hkap
    · refine (mk_le_of_surjective (α := lam.out) (f := fun x =>
        ⟨nodeAt (fun _ => x) PUnit.unit, _, mem_univ _, _, rfl⟩) ?_).trans (mk_out _).le
      rintro ⟨_, η, -, ⟨⟩, rfl⟩
      exact ⟨η PUnit.unit, rfl⟩
    · rw [mk_univ, mk_arrow, mk_punit, lift_id, lift_id, mk_out, power_one]
      exact h₀
  -- the least cardinal `μ` such that `λ ≤ μ ^ κ`
  have hne : {μ : Cardinal.{w} | lam ≤ μ ^ kap}.Nonempty := ⟨lam, h₀.le⟩
  obtain ⟨μ, hμ, hmin⟩ : ∃ μ : Cardinal.{w}, lam ≤ μ ^ kap ∧ ∀ ν < μ, ν ^ kap < lam :=
    ⟨sInf _, csInf_mem hne, fun ν hν => not_le.1 fun h => notMem_of_lt_csInf' hν h⟩
  have hkk (ν : Cardinal.{w}) : (ν ^ kap) ^ kap = ν ^ kap := by rw [← power_mul, mul_eq_self hkap]
  have hμlam : μ ≤ lam := not_lt.1 fun h => (hmin lam h).not_ge h₀.le
  have hμkap : lam ^ kap ≤ μ ^ kap := (power_le_power_right hμ).trans_eq (hkk μ)
  have hμ2 : 2 ^ kap < μ := by
    by_contra! h'
    refine h.not_ge (hμkap.trans ((power_le_power_right h').trans_eq (hkk 2)))
  have hμinf : ℵ₀ ≤ μ := hkap.trans ((cantor _).le.trans hμ2.le)
  have hsmall (ν : Cardinal.{w}) (hν : ν < μ) : ν ^ kap < μ := by
    by_contra! h'
    exact (hmin ν hν).not_ge (hμ.trans ((power_le_power_right h').trans_eq (hkk ν)))
  have hX : #μ.ord.ToType = μ := mk_ord_toType μ
  have hK : #kap.out = kap := mk_out kap
  -- an unbounded function from `κ` to `μ`
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : kap.out → μ.ord.ToType, ∀ x, ∃ k, x ≤ f₀ k := by
    by_contra! h'
    choose a ha using h'
    refine (hμlam.trans_lt h₀).not_ge (hμkap.trans ?_)
    calc μ ^ kap = #(kap.out → μ.ord.ToType) := by rw [mk_arrow, lift_id, lift_id, hX, hK]
      _ ≤ #(Σ x : μ.ord.ToType, kap.out → Iic x) :=
        mk_le_of_injective (f := fun f => ⟨a f, fun k => ⟨f k, (ha f k).le⟩⟩) fun f g hfg =>
          funext fun k => congrArg
            (fun p : Σ x : μ.ord.ToType, kap.out → Iic x => ((p.2 k : Iic p.1) : μ.ord.ToType)) hfg
      _ ≤ μ := by
        rw [mk_sigma]
        refine (sum_le_mk_mul_iSup _).trans (mul_le_of_le hμinf hX.le (ciSup_le' fun x => ?_))
        rw [mk_arrow, lift_id, lift_id, hK]
        exact (hsmall _ (mk_Iic_lt hμinf x)).le
  -- the branch of a function
  let β (f : kap.out → μ.ord.ToType) (c : range f₀) (k : kap.out) : Option μ.ord.ToType :=
    if f k ≤ c then some (f k) else none
  have hβ : Function.Injective β := by
    intro f g hfg
    funext k
    obtain ⟨l, hl⟩ := hf₀ (f k)
    have := congrFun (congrFun hfg ⟨f₀ l, mem_range_self l⟩) k
    simp only [β, hl, ite_true] at this
    split_ifs at this with h'
    exact Option.some.inj this
  refine ⟨range f₀, kap.out → Option μ.ord.ToType, inferInstance, inferInstance, range β,
    mk_range_le.trans hK.le, ?_, ?_⟩
  · -- the number of nodes at the level `c`
    let node (p : Σ c : range f₀, kap.out → Option (Iic (c : μ.ord.ToType))) :
        TreeNode (range f₀) (kap.out → Option μ.ord.ToType) :=
      ⟨p.1, fun c k => (p.2 k).bind fun x => if (x : μ.ord.ToType) ≤ c then some x else none⟩
    have hsub : {v : TreeNode (range f₀) (kap.out → Option μ.ord.ToType) |
        ∃ η ∈ range β, ∃ j, nodeAt η j = v} ⊆ range node := by
      rintro _ ⟨_, ⟨f, rfl⟩, c, rfl⟩
      refine ⟨⟨c, fun k => if h : f k ≤ c then some ⟨f k, h⟩ else none⟩, ?_⟩
      refine Sigma.ext rfl (heq_of_eq (funext fun c' => funext fun k => ?_))
      change Option.bind (if h : f k ≤ c then some (⟨f k, h⟩ : Iic (c : μ.ord.ToType)) else none)
        (fun x => if (x : μ.ord.ToType) ≤ c' then some (x : μ.ord.ToType) else none) =
          if f k ≤ c' then some (f k) else none
      by_cases h' : f k ≤ c
      · simp [h']
      · have : ¬ f k ≤ c'.1 := fun h'' => h' (h''.trans c'.2)
        simp [h', this]
    refine (mk_le_mk_of_subset hsub).trans (mk_range_le.trans ?_)
    rw [mk_sigma]
    refine (sum_le_mk_mul_iSup _).trans (mul_le_of_le hlam ((mk_range_le.trans hK.le).trans hle)
      (ciSup_le' fun c => ?_))
    rw [mk_arrow, lift_id, lift_id, hK, mk_option]
    exact (hsmall _ (add_lt_of_lt hμinf (mk_Iic_lt hμinf _)
      (one_lt_aleph0.trans_le hμinf))).le.trans hμlam
  · rw [mk_range_eq β hβ, mk_arrow, lift_id, lift_id, hX, hK]
    exact hμkap

/-- For every infinite cardinal `κ` there is a tree with at most `κ` levels, at most `κ` nodes and
more than `κ` branches. -/
theorem exists_tree_of_aleph0_le {kap : Cardinal.{w}} (hkap : ℵ₀ ≤ kap) :
    ∃ (Θ Λ : Type w) (_ : LinearOrder Θ) (_ : WellFoundedLT Θ) (𝓑 : Set (Θ → Λ)), #Θ ≤ kap ∧
      #{v : TreeNode Θ Λ | ∃ η ∈ 𝓑, ∃ j, nodeAt η j = v} ≤ kap ∧ kap < #𝓑 := by
  have hne : {μ : Cardinal.{w} | kap < 2 ^ μ}.Nonempty := ⟨kap, cantor kap⟩
  obtain ⟨μ, hμ, hmin⟩ : ∃ μ : Cardinal.{w}, kap < 2 ^ μ ∧ ∀ ν < μ, 2 ^ ν ≤ kap :=
    ⟨sInf _, csInf_mem hne, fun ν hν => not_lt.1 fun h => notMem_of_lt_csInf' hν h⟩
  have hμkap : μ ≤ kap := not_lt.1 fun h => (hmin kap h).not_gt (cantor kap)
  have hμinf : ℵ₀ ≤ μ := by
    by_contra! h'
    exact (hkap.trans_lt hμ).not_gt (power_lt_aleph0 (natCast_lt_aleph0 (n := 2)) h')
  refine ⟨μ.ord.ToType, ULift.{w} Bool, inferInstance, inferInstance, univ,
    (mk_ord_toType μ).trans_le hμkap, (mk_set_le _).trans ?_, ?_⟩
  · rw [mk_sigma]
    refine (sum_le_mk_mul_iSup _).trans (mul_le_of_le hkap ((mk_ord_toType μ).trans_le hμkap)
      (ciSup_le' fun j => ?_))
    rw [mk_arrow, lift_id, lift_id, mk_uLift, mk_bool, lift_two]
    exact hmin _ (mk_Iic_lt hμinf j)
  · rw [mk_univ, mk_arrow, lift_id, lift_id, mk_uLift, mk_bool, lift_two, mk_ord_toType]
    exact hμ

end P0049
