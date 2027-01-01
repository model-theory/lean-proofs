module

public import Formalized.Common.NSOP1.Limit
import TauCeti.SetTheory.Cardinal.Partition.ErdosRado

/-!
# Indiscernible sequences from very long sequences

From a sequence `c₀, c₁, …` of tuples one can extract an indiscernible sequence such that each
formula that is true for its members is true for some members of the given sequence, see
`FirstOrder.Language.exists_isExtraction`. From a sequence that is long enough one gets more: each
finite part of the indiscernible sequence has the same complete type as some finite part of the
given sequence. This is needed for properties of types that are not given by single formulas, for
example that a type does not fork over a set. See K. Tent and M. Ziegler, *A course in model
theory*, Lemma 7.2.12.

* `Cardinal.exists_homogeneous_colours`: the combinatorial part. If for each `n` the increasing
  `n`-tuples of a very large linear order are coloured, then one can choose one colour for each `n`
  such that any finitely many of these choices are realized by one infinite set. This follows from
  the theorem of Erdős and Rado.
* `FirstOrder.Language.exists_cardinal_forall_exists_isIndiscernibleSeq`: the statement about
  indiscernible sequences. The long sequence may lie in an elementary extension `N` of the monster
  model `𝕄`. This is useful because its length need not be small for `𝕄`, so that it often has to be
  constructed in a larger monster model. The indiscernible sequence lies in `𝕄`.
-/

@[expose] public section

universe u v w w' u₁

open Cardinal Set

/-! ### Homogeneous sets for tuples of all lengths -/

/-- An infinite set in a linear order contains increasing tuples of each finite length. -/
private theorem exists_orderEmbedding_mem {J : Type u} [LinearOrder J] {H : Set J}
    (hH : H.Infinite) (n : ℕ) : ∃ s : Fin n ↪o J, ∀ k, s k ∈ H := by
  obtain ⟨F, hF, hn⟩ := hH.exists_subset_card_eq n
  exact ⟨F.orderEmbOfFin hn, fun k => hF (F.orderEmbOfFin_mem hn k)⟩

/-- **Homogeneous sets for tuples of all lengths.** Let `D` be a set of colours, let `μ` be the
maximum of `ℵ₀` and the number of colours, and let `J` be a linear order with at least `ℶ_ μ⁺`
elements. Suppose that for each `n` the increasing `n`-tuples of elements of `J` are coloured with
colours from `D`. Then there are colours `d₀, d₁, …` such that for each `n` there is an infinite
subset `H` of `J` with the following property: for each `m < n` all increasing `m`-tuples of
elements of `H` have the colour `dₘ`. -/
theorem Cardinal.exists_homogeneous_colours {J D : Type u} [LinearOrder J]
    (hJ : ℶ_ (Order.succ (max ℵ₀ #D)).ord ≤ #J) (c : ∀ n : ℕ, (Fin n ↪o J) → D) :
    ∃ d : ℕ → D, ∀ n, ∃ H : Set J, H.Infinite ∧
      ∀ m < n, ∀ s : Fin m ↪o J, (∀ k, s k ∈ H) → c m s = d m := by
  classical
  set μ : Cardinal.{u} := max ℵ₀ #D
  have hμ : ℵ₀ ≤ μ := le_max_left _ _
  have hreg : (Order.succ μ).IsRegular := isRegular_succ hμ
  -- We choose the colours one after the other. `P n d` says that the colours `d m` for `m < n` are
  -- realized by sets whose size is arbitrarily large below `ℶ_ μ⁺`.
  let P (n : ℕ) (d : ℕ → D) : Prop := ∀ α < (Order.succ μ).ord, ∃ H : Set J, ℶ_ α ≤ #H ∧
    ∀ m < n, ∀ s : Fin m ↪o J, (∀ k, s k ∈ H) → c m s = d m
  have hstep (n : ℕ) (d : ℕ → D) (hd : P n d) : ∃ x, P (n + 1) (Function.update d n x) := by
    by_contra! h
    simp only [P, not_forall] at h
    -- otherwise each colour `x` is impossible for some size `ℶ_ (α x)`, and hence for the size
    -- `ℶ_ β`, where `β < μ⁺` is an upper bound of all `α x`
    choose α hα hno using h
    let β : Ordinal.{u} := max μ.ord (⨆ x, α x)
    have hβ : β < (Order.succ μ).ord := by
      refine max_lt (ord_lt_ord.2 (Order.lt_succ μ)) (Ordinal.iSup_lt_of_lt_cof ?_ hα)
      rw [hreg.cof_ord]
      exact (le_max_right _ _).trans_lt (Order.lt_succ μ)
    -- but the theorem of Erdős and Rado gives a homogeneous set of this size
    obtain ⟨H, hH, hHc⟩ := hd _ ((isSuccLimit_ord hreg.aleph0_le).add_natCast_lt hβ n)
    have hDβ : #D ≤ ℶ_ β := (le_max_right _ _).trans ((le_beth_ord μ).trans
      (beth_le_beth.2 (le_max_left _ _)))
    obtain ⟨H', hH'H, hH', hc⟩ := (partitionRel_beth_add β n).exists_subset_isHomogeneousOn hH
      (lift_le.2 hDβ) (c n)
    have hinf : H'.Infinite := infinite_coe_iff.1 (infinite_iff.2 ((aleph0_le_beth β).trans hH'))
    obtain ⟨s₀, hs₀⟩ := exists_orderEmbedding_mem hinf n
    refine hno (c n s₀) ⟨H', (beth_le_beth.2 ?_).trans hH', fun m hm s hs => ?_⟩
    · exact (Ordinal.le_iSup α _).trans (le_max_right _ _)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
      · rw [Function.update_of_ne hm.ne]
        exact hHc m hm s fun k => hH'H (hs k)
      · rw [Function.update_self]
        exact TauCeti.isHomogeneousOn_def.1 hc s s₀ hs hs₀
  have hJinf : (Set.univ : Set J).Infinite := by
    rw [← infinite_coe_iff, infinite_iff, mk_univ]
    exact (aleph0_le_beth _).trans hJ
  obtain ⟨s₀, -⟩ := exists_orderEmbedding_mem hJinf 0
  have h0 : P 0 fun _ => c 0 s₀ := fun α hα =>
    ⟨Set.univ, by rw [mk_univ]; exact (beth_le_beth.2 hα.le).trans hJ, by simp⟩
  choose x hx using hstep
  let stage : ∀ n, {d : ℕ → D // P n d} := fun n =>
    Nat.rec ⟨_, h0⟩ (fun n d => ⟨_, hx n d.1 d.2⟩) n
  -- a colour is not changed after it has been chosen
  have hstage (m n : ℕ) (h : m < n) : (stage n).1 m = (stage (m + 1)).1 m := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [← ih]
      exact Function.update_of_ne (Nat.lt_of_succ_le hn).ne _ _
  refine ⟨fun m => (stage (m + 1)).1 m, fun n => ?_⟩
  obtain ⟨H, hH, hc⟩ := (stage n).2 0 hreg.ord_pos
  exact ⟨H, infinite_coe_iff.1 (infinite_iff.2 ((aleph0_le_beth 0).trans hH)),
    fun m hm s hs => (hc m hm s hs).trans (hstage m n hm)⟩

/-! ### Indiscernible sequences -/

namespace FirstOrder.Language

variable (L : Language.{u, v}) {𝕄 : Type w} [L.Structure 𝕄] (γ : Type u₁) {κ : Cardinal.{w}}
  [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

/-- **Indiscernible sequences from very long sequences.** For each small set `E` there is a cardinal
`Λ` with the following property. Let `c` be a sequence of `γ`-tuples in an elementary extension `N`
of the monster model `𝕄` that is indexed by a linear order with at least `Λ` elements. Then there is
a sequence `a₀, a₁, …` of `γ`-tuples in `𝕄` that is indiscernible over `E`, such that for each `n`
any `n` members of `a` in increasing order have the same type over `E` as some `n` members of `c` in
increasing order.

The proof gives `Λ = ℶ_ μ⁺`, where `μ` is the maximum of `ℵ₀` and the number of all sets of formulas
with parameters from `E` whose variables are those of finitely many `γ`-tuples. -/
theorem exists_cardinal_forall_exists_isIndiscernibleSeq (E : Set 𝕄) [SmallerThan κ E]
    [SmallerThan κ γ] :
    ∃ Λ : Cardinal.{max u v w u₁}, ∀ (J : Type (max u v w u₁)) [LinearOrder J], Λ ≤ #J →
      ∀ (N : Type w') [L.Structure N] (e : 𝕄 ↪ₑ[L] N) (c : J → γ → N),
        ∃ a : ℕ → γ → 𝕄, L.IsIndiscernibleSeq E a ∧ ∀ (n : ℕ) (f : Fin n → ℕ), StrictMono f →
          ∃ s : Fin n → J, StrictMono s ∧
            L.SameType (Sum.elim (fun p : Fin n × γ => a (f p.1) p.2) ((↑) : E → 𝕄))
              (Sum.elim (fun p : Fin n × γ => c (s p.1) p.2) fun x : E => e x) := by
  classical
  let D : Type (max u v w u₁) := Σ n : ℕ, Set (L.Formula ((Fin n × γ) ⊕ E))
  refine ⟨ℶ_ (Order.succ (max ℵ₀ #D)).ord, fun J _ hJ N _ e c => ?_⟩
  -- the colour of an increasing tuple is its type over `E`
  let tp (n : ℕ) (s : Fin n → J) : Set (L.Formula ((Fin n × γ) ⊕ E)) :=
    {φ | φ.Realize (Sum.elim (fun p : Fin n × γ => c (s p.1) p.2) fun x : E => e x)}
  obtain ⟨d, hd⟩ := exists_homogeneous_colours (D := D) hJ fun n s => ⟨n, tp n s⟩
  choose H hH hc using hd
  -- `t n` is increasing on the numbers below `n`, with values in the homogeneous set `H n`
  have ht (n : ℕ) : ∃ t : ℕ → J, (∀ i j, i < j → j < n → t i < t j) ∧ ∀ i < n, t i ∈ H n := by
    obtain ⟨s, hs⟩ := exists_orderEmbedding_mem (hH n) n
    obtain ⟨j₀, -⟩ := (hH n).nonempty
    refine ⟨fun i => if h : i < n then s ⟨i, h⟩ else j₀, fun i j hij hj => ?_, fun i hi => ?_⟩
    · simp only [hj, hij.trans hj, dite_true]
      exact s.strictMono hij
    · simp only [hi, dite_true]
      exact hs _
  choose t htmono htH using ht
  -- the sequences `t n` have copies `z n` in `𝕄`
  have hz (n : ℕ) : ∃ z : ℕ × γ → 𝕄, L.SameType (Sum.elim ((↑) : E → 𝕄) z)
      (Sum.elim (fun x : E => e x) fun p : ℕ × γ => c (t n p.1) p.2) := by
    obtain ⟨z, hz⟩ := (BigMonster.isSaturated (L := L) (𝕄 := 𝕄)).exists_sameType_sumElim
      RegularUncountable.aleph0_lt.le (SmallerThan.lift_mk_lt κ E)
      (SmallerThan.lift_mk_lt κ (ℕ × γ)) (e.sameType ((↑) : E → 𝕄)).symm
      fun p : ℕ × γ => c (t n p.1) p.2
    exact ⟨z, hz.symm⟩
  choose z hz using hz
  -- the sequence `a` realizes the limit of their types
  obtain ⟨a, ha⟩ := exists_realizesLimit L (seqLimit z) E
  have key (n : ℕ) (f : Fin n → ℕ) (hf : StrictMono f) (s : Fin n ↪o J)
      (hs : ∀ k, s k ∈ H (n + 1)) :
      L.SameType (Sum.elim (fun p : Fin n × γ => a (f p.1, p.2)) ((↑) : E → 𝕄))
        (Sum.elim (fun p : Fin n × γ => c (s p.1) p.2) fun x : E => e x) := by
    refine SameType.of_forall_imp fun φ hφ => ?_
    -- a formula that is true for members of `a` is true for the same members of some `z m`
    let φ' : L.Formula ((ℕ × γ) ⊕ E) := φ.relabel (Sum.map (fun p => (f p.1, p.2)) id)
    have hφ' : φ'.Realize (Sum.elim a ((↑) : E → 𝕄)) := by
      rw [Formula.realize_relabel, Sum.elim_comp_map]
      exact hφ
    obtain ⟨m, hm, hmφ⟩ := exists_of_eventually_seqLimit
      ((ha.realize_iff φ' fun x => x.2).1 hφ') (max n (Finset.univ.sup f) + 1)
    have hfm (k : Fin n) : f k < m := by
      have := Finset.le_sup (f := f) (Finset.mem_univ k)
      omega
    have hzφ := ((hz m).comp Sum.swap φ').1 (by rwa [Sum.elim_swap])
    rw [Sum.elim_swap, Formula.realize_relabel, Sum.elim_comp_map] at hzφ
    -- and so it belongs to the type that is the chosen colour
    let s' : Fin n ↪o J := OrderEmbedding.ofStrictMono (fun k => t m (f k))
      fun k l hkl => htmono m _ _ (hf hkl) (hfm l)
    have h₁ := hc m n (by omega) s' fun k => htH m _ (hfm k)
    have h₂ := hc (n + 1) n (Nat.lt_succ_self n) s hs
    have h₃ : tp n s' = tp n s := eq_of_heq (Sigma.mk.inj_iff.1 (h₁.trans h₂.symm)).2
    exact (Set.ext_iff.1 h₃ φ).1 hzφ
  choose s hs using fun n => exists_orderEmbedding_mem (hH (n + 1)) n
  refine ⟨fun i k => a (i, k), isIndiscernibleSeq_iff_sameTypeOver.2 fun n f f' hf hf' => ?_,
    fun n f hf => ⟨s n, (s n).strictMono, key n f hf _ (hs n)⟩⟩
  exact (key n f hf _ (hs n)).trans (key n f' hf' _ (hs n)).symm

end FirstOrder.Language
