module

public import Formalized.Common.SameFormula
public import Formalized.Common.SameFormulaField
public import Formalized.P0109.General.Twist.Uniform

/-!
# The local data of a compact group, for abstract groups

The statement `P0109.Twist.exists_uniform` says that the automorphism group of a real Lie algebra
with negative definite Killing form has certain *local data*: there are elements `b₁, …, b_N` such
that the twist moves act transitively on the tuples near `1` with a given product. Here we formulate
these data for an arbitrary group `G`, a subgroup `H` and two subsets `U` and `V`, which play the
role of the balls of radius `ε` and `δ` around `1` (`GroupData`).

* `GroupData.of_map`: the data can be transported along an injective homomorphism.
* `sameFormula_groupData`: if the group and the subsets are given by the same formulas in two
  structures, then the same formula says in both structures that the data exist.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

namespace P0109.Twist

/-- Let `U` and `V` be subsets of a group `G`, and let `H` be a subgroup. The elements of `U ∩ H`
and of `V ∩ H` are `m`-th powers in `H`. There are `m`-th powers `b₁, …, b_N` in `H` with product
`1` such that the products of the elements `xₖ bₖ xₖ⁻¹` with `xₖ ∈ U ∩ H` fill `V ∩ H`, and such
that two tuples in `U ∩ H` with the same product for the sequence `b`, written twice, are connected
by a chain of twist moves. -/
def GroupData {G : Type*} [Group G] (H : Subgroup G) (U V : Set G) (m N : ℕ) : Prop :=
  (∀ g, g ∈ H → g ∈ U → ∃ a, a ∈ H ∧ a ^ m = g) ∧
  (∀ g, g ∈ H → g ∈ V → ∃ a, a ∈ H ∧ a ^ m = g) ∧
  ∃ b : Fin N → G, (∀ k, ∃ a, a ∈ H ∧ a ^ m = b k) ∧ (List.ofFn b).prod = 1 ∧
    (∀ g, g ∈ H → g ∈ V → ∃ x : Fin N → G, (∀ k, x k ∈ H ∧ x k ∈ U) ∧
      (List.ofFn fun k => x k * b k * (x k)⁻¹).prod = g) ∧
    ∀ x y : Fin (N + N) → G, (∀ k, x k ∈ H ∧ x k ∈ U) → (∀ k, y k ∈ H ∧ y k ∈ U) →
      (List.ofFn fun k => x k * Fin.append b b k * (x k)⁻¹).prod =
          (List.ofFn fun k => y k * Fin.append b b k * (y k)⁻¹).prod →
        MoveChain m H (Fin.append b b) Finset.univ.toList x y

/-! ### Transport along homomorphisms -/

section Map

variable {G G' : Type*} [Group G] [Group G'] {f : G →* G'} (hf : Function.Injective f)
  {H : Subgroup G}

include hf in
/-- Chains of twist moves in the image of an injective homomorphism. -/
theorem MoveChain.of_map {m M : ℕ} {b : Fin M → G} {l : List (Finset (Fin M))} {x y : Fin M → G}
    (h : MoveChain m (H.map f) (fun k => f (b k)) l (fun k => f (x k)) fun k => f (y k)) :
    MoveChain m H b l x y := by
  induction l generalizing x with
  | nil => exact funext fun k => hf (congrFun h k)
  | cons I l ih =>
    obtain ⟨_, ⟨a, ha, rfl⟩, hap, h⟩ := h
    refine ⟨a, ha, ?_, ih ?_⟩
    · have h₁ : subProd (· ∈ I) (fun i => f (x i) * f (b i) * (f (x i))⁻¹) =
          f (subProd (· ∈ I) fun i => x i * b i * (x i)⁻¹) := by
        simp only [map_subProd, map_mul, map_inv]
      rw [h₁] at hap
      exact hf (by rw [map_mul, map_mul]; exact hap)
    · have h₁ : (fun k => f (twistMove (· ∈ I) (a ^ m) b x k)) =
          twistMove (· ∈ I) (f a ^ m) (fun k => f (b k)) fun k => f (x k) := by
        ext1 k
        rw [map_twistMove, map_pow]
      rw [h₁]
      exact h

include hf in
theorem GroupData.of_map {U V : Set G'} {m N : ℕ} (h : GroupData (H.map f) U V m N) :
    GroupData H (f ⁻¹' U) (f ⁻¹' V) m N := by
  obtain ⟨h₁, h₂, b', hb', hone, h₃, h₄⟩ := h
  have hpow : ∀ g, (∃ a', a' ∈ H.map f ∧ a' ^ m = f g) → ∃ a, a ∈ H ∧ a ^ m = g := by
    rintro g ⟨_, ⟨a, ha, rfl⟩, h⟩
    exact ⟨a, ha, hf (by rw [map_pow, h])⟩
  have hbf : ∀ k, ∃ g, f g = b' k := fun k => by
    obtain ⟨_, ⟨a, ha, rfl⟩, h⟩ := hb' k
    exact ⟨a ^ m, by rw [map_pow, h]⟩
  choose b hb using hbf
  obtain rfl : (fun k => f (b k)) = b' := funext hb
  have hprod : ∀ {M : ℕ} (x c : Fin M → G),
      (List.ofFn fun k => f (x k) * f (c k) * (f (x k))⁻¹).prod =
        f (List.ofFn fun k => x k * c k * (x k)⁻¹).prod := fun x c => by
    rw [map_list_prod, List.map_ofFn]
    congr 2
    ext k
    simp
  have happ : (Fin.append (fun k => f (b k)) fun k => f (b k)) = fun k => f (Fin.append b b k) := by
    ext1 k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  refine ⟨fun g hg hgU => hpow g (h₁ _ (Subgroup.mem_map_of_mem f hg) hgU),
    fun g hg hgV => hpow g (h₂ _ (Subgroup.mem_map_of_mem f hg) hgV), b, fun k => hpow _ (hb' k),
    hf ?_, fun g hg hgV => ?_, fun x y hx hy hxy => ?_⟩
  · rw [map_one, map_list_prod, List.map_ofFn]
    exact hone
  · obtain ⟨x', hx', hxg⟩ := h₃ _ (Subgroup.mem_map_of_mem f hg) hgV
    choose x hxH hx using fun k => (hx' k).1
    obtain rfl : (fun k => f (x k)) = x' := funext hx
    exact ⟨x, fun k => ⟨hxH k, (hx' k).2⟩, hf (by rw [← hprod, hxg])⟩
  · refine MoveChain.of_map hf ?_
    rw [← happ]
    refine h₄ _ _ (fun k => ⟨Subgroup.mem_map_of_mem f (hx k).1, (hx k).2⟩)
      (fun k => ⟨Subgroup.mem_map_of_mem f (hy k).1, (hy k).2⟩) ?_
    simp only [happ]
    rw [hprod, hprod, hxy]

end Map

/-! ### The same formula in two structures -/

section Same

universe u₁ u₂

variable {L : Language} {M₁ M₂ : Type*} [L.Structure M₁] [L.Structure M₂] {G₁ : Type u₁}
  {G₂ : Type u₂} [PairSort L M₁ M₂ G₁ G₂] [Group G₁] [Group G₂] [SameMul L M₁ M₂ G₁ G₂]

section Moves

variable {X₁ X₂ : Type*} [PairSort L M₁ M₂ X₁ X₂] {M : ℕ}

theorem sameMap_subProd (I : Fin M → Prop) [DecidablePred I] {a₁ : X₁ → Fin M → G₁}
    {a₂ : X₂ → Fin M → G₂} (h : ∀ k, SameMap L M₁ M₂ (fun x => a₁ x k) fun x => a₂ x k) :
    SameMap L M₁ M₂ (fun x => subProd I (a₁ x)) fun x => subProd I (a₂ x) := by
  refine SameMap.list_prod fun k => ?_
  by_cases hk : I k
  · simpa only [hk, ite_true] using h k
  · simp only [hk, ite_false]
    exact SameMap.group_one

theorem sameMap_twistMove (I : Fin M → Prop) [DecidablePred I] {t₁ : X₁ → G₁} {t₂ : X₂ → G₂}
    {b₁ x₁ : X₁ → Fin M → G₁} {b₂ x₂ : X₂ → Fin M → G₂} (ht : SameMap L M₁ M₂ t₁ t₂)
    (hb : ∀ k, SameMap L M₁ M₂ (fun x => b₁ x k) fun x => b₂ x k)
    (hx : ∀ k, SameMap L M₁ M₂ (fun x => x₁ x k) fun x => x₂ x k) (k : Fin M) :
    SameMap L M₁ M₂ (fun x => twistMove I (t₁ x) (b₁ x) (x₁ x) k)
      fun x => twistMove I (t₂ x) (b₂ x) (x₂ x) k := by
  refine SameMap.group_mul ?_ (hx k)
  by_cases hk : I k
  · simpa only [twistFactor, hk, ite_true] using ht
  · simp only [twistFactor, hk, ite_false, commutatorElement_def]
    have h := sameMap_subProd (fun i => I i ∧ k < i) fun i =>
      ((hx i).group_mul (hb i)).group_mul (hx i).group_inv
    exact ((ht.group_mul h).group_mul ht.group_inv).group_mul h.group_inv

end Moves

theorem sameFormula_moveChain (m : ℕ) {M : ℕ} (l : List (Finset (Fin M))) :
    ∀ {X₁ : Type u₁} {X₂ : Type u₂} [PairSort L M₁ M₂ X₁ X₂] {H₁ : X₁ → Subgroup G₁}
      {H₂ : X₂ → Subgroup G₂} {b₁ x₁ y₁ : X₁ → Fin M → G₁} {b₂ x₂ y₂ : X₂ → Fin M → G₂}
      (_ : SameFormula L M₁ M₂ (fun p : X₁ × G₁ => p.2 ∈ H₁ p.1) fun p : X₂ × G₂ => p.2 ∈ H₂ p.1)
      (_ : ∀ k, SameMap L M₁ M₂ (fun x => b₁ x k) fun x => b₂ x k)
      (_ : ∀ k, SameMap L M₁ M₂ (fun x => x₁ x k) fun x => x₂ x k)
      (_ : ∀ k, SameMap L M₁ M₂ (fun x => y₁ x k) fun x => y₂ x k),
      SameFormula L M₁ M₂ (fun x => MoveChain m (H₁ x) (b₁ x) l (x₁ x) (y₁ x))
        fun x => MoveChain m (H₂ x) (b₂ x) l (x₂ x) (y₂ x) := by
  induction l with
  | nil => exact fun _ _ hx hy => SameFormula.eq (.pi hx) (.pi hy)
  | cons I l ih =>
    intro X₁ X₂ _ H₁ H₂ b₁ x₁ y₁ b₂ x₂ y₂ hH hb hx hy
    refine SameFormula.exists (.and hH (.and (.commute SameMap.id.snd ?_) (ih ?_ ?_ ?_ ?_)))
    · exact sameMap_subProd _ fun k => (((hx k).comp SameMap.id.fst).group_mul
        ((hb k).comp SameMap.id.fst)).group_mul ((hx k).comp SameMap.id.fst).group_inv
    · exact hH.comp (SameMap.id.fst.fst.prodMk SameMap.id.snd)
    · exact fun k => (hb k).comp SameMap.id.fst
    · exact fun k => sameMap_twistMove _ (SameMap.id.snd.group_pow m)
        (fun k => (hb k).comp SameMap.id.fst) (fun k => (hx k).comp SameMap.id.fst) k
    · exact fun k => (hy k).comp SameMap.id.fst

omit [Group G₁] [Group G₂] [SameMul L M₁ M₂ G₁ G₂] in
theorem sameMap_append {X₁ X₂ : Type*} [PairSort L M₁ M₂ X₁ X₂] {N : ℕ} {b₁ : X₁ → Fin N → G₁}
    {b₂ : X₂ → Fin N → G₂} (hb : ∀ k, SameMap L M₁ M₂ (fun x => b₁ x k) fun x => b₂ x k)
    (k : Fin (N + N)) :
    SameMap L M₁ M₂ (fun x => Fin.append (b₁ x) (b₁ x) k)
      fun x => Fin.append (b₂ x) (b₂ x) k := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simpa only [Fin.append_left] using hb k
  · simpa only [Fin.append_right] using hb k

/-- The existence of the local data is expressed by the same formula in two structures. -/
theorem sameFormula_groupData (m N : ℕ) {X₁ : Type u₁} {X₂ : Type u₂} [PairSort L M₁ M₂ X₁ X₂]
    {H₁ : X₁ → Subgroup G₁} {H₂ : X₂ → Subgroup G₂} {U₁ V₁ : Set G₁} {U₂ V₂ : Set G₂}
    (hH : SameFormula L M₁ M₂ (fun p : X₁ × G₁ => p.2 ∈ H₁ p.1) fun p : X₂ × G₂ => p.2 ∈ H₂ p.1)
    (hU : SameFormula L M₁ M₂ (fun g => g ∈ U₁) fun g => g ∈ U₂)
    (hV : SameFormula L M₁ M₂ (fun g => g ∈ V₁) fun g => g ∈ V₂) :
    SameFormula L M₁ M₂ (fun x => GroupData (H₁ x) U₁ V₁ m N)
      fun x => GroupData (H₂ x) U₂ V₂ m N := by
  -- Every element of `W ∩ H` is a power.
  have hpow {W₁ : Set G₁} {W₂ : Set G₂}
      (hW : SameFormula L M₁ M₂ (fun g => g ∈ W₁) fun g => g ∈ W₂) :
      SameFormula L M₁ M₂ (fun x => ∀ g, g ∈ H₁ x → g ∈ W₁ → ∃ a, a ∈ H₁ x ∧ a ^ m = g)
        fun x => ∀ g, g ∈ H₂ x → g ∈ W₂ → ∃ a, a ∈ H₂ x ∧ a ^ m = g :=
    .forall (.imp hH (.imp (hW.comp SameMap.id.snd) (.exists (.and
      (hH.comp (SameMap.id.fst.fst.prodMk SameMap.id.snd))
      (.eq (SameMap.id.snd.group_pow m) SameMap.id.fst.snd)))))
  refine .and (hpow hU) (.and (hpow hV) (.exists (.and ?_ (.and ?_ (.and ?_ ?_)))))
  · refine .forall_finite fun k => .exists (.and ?_ ?_)
    · exact hH.comp (SameMap.id.fst.fst.prodMk SameMap.id.snd)
    · exact .eq (SameMap.id.snd.group_pow m) (SameMap.id.fst.snd.apply k)
  · exact .eq (.list_prod fun k => SameMap.id.snd.apply k) .group_one
  · refine .forall (.imp ?_ (.imp (hV.comp SameMap.id.snd) (.exists (.and ?_ (.eq ?_ ?_)))))
    · exact hH.comp (SameMap.id.fst.fst.prodMk SameMap.id.snd)
    · refine .forall_finite fun k => .and ?_ (hU.comp (SameMap.id.snd.apply k))
      exact hH.comp (SameMap.id.fst.fst.fst.prodMk (SameMap.id.snd.apply k))
    · exact .list_prod fun k => ((SameMap.id.snd.apply k).group_mul
        (SameMap.id.fst.fst.snd.apply k)).group_mul (SameMap.id.snd.apply k).group_inv
    · exact SameMap.id.fst.snd
  · refine .forall (.forall (.imp ?_ (.imp ?_ (.imp (.eq ?_ ?_) ?_))))
    · refine .forall_finite fun k => .and ?_ (hU.comp (SameMap.id.fst.snd.apply k))
      exact hH.comp (SameMap.id.fst.fst.fst.prodMk (SameMap.id.fst.snd.apply k))
    · refine .forall_finite fun k => .and ?_ (hU.comp (SameMap.id.snd.apply k))
      exact hH.comp (SameMap.id.fst.fst.fst.prodMk (SameMap.id.snd.apply k))
    · exact .list_prod fun k => ((SameMap.id.fst.snd.apply k).group_mul
        (sameMap_append (fun k => SameMap.id.fst.fst.snd.apply k) k)).group_mul
          (SameMap.id.fst.snd.apply k).group_inv
    · exact .list_prod fun k => ((SameMap.id.snd.apply k).group_mul
        (sameMap_append (fun k => SameMap.id.fst.fst.snd.apply k) k)).group_mul
          (SameMap.id.snd.apply k).group_inv
    · exact sameFormula_moveChain m _
        (hH.comp (SameMap.id.fst.fst.fst.fst.prodMk SameMap.id.snd))
        (fun k => sameMap_append (fun k => SameMap.id.fst.fst.snd.apply k) k)
        (fun k => SameMap.id.fst.snd.apply k) fun k => SameMap.id.snd.apply k

end Same

end P0109.Twist
