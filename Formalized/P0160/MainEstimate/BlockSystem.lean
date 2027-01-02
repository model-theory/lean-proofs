module

public import Formalized.P0160.ResidueGauss
public import Formalized.P0160.Exclusion
public import Mathlib.Order.CountableDenseLinearOrder
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Systems whose positions are blocks

Let `S` be a system of fields with shifts of the rational numbers. We divide the rational numbers
into blocks, which are closed intervals, such that the order of the blocks is again the order of the
rational numbers. So we obtain a new system with the same field and the same height, in which one
position stands for all numbers of a block (`P0160.System.blocks`). If a statement is known for a
single position of every system, then it follows for finite sets of positions.

The blocks can be chosen such that `a` is the beginning of the block `-1`, that `0` is the beginning
of the block `0`, that the block `1` is a given interval between `0` and `b`, and that `b` is the
end of the block `2` (`P0160.exists_blocks`).
-/

@[expose] public section

open P0102 MeasureTheory Function Order

universe w

namespace P0160

/-- The pairs that consist of a block and a number in the block. -/
abbrev BlockOrder : Type := ℚ ×ₗ Set.Icc (0 : ℚ) 1

instance : Countable BlockOrder := inferInstanceAs (Countable (ℚ × Set.Icc (0 : ℚ) 1))

open PartialIso in
/-- **Cantor's theorem** with finitely many prescribed values. -/
theorem exists_orderIso_of_partialIso {α β : Type*} [LinearOrder α] [LinearOrder β] [Countable α]
    [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] [Nonempty α] [Countable β] [DenselyOrdered β]
    [NoMinOrder β] [NoMaxOrder β] [Nonempty β] (p : PartialIso α β) :
    ∃ f : α ≃o β, ∀ x ∈ p.val, f x.1 = x.2 := by
  cases nonempty_encodable α
  cases nonempty_encodable β
  let C : α ⊕ β → Cofinal (PartialIso α β) := fun x =>
    Sum.recOn x (definedAtLeft β) (definedAtRight α)
  let I : Ideal (PartialIso α β) := idealOfCofinals p C
  let F a := funOfIdeal a I (cofinal_meets_idealOfCofinals _ C (Sum.inl a))
  let G b := invOfIdeal b I (cofinal_meets_idealOfCofinals _ C (Sum.inr b))
  refine ⟨OrderIso.ofCmpEqCmp (fun a => (F a).val) (fun b => (G b).val) fun a b => ?_,
    fun x hx => ?_⟩
  · obtain ⟨f, hf, ha⟩ := (F a).prop
    obtain ⟨g, hg, hb⟩ := (G b).prop
    obtain ⟨m, -, fm, gm⟩ := I.directed _ hf _ hg
    exact m.prop (a, _) (fm ha) (_, b) (gm hb)
  · change (F x.1).val = x.2
    obtain ⟨f, hf, ha⟩ := (F x.1).prop
    obtain ⟨m, -, fm, pm⟩ := I.directed _ hf _ (mem_idealOfCofinals p C)
    have h1 := m.prop _ (fm ha) _ (pm hx)
    simp only [cmp_self_eq_eq] at h1
    exact (cmp_eq_eq_iff _ _).1 h1.symm

section Blocks

variable (φ : BlockOrder ≃o ℚ)

/-- The block to which a number belongs. -/
def blockOf (x : ℚ) : ℚ := (ofLex (φ.symm x)).1

/-- The map that moves the blocks by `σ` and keeps the order in every block. -/
def blockMap (σ : ℚ ↪o ℚ) : ℚ ↪o ℚ :=
  OrderEmbedding.ofStrictMono
    (fun x => φ (toLex (σ (ofLex (φ.symm x)).1, (ofLex (φ.symm x)).2))) fun x y hxy => by
      refine φ.strictMono ?_
      have h1 := Prod.Lex.lt_iff.1 (φ.symm.strictMono hxy)
      rw [Prod.Lex.lt_iff]
      exact h1.imp (fun h => σ.strictMono h) fun h => ⟨congrArg σ h.1, h.2⟩

theorem blockMap_apply (σ : ℚ ↪o ℚ) (x : ℚ) :
    blockMap φ σ x = φ (toLex (σ (blockOf φ x), (ofLex (φ.symm x)).2)) := rfl

theorem blockOf_blockMap (σ : ℚ ↪o ℚ) (x : ℚ) : blockOf φ (blockMap φ σ x) = σ (blockOf φ x) := by
  rw [blockMap_apply, blockOf, OrderIso.symm_apply_apply]
  rfl

theorem blockMap_trans (σ τ : ℚ ↪o ℚ) :
    (blockMap φ τ).trans (blockMap φ σ) = blockMap φ (τ.trans σ) := by
  ext x
  change blockMap φ σ (blockMap φ τ x) = _
  rw [blockMap_apply, blockOf_blockMap, blockMap_apply φ τ, OrderIso.symm_apply_apply]
  rfl

theorem blockMap_congr {σ τ : ℚ ↪o ℚ} {x : ℚ} (h : σ (blockOf φ x) = τ (blockOf φ x)) :
    blockMap φ σ x = blockMap φ τ x := by
  rw [blockMap_apply, blockMap_apply, h]

theorem blockOf_mono : Monotone (blockOf φ) := fun x y hxy => by
  have h1 := φ.symm.monotone hxy
  rw [Prod.Lex.le_iff] at h1
  exact h1.elim le_of_lt fun h => h.1.le

end Blocks

/-- **The choice of the blocks.** -/
theorem exists_blocks {a b c d : ℚ} (ha : a < 0) (hc : 0 < c) (hcd : c < d) (hd : d < b) :
    ∃ φ : BlockOrder ≃o ℚ, (∀ x, x < a ↔ blockOf φ x < -1) ∧ (∀ x, b < x ↔ 2 < blockOf φ x) ∧
      blockOf φ 0 = 0 ∧ (∀ x, blockOf φ x = 0 → 0 ≤ x ∧ x < c) ∧
        (∀ x, blockOf φ x = 1 → c ≤ x ∧ x ≤ d) ∧ ∀ x, c ≤ x → x ≤ d → blockOf φ x = 1 := by
  let i₀ : Set.Icc (0 : ℚ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let i₁ : Set.Icc (0 : ℚ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hi₀ (i : Set.Icc (0 : ℚ) 1) : i₀ ≤ i := i.2.1
  have hi₁ (i : Set.Icc (0 : ℚ) 1) : i ≤ i₁ := i.2.2
  have hi : i₀ < i₁ := Subtype.mk_lt_mk.2 zero_lt_one
  let s₁ : Fin 5 → BlockOrder :=
    ![toLex (-1, i₀), toLex (0, i₀), toLex (1, i₀), toLex (1, i₁), toLex (2, i₁)]
  let s₂ : Fin 5 → ℚ := ![a, 0, c, d, b]
  have h₁ : StrictMono s₁ := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => Prod.Lex.lt_iff.2 ?_
    fin_cases i
    · exact .inl (by norm_num [s₁])
    · exact .inl (by norm_num [s₁])
    · exact .inr ⟨rfl, hi⟩
    · exact .inl (by norm_num [s₁])
  have h₂ : StrictMono s₂ := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    exacts [ha, hc, hcd, hd]
  let p : PartialIso BlockOrder ℚ := ⟨Finset.univ.image fun i => (s₁ i, s₂ i), by
    intro x hx y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact (h₁.cmp_map_eq i j).trans (h₂.cmp_map_eq i j).symm⟩
  obtain ⟨φ, hφ⟩ := exists_orderIso_of_partialIso p
  have hφ' (i) : φ.symm (s₂ i) = s₁ i := by
    rw [OrderIso.symm_apply_eq]
    exact (hφ (s₁ i, s₂ i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))).symm
  have hblock (i) : blockOf φ (s₂ i) = (ofLex (s₁ i)).1 := by rw [blockOf, hφ']
  refine ⟨φ, fun x => ?_, fun x => ?_, hblock 1, fun x hx => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩,
    fun x hx hx' => ?_⟩
  · rw [← φ.symm.lt_iff_lt, show φ.symm a = s₁ 0 from hφ' 0, Prod.Lex.lt_iff]
    exact ⟨fun h => h.resolve_right fun h => h.2.not_ge (hi₀ _), .inl⟩
  · rw [← φ.symm.lt_iff_lt, show φ.symm b = s₁ 4 from hφ' 4, Prod.Lex.lt_iff]
    exact ⟨fun h => h.resolve_right fun h => h.2.not_ge (hi₁ _), .inl⟩
  · rw [← φ.symm.le_iff_le, show φ.symm 0 = s₁ 1 from hφ' 1, Prod.Lex.le_iff]
    exact .inr ⟨hx.symm, hi₀ _⟩
  · rw [← φ.symm.lt_iff_lt, show φ.symm c = s₁ 2 from hφ' 2, Prod.Lex.lt_iff]
    exact .inl (by change blockOf φ x < 1; rw [hx]; exact zero_lt_one)
  · rw [← φ.symm.le_iff_le, show φ.symm c = s₁ 2 from hφ' 2, Prod.Lex.le_iff]
    exact .inr ⟨hx.symm, hi₀ _⟩
  · rw [← φ.symm.le_iff_le, show φ.symm d = s₁ 3 from hφ' 3, Prod.Lex.le_iff]
    exact .inr ⟨hx, hi₁ _⟩
  · exact le_antisymm ((blockOf_mono φ hx').trans_eq (hblock 3))
      ((hblock 2).symm.trans_le (blockOf_mono φ hx))

/-! ### The system of the blocks -/

namespace System

variable {e : ℝ} (S : System.{w} e)

/-- The system in which every position stands for a block of positions. -/
def blocks (φ : BlockOrder ≃o ℚ) : System.{w} e where
  L := S.L
  H := S.H
  shift σ := S.shift (blockMap φ σ)
  supp F :=
    { carrier := {c | ∃ G : Finset ℚ, (∀ g ∈ G, blockOf φ g ∈ F) ∧ c ∈ S.supp G}
      zero_mem' := ⟨∅, by simp, zero_mem _⟩
      one_mem' := ⟨∅, by simp, one_mem _⟩
      add_mem' := by
        rintro x y ⟨G, hG, hx⟩ ⟨G', hG', hy⟩
        exact ⟨G ∪ G', fun g hg => (Finset.mem_union.1 hg).elim (hG g) (hG' g),
          add_mem (mem_supp_of_subset Finset.subset_union_left hx)
            (mem_supp_of_subset Finset.subset_union_right hy)⟩
      mul_mem' := by
        rintro x y ⟨G, hG, hx⟩ ⟨G', hG', hy⟩
        exact ⟨G ∪ G', fun g hg => (Finset.mem_union.1 hg).elim (hG g) (hG' g),
          mul_mem (mem_supp_of_subset Finset.subset_union_left hx)
            (mem_supp_of_subset Finset.subset_union_right hy)⟩
      neg_mem' := fun ⟨G, hG, hx⟩ => ⟨G, hG, neg_mem hx⟩
      inv_mem' := fun _ ⟨G, hG, hx⟩ => ⟨G, hG, inv_mem hx⟩ }
  toFun_shift _ _ x := S.toFun_shift _ x
  shift_shift σ τ c := by rw [S.shift_shift, blockMap_trans]
  supp_mono _ _ h _ := fun ⟨G, hG, hc⟩ => ⟨G, fun g hg => h (hG g hg), hc⟩
  exists_mem_supp c := by
    obtain ⟨G, hG⟩ := S.exists_mem_supp c
    exact ⟨G.image (blockOf φ), G, fun g hg => Finset.mem_image_of_mem _ hg, hG⟩
  shift_mem_supp σ _ c := fun ⟨G, hG, hc⟩ => by
    refine ⟨G.map (blockMap φ σ).toEmbedding, fun g hg => ?_, S.shift_mem_supp _ hc⟩
    obtain ⟨g', hg', rfl⟩ := Finset.mem_map.1 hg
    exact Finset.mem_map.2 ⟨_, hG g' hg', (blockOf_blockMap φ σ g').symm⟩
  shift_congr := fun ⟨G, hG, hc⟩ h =>
    S.shift_congr hc fun g hg => blockMap_congr φ (h _ (hG g hg))

variable {S} {φ : BlockOrder ≃o ℚ} {a b a' b' : ℚ}

/-- The elements of the field of a set of blocks. -/
theorem mem_blocks_sector (ha : ∀ x, x < a ↔ blockOf φ x < a') (hb : ∀ x, b < x ↔ b' < blockOf φ x)
    {J : Finset ℚ} {c : S.L} : c ∈ (S.blocks φ).sector a' b' J ↔
      ∃ Q : Finset ℚ, (∀ q ∈ Q, blockOf φ q ∈ J) ∧ c ∈ S.sector a b Q := by
  classical
  constructor
  · rintro ⟨F, hF, G, hG, hc⟩
    refine ⟨G.filter fun g => blockOf φ g ∈ J, fun q hq => (Finset.mem_filter.1 hq).2,
      G.filter fun g => blockOf φ g ∉ J, fun g hg => ?_, mem_supp_of_subset (fun g hg => ?_) hc⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hg
      exact (hF _ ((Finset.mem_union.1 (hG g h1)).resolve_left h2)).imp (ha g).2 (hb g).2
    · by_cases h1 : blockOf φ g ∈ J
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hg, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hg, h1⟩)
  · rintro ⟨Q, hQ, F, hF, hc⟩
    refine ⟨F.image (blockOf φ), fun f hf => ?_, Q ∪ F, fun g hg => ?_, hc⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hf
      exact (hF x hx).imp (ha x).1 (hb x).1
    · exact (Finset.mem_union.1 hg).elim (fun h => Finset.mem_union_left _ (hQ g h)) fun h =>
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

/-- The elements with support outside of the interval are the same. -/
theorem blocks_sector_empty (ha : ∀ x, x < a ↔ blockOf φ x < a')
    (hb : ∀ x, b < x ↔ b' < blockOf φ x) :
    ((S.blocks φ).sector a' b' ∅ : Subfield S.L) = S.sector a b ∅ := by
  refine SetLike.ext fun c : S.L => (mem_blocks_sector (S := S) ha hb).trans ⟨?_, ?_⟩
  · rintro ⟨Q, hQ, hc⟩
    obtain rfl : Q = ∅ := Finset.eq_empty_of_forall_notMem fun q hq => by simpa using hQ q hq
    exact hc
  · exact fun hc => ⟨∅, by simp, hc⟩

theorem sector_le_blocks_sector (ha : ∀ x, x < a ↔ blockOf φ x < a')
    (hb : ∀ x, b < x ↔ b' < blockOf φ x) {P J : Finset ℚ} (hP : ∀ p ∈ P, blockOf φ p ∈ J) :
    S.sector a b P ≤ (S.blocks φ).sector a' b' J :=
  fun _ hc => (mem_blocks_sector ha hb).2 ⟨P, hP, hc⟩

/-! ### The Gauss property for finite sets of positions -/

section Gauss

/-- A finite set of positions between `0` and `b` is contained in a smaller interval. -/
theorem exists_interval_of_finset {b : ℚ} (hb : 0 < b) {P : Finset ℚ}
    (hP : ∀ p ∈ P, 0 < p ∧ p < b) :
    ∃ c d, 0 < c ∧ c < d ∧ d < b ∧ ∀ p ∈ P, c ≤ p ∧ p ≤ d := by
  induction P using Finset.induction_on with
  | empty => exact ⟨b / 3, b / 2, by linarith, by linarith, by linarith, by simp⟩
  | insert p P hp ih =>
    obtain ⟨c, d, h1, h2, h3, h4⟩ := ih fun q hq => hP q (Finset.mem_insert_of_mem hq)
    obtain ⟨h5, h6⟩ := hP p (Finset.mem_insert_self _ _)
    refine ⟨min c p, max d p, lt_min h1 h5, (min_le_left _ _).trans_lt (h2.trans_le
      (le_max_left _ _)), max_lt h3 h6, fun q hq => ?_⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
    · exact ⟨(min_le_left _ _).trans (h4 q hq).1, (h4 q hq).2.trans (le_max_left _ _)⟩

variable {T : Subfield S.L}

/-- Let `P` be a finite set of positions on the right of `0`. Almost every place that is trivial on
the elements with the position `0` and on the elements with positions in `P`, but not on those with
positions in `P ∪ {0}`, is trivial on the elements with positions in any given finite set on the
right of `0`. -/
theorem ae_isTrivial_right [Countable S.L] (R : S.H.Repr) (h0 : a < 0 ∧ 0 < b) {P : Finset ℚ}
    (hP : ∀ p ∈ P, 0 < p ∧ p < b) : ∀ᵐ w ∂R.ν, IsTrivial R a b P w →
      ¬ IsTrivial R a b (insert 0 P) w → ∀ Q : Finset ℚ, (∀ q ∈ Q, 0 < q ∧ q < b) →
        IsTrivial R a b Q w := by
  have h1 (Q : Finset ℚ) : ∀ᵐ w ∂R.ν, IsTrivial R a b P w → ¬ IsTrivial R a b (insert 0 P) w →
      (∀ q ∈ Q, 0 < q ∧ q < b) → IsTrivial R a b Q w := by
    by_cases hQ : ∀ q ∈ Q, 0 < q ∧ q < b
    swap
    · exact .of_forall fun w _ _ h => absurd h hQ
    have h0P : (0 : ℚ) ∉ P := fun h => lt_irrefl _ (hP 0 h).1
    have h2 {p} (hp : p ∈ Q ∪ insert 0 P) : 0 ≤ p ∧ p < b := by
      rcases Finset.mem_union.1 hp with hp | hp
      · exact ⟨(hQ p hp).1.le, (hQ p hp).2⟩
      · rcases Finset.mem_insert.1 hp with rfl | hp
        exacts [⟨le_rfl, h0.2⟩, ⟨(hP p hp).1.le, (hP p hp).2⟩]
    filter_upwards [ae_not_isTrivial_erase_of_extreme (a := a) (b := b) R (J := Q)
      (J' := insert 0 P) (h := 0) (fun p hp => ⟨h0.1.trans_le (h2 hp).1, (h2 hp).2⟩)
      (Finset.mem_insert_self _ _) (fun h => lt_irrefl _ (hQ 0 h).1)
      (.inr fun p hp => (h2 hp).1)] with w hw hwP hw0 _
    by_contra h3
    refine hw h3 hw0 ?_
    rwa [Finset.erase_insert h0P]
  filter_upwards [ae_all_iff.2 h1] with w hw h2 h3 Q hQ using hw Q h2 h3 hQ

/-- **The Gauss property for finite sets of positions**, see `P0160.System.ae_gauss` for one
position. -/
theorem ae_gauss_finset [Countable S.L] (R : S.H.Repr) (h0 : a < 0 ∧ 0 < b)
    (hK : S.sector a b ∅ ≤ T) (hT : T ≤ S.sector a b {0}) [IsAlgClosed T] {n : ℕ} {y : Fin n → S.L}
    (hyT : ∀ i, y i ∈ T) (hy : AlgebraicIndependent (S.sector a b ∅) y)
    (hTy : ∀ c ∈ T, IsAlgebraic (Algebra.adjoin (S.sector a b ∅) (Set.range y)) c) {t z : S.L}
    (ht : t ∈ S.sector a b {0}) (hz : z ∈ S.sector a b {0}) (htT : t ∉ T)
    {G : Polynomial (Polynomial T)} (hG : G.Monic) (hGz : Polynomial.aevalAeval t z G = 0) {D : ℕ}
    (hli : LinearIndependent T fun ν : ℕ × Fin D => t ^ ν.1 * z ^ (ν.2 : ℕ)) {P : Finset ℚ}
    (hP : ∀ p ∈ P, 0 < p ∧ p < b) :
    ∀ᵐ w ∂R.ν, IsTrivial R a b {0} w → IsTrivial R a b P w →
      (∀ c ∈ T ⊔ S.sector a b P, lg R w c = 0) ∨
        ∀ (N : ℕ) (c : Fin N × Fin D → S.L), (∀ ν, c ν ∈ T ⊔ S.sector a b P) →
          R.abv w (∑ ν, c ν * (t ^ (ν.1 : ℕ) * z ^ (ν.2 : ℕ))) = ⨆ ν, R.abv w (c ν) := by
  classical
  obtain ⟨c, d, hc, hcd, hd, hPcd⟩ := exists_interval_of_finset h0.2 hP
  obtain ⟨φ, ha, hb, hφ00, hφ0, hφ1, hφ1'⟩ := exists_blocks h0.1 hc hcd hd
  -- the small positions
  have hleft (Q : Finset ℚ) : ∀ᵐ w ∂R.ν, IsTrivial R a b {0} w → ¬ IsTrivial R a b (insert 0 P) w →
      (∀ q ∈ Q, 0 ≤ q ∧ q < c) → IsTrivial R a b Q w := by
    by_cases hQ : ∀ q ∈ Q, 0 ≤ q ∧ q < c
    swap
    · exact .of_forall fun w _ _ h => absurd h hQ
    filter_upwards [ae_isTrivial_insert_or (a := a) (b := b) R (c := 0) h0 (J := P)
      (J' := Q.erase 0) (fun p hp => by
        rcases Finset.mem_union.1 hp with hp | hp
        · exact ⟨h0.1.trans (hP p hp).1, (hP p hp).2⟩
        · have := hQ p (Finset.mem_of_mem_erase hp)
          exact ⟨h0.1.trans_le this.1, this.2.trans (hcd.trans hd)⟩)
      (by simpa using fun h => lt_irrefl _ (hP 0 h).1)
      (Finset.disjoint_left.2 fun p hp hp' =>
        (hQ p (Finset.mem_of_mem_erase hp')).2.not_ge (hPcd p hp).1)] with w hw hw0 hwP _
    exact ((hw hw0).resolve_left hwP).mono fun q hq => by
      by_cases hq0 : q = 0
      · simp [hq0]
      · simp [hq0, hq]
  -- the Gauss property in the system of the blocks
  have hE : ((S.blocks φ).sector (-1) 2 ∅ : Subfield S.L) = S.sector a b ∅ :=
    blocks_sector_empty ha hb
  have hy' (K' : Subfield S.L) (h : K' = S.sector a b ∅) : AlgebraicIndependent K' y := by
    subst h
    exact hy
  have hTy' (K' : Subfield S.L) (h : K' = S.sector a b ∅) :
      ∀ c ∈ T, IsAlgebraic (Algebra.adjoin K' (Set.range y)) c := by
    subst h
    exact hTy
  have h0' : S.sector a b {0} ≤ (S.blocks φ).sector (-1) 2 {0} :=
    sector_le_blocks_sector ha hb fun p hp => by
      rw [Finset.mem_singleton.1 hp, hφ00]
      exact Finset.mem_singleton_self _
  have hP' : S.sector a b P ≤ (S.blocks φ).sector (-1) 2 {1} :=
    sector_le_blocks_sector ha hb fun p hp =>
      Finset.mem_singleton.2 (hφ1' p (hPcd p hp).1 (hPcd p hp).2)
  have hcount : Countable (S.blocks φ).L := inferInstanceAs (Countable S.L)
  let T' : Subfield (S.blocks φ).L := T
  have hclosed : IsAlgClosed T' := inferInstanceAs (IsAlgClosed T)
  have hgauss := ae_gauss (S := S.blocks φ) (a := -1) (b := 2) (T := T') R (by norm_num)
    (hE.le.trans hK) (hT.trans h0') hyT (hy' _ hE) (hTy' _ hE) (h0' ht) (h0' hz) htT hG hGz hli
    ⟨1, by norm_num, one_ne_zero⟩
  have hle : T ⊔ S.sector a b P ≤ S.sector a b (insert 0 P) :=
    sup_le (hT.trans (sector_mono (by simp))) (sector_mono (Finset.subset_insert _ _))
  have hle' : T ⊔ S.sector a b P ≤ (S.blocks φ).acomp (-1) 2 T' 1 :=
    sup_le (le_acomp (S := S.blocks φ) (T := T') 1)
      (hP'.trans (sector_le_acomp (S := S.blocks φ) (T := T') 1))
  filter_upwards [hgauss, ae_isTrivial_right R h0 hP, ae_all_iff.2 hleft] with w hw h1 h2 hw0 hwP
  by_cases hins : IsTrivial R a b (insert 0 P) w
  · exact .inl fun x hx => hins x (hle hx)
  have h3 : IsTrivial (S := S.blocks φ) R (-1) 2 {0} w := fun x hx => by
    obtain ⟨Q, hQ, hx'⟩ := (mem_blocks_sector (S := S) ha hb).1 hx
    exact h2 Q hw0 hins (fun q hq => hφ0 q (Finset.mem_singleton.1 (hQ q hq))) x hx'
  have h4 : IsTrivial (S := S.blocks φ) R (-1) 2 {1} w := fun x hx => by
    obtain ⟨Q, hQ, hx'⟩ := (mem_blocks_sector (S := S) ha hb).1 hx
    exact h1 hwP hins Q (fun q hq => by
      have h5 := hφ1 q (Finset.mem_singleton.1 (hQ q hq))
      exact ⟨hc.trans_le h5.1, h5.2.trans_lt hd⟩) x hx'
  rcases hw h3 h4 with h | h
  · exact .inl fun x hx => h x (hle' hx)
  · exact .inr fun N x hx => h N x fun ν => hle' (hx ν)

end Gauss

end System

end P0160
