module

public import Formalized.P0021.FiniteChoice
public import Formalized.P0021.Radii
import Formalized.Common.EncardUnion

/-!
# Families of sets with bounded multiplicity

Let `M` be a sort of the algebraically closed valued field `K` such that no infinite definable
subset of `M` is covered by the residue field, or is in a finite-to-finite correspondence with a
subset of a power of `K/O` or of the value group (`P0021.NoKinds`). Let `S w`, for `w` in `M`, be a
definable family of subsets of `K` such that every point belongs to at most `N` of them. Then only
finitely many of the sets are infinite (`P0021.NoKinds.exists_encard_infinite_le`), and there is a
bound that is uniform in definable families. The same is true for subsets of `K ^ n` that contain a
box (`P0021.NoKinds.exists_encard_box_le`).

This replaces Fact 7.2 (a) of the paper, the theorem that every infinite definable set is related to
one of the four sets `K`, `K/O`, the residue field and the value group. For the proof we map `w` to
the largest radius of an open ball in which `S w` is generic, then to the closed balls of this
radius that contain such an open ball, and then to the residue class of the open ball. The values
are in the value group, in `K/O`, and in the residue field. So by the hypothesis all these maps have
only finitely many values.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u

namespace P0021

variable {K : Type u} [Field K] [ValuedField K]

variable (K) in
/-- No infinite definable subset of the sort `M` is covered by the residue field, or is in a
finite-to-finite correspondence with a subset of a power of `K/O` or of the value group. -/
structure NoKinds (M : Type*) [PlotSpace valLang K M] : Prop where
  finite_of_cov : ∀ A : Set M, DefSet[K] A → Cov K A → A.Finite
  finite_of_corr_D : ∀ A : Set M, DefSet[K] A → Corr K (D K) A → A.Finite
  finite_of_corr_Γ : ∀ A : Set M, DefSet[K] A → Corr K (Γ K) A → A.Finite

variable [IsAlgClosed K] {M : Type*} [PlotSpace valLang K M] [IsSort valLang K M]

omit [IsAlgClosed K] [IsSort valLang K M] in
/-- A finite-to-finite correspondence with a subset of a sort is one with a subset of a power. -/
theorem Corr.of_sort {S : Type*} [PlotSpace valLang K S] {A : Set M} {G : Set (M × S)}
    (hG : DefSet[K] G) {N : ℕ} (h₁ : ∀ a, {y | (a, y) ∈ G}.encard ≤ N)
    (h₂ : ∀ y, {a | (a, y) ∈ G}.encard ≤ N) (h : ∀ a ∈ A, ∃ y, (a, y) ∈ G) : Corr K S A := by
  have hinj : Function.Injective fun y : Unit → S => y () := fun y y' h => funext fun _ => h
  refine ⟨Unit, inferInstance, N, {p | (p.1, p.2 ()) ∈ G}, ?_, fun a => ?_, fun y => h₂ (y ()),
    fun a ha => (h a ha).elim fun y hy => ⟨fun _ => y, hy⟩⟩
  · exact hG.comp (g := fun p : M × (Unit → S) => (p.1, p.2 ())) (by fun_prop)
  · refine le_trans ?_ (h₁ a)
    rw [← hinj.encard_image]
    refine encard_le_encard ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hy

section OneVariable

variable {X : Type*} [PlotSpace valLang K X] [IsSort valLang K X] {S : X → M → Set K}

omit [PlotSpace valLang K M] [IsSort valLang K M] in
/-- At most `N` of the sets are generic in a given open ball. -/
theorem encard_gen_le {S : M → Set K} {N : ℕ} (hN : ∀ x, {w | x ∈ S w}.encard ≤ N) (a : K)
    (g : Γ K) : {w | Gen (S w) a g}.encard ≤ N := by
  by_contra h
  obtain ⟨w, hw, hw'⟩ := encard_gt_iff_exists_fin.1 h
  choose ρ hρ hρ' using hw'
  obtain ⟨i, hi⟩ := Finite.exists_max ρ
  obtain ⟨x, hx, hx', -⟩ := exists_v_sub_mem (hρ i) a finite_empty
  exact encard_gt_iff_exists_fin.2 ⟨w, hw, fun j => hρ' j x ((hi j).trans_lt hx) hx'⟩ (hN x)

/-- For a given radius `v h` and a given closed ball of this radius only a bounded number of the
sets are generic in an open ball of this radius that is contained in the closed ball. The open balls
are given by elements of the residue field. -/
theorem exists_encard_mem_genBalls_le (hM : NoKinds K M)
    (hS : Def[K] fun p : X × M => S p.1 p.2) {N : ℕ} (hN : ∀ c x, {w | x ∈ S c w}.encard ≤ N) :
    ∃ N' : ℕ, ∀ c h b, {w | b ∈ genBalls (S c w) h}.encard ≤ N' := by
  -- the sets that are generic in the open ball with the residue class `α`
  let Z (c : X × (K × K)) (α : Fin 1 → k K) : Set M :=
    {w | ∃ a, (v (c.2.1⁻¹ * a - c.2.2) ≤ 1 ∧ rs (c.2.1⁻¹ * a - c.2.2) = α 0) ∧
      Gen (S c.1 w) a (v c.2.1)}
  have hZ : Def[K] fun p : (X × (K × K)) × (Fin 1 → k K) => Z p.1 p.2 := by
    refine .ofPred (.exists_sort (.and (by fun_prop) (def_gen (hS.comp (g := fun q :
      (((X × (K × K)) × (Fin 1 → k K)) × M) × K => (q.1.1.1.1, q.1.2)) (by fun_prop))
        (by fun_prop) (by fun_prop))))
  have hZN (c) (α) : (Z c α).encard ≤ N := by
    by_cases hne : (Z c α).Nonempty
    · obtain ⟨w₀, a₀, ⟨h₁, h₂⟩, h₀⟩ := hne
      have hh : c.2.1 ≠ 0 := fun h => h₀.ne_zero (by rw [h, map_zero])
      refine (encard_le_encard fun w hw => ?_).trans (encard_gen_le (hN c.1) a₀ (v c.2.1))
      obtain ⟨a, ⟨h₃, h₄⟩, h₅⟩ := hw
      refine h₅.congr ?_
      have h₆ := (rs_eq_rs h₁ h₃).1 (h₂.trans h₄.symm)
      have h₇ : c.2.1⁻¹ * a₀ - c.2.2 - (c.2.1⁻¹ * a - c.2.2) = c.2.1⁻¹ * (a₀ - a) := by ring
      rwa [h₇, map_mul, map_inv₀, inv_mul_eq_div, div_lt_one₀ (v_pos hh)] at h₆
    · rw [not_nonempty_iff_eq_empty.1 hne, encard_empty]
      exact zero_le
  obtain ⟨N', hN'⟩ := exists_encard_iUnion_le hZ hZN
  refine ⟨N', fun c h b => ?_⟩
  obtain ⟨y, rfl⟩ := mkD_surjective b
  have h₁ : {w | mkD y ∈ genBalls (S c w) h} = ⋃ α, Z (c, (h, y)) α := by
    ext w
    simp only [mem_iUnion]
    constructor
    · rintro ⟨a, ha, ha'⟩
      exact ⟨fun _ => rs (h⁻¹ * a - y), a, ⟨mkD_eq_mkD.1 ha, rfl⟩, ha'⟩
    · rintro ⟨α, a, ⟨ha, -⟩, ha'⟩
      exact ⟨a, mkD_eq_mkD.2 ha, ha'⟩
  rw [h₁]
  refine hN' (c, (h, y)) (hM.finite_of_cov _ ?_ ⟨1, N, Z (c, (h, y)), ?_, hZN _, subset_rfl⟩)
  · rw [← h₁]
    have hS' : Def[K] fun w => S c w := hS.comp (g := fun w => (c, w)) (by fun_prop)
    def_set
  · exact hZ.comp (g := fun α => ((c, (h, y)), α)) (by fun_prop)

/-- The set `O` is bounded and generic in an open ball of radius `g`, and `g` is the largest radius
with this property. -/
def IsMaxRadius (O : Set K) (g : Γ K) : Prop :=
  (∃ ρ : Γ K, ∀ x, x ∈ O → v x ≤ ρ) ∧ (∃ a, Gen O a g) ∧ ∀ g', (∃ a, Gen O a g') → g' ≤ g

omit [IsAlgClosed K] [IsSort valLang K X] in
@[fun_prop]
theorem def_isMaxRadius {O : X → Set K} {g : X → Γ K} (hO : Def[K] O) (hg : Def[K] g) :
    Def[K] fun x => IsMaxRadius (O x) (g x) := by
  unfold IsMaxRadius
  fun_prop

/-- For a given radius only a bounded number of the sets have this radius as their largest one. -/
theorem exists_encard_isMaxRadius_le (hM : NoKinds K M)
    (hS : Def[K] fun p : X × M => S p.1 p.2) {N : ℕ} (hN : ∀ c x, {w | x ∈ S c w}.encard ≤ N) :
    ∃ N' : ℕ, ∀ c h, {w | IsMaxRadius (S c w) (v h)}.encard ≤ N' := by
  obtain ⟨N₂, hN₂⟩ := exists_encard_mem_genBalls_le hM hS hN
  have hSw (c : X) (w : M) : DefSet[K] (S c w) := hS.isDefinableSetOver (x := (c, w)) (by fun_prop)
  have hfin {c : X} {w : M} {h : K} (hw : IsMaxRadius (S c w) (v h)) :
      (genBalls (S c w) h).Finite := finite_genBalls (hSw c w) hw.1 hw.2.2
  -- a bound for the number of balls
  obtain ⟨N₃, hN₃⟩ := exists_infinite_or_encard_le (X := (X × M) × K)
    (A := fun p => genBalls (S p.1.1 p.1.2) p.2)
    (def_genBalls (hS.comp (g := fun p : (X × M) × K => p.1) (by fun_prop)) .snd)
  -- the balls that belong to one of the sets
  let V (p : X × K) : Set (D K) := {b | ∃ w, IsMaxRadius (S p.1 w) (v p.2) ∧
    b ∈ genBalls (S p.1 w) p.2}
  have hV : Def[K] V := by
    have h₁ : Def[K] fun q : ((X × K) × D K) × M => S q.1.1.1 q.2 :=
      hS.comp (g := fun q : ((X × K) × D K) × M => (q.1.1.1, q.2)) (by fun_prop)
    exact .ofPred (.exists_sort (.and (def_isMaxRadius h₁ (by fun_prop))
      (.mem (def_genBalls h₁ (by fun_prop)) (by fun_prop))))
  obtain ⟨N₄, hN₄⟩ := exists_infinite_or_encard_le hV
  refine ⟨N₄ * N₂, fun c h => ?_⟩
  have hSc : Def[K] fun w => S c w := hS.comp (g := fun w => (c, w)) (by fun_prop)
  have hW : DefSet[K] {w | IsMaxRadius (S c w) (v h)} := by def_set
  -- only finitely many sets have the largest radius `v h`, because of the balls
  have hWfin : {w | IsMaxRadius (S c w) (v h)}.Finite := by
    refine hM.finite_of_corr_D _ hW (Corr.of_sort
      (G := {p | IsMaxRadius (S c p.1) (v h) ∧ p.2 ∈ genBalls (S c p.1) h}) (N := N₂ + N₃) ?_
      (fun w => ?_) (fun b => ?_) fun w hw => ?_)
    · have h₁ : Def[K] fun p : M × D K => S c p.1 := hSc.comp .fst
      def_set
    · by_cases hw : IsMaxRadius (S c w) (v h)
      · refine (encard_le_encard (by rintro b ⟨-, hb⟩; exact hb)).trans
          (((hN₃ ((c, w), h)).resolve_left (not_infinite.2 (hfin hw))).trans ?_)
        exact_mod_cast Nat.le_add_left _ _
      · refine (encard_eq_zero.2 (eq_empty_of_forall_notMem fun b hb => ?_)).trans_le zero_le
        exact hw hb.1
    · refine (encard_le_encard (by rintro w ⟨-, hw⟩; exact hw)).trans ((hN₂ c h b).trans ?_)
      exact_mod_cast Nat.le_add_right _ _
    · obtain ⟨a, ha⟩ := hw.2.1
      exact ⟨mkD (h⁻¹ * a), hw, a, rfl, ha⟩
  have hVfin : (V (c, h)).Finite := by
    refine (hWfin.biUnion fun w hw => hfin hw).subset ?_
    rintro b ⟨w, hw, hb⟩
    exact mem_biUnion (x := w) hw hb
  have h₁ : {w | IsMaxRadius (S c w) (v h)} ⊆ ⋃ b ∈ V (c, h), {w | b ∈ genBalls (S c w) h} := by
    intro w hw
    obtain ⟨a, ha⟩ := hw.2.1
    exact mem_biUnion (x := mkD (h⁻¹ * a)) ⟨w, hw, a, rfl, ha⟩ ⟨a, rfl, ha⟩
  refine (encard_le_encard h₁).trans ?_
  rw [Nat.cast_mul]
  exact encard_biUnion_le_mul ((hN₄ (c, h)).resolve_left (not_infinite.2 hVfin))
    fun b _ => hN₂ c h b

/-- **Families with bounded multiplicity.** If every point belongs to at most `N` of the sets `S w`,
for `w` in `M`, then only a bounded number of these sets are infinite. -/
theorem NoKinds.exists_encard_infinite_le (hM : NoKinds K M)
    (hS : Def[K] fun p : X × M => S p.1 p.2) {N : ℕ} (hN : ∀ c x, {w | x ∈ S c w}.encard ≤ N) :
    ∃ N' : ℕ, ∀ c, {w | (S c w).Infinite}.encard ≤ N' := by
  obtain ⟨N₅, hN₅⟩ := exists_encard_isMaxRadius_le hM hS hN
  have hSw (c : X) (w : M) : DefSet[K] (S c w) := hS.isDefinableSetOver (x := (c, w)) (by fun_prop)
  -- the largest radii
  let V (c : X) : Set (Γ K) := {g | ∃ w, IsMaxRadius (S c w) g}
  have hV : Def[K] V := .ofPred (.exists_sort (def_isMaxRadius (hS.comp
    (g := fun q : (X × Γ K) × M => (q.1.1, q.2)) (by fun_prop)) (by fun_prop)))
  obtain ⟨N₆, hN₆⟩ := exists_infinite_or_encard_le hV
  refine ⟨N₆ * N₅ + N, fun c => ?_⟩
  have hSc : Def[K] fun w => S c w := hS.comp (g := fun w => (c, w)) (by fun_prop)
  have hN₅' (g : Γ K) : {w | IsMaxRadius (S c w) g}.encard ≤ N₅ := by
    obtain ⟨h, rfl⟩ := v_surjective g
    exact hN₅ c h
  have huniq {w : M} {g g' : Γ K} (h : IsMaxRadius (S c w) g) (h' : IsMaxRadius (S c w) g') :
      g = g' := le_antisymm (h'.2.2 g h.2.1) (h.2.2 g' h'.2.1)
  -- only finitely many of the sets are bounded, because of the radii
  have hWfin : {w | ∃ g, IsMaxRadius (S c w) g}.Finite := by
    refine hM.finite_of_corr_Γ _ (by def_set) (Corr.of_sort (G := {p | IsMaxRadius (S c p.1) p.2})
      (N := N₅ + 1) ?_ (fun w => ?_) (fun g => ?_) fun w hw => hw)
    · have h₁ : Def[K] fun p : M × Γ K => S c p.1 := hSc.comp .fst
      def_set
    · refine le_trans (encard_le_one_iff.2 fun g g' h h' => huniq h h') ?_
      exact_mod_cast Nat.le_add_left _ _
    · exact (hN₅' g).trans (by exact_mod_cast Nat.le_add_right _ _)
  have hVfin : (V c).Finite := by
    choose! g hg using fun w (hw : w ∈ {w | ∃ g, IsMaxRadius (S c w) g}) => hw
    refine (hWfin.image g).subset ?_
    rintro g' ⟨w, hw⟩
    exact ⟨w, ⟨g', hw⟩, huniq (hg w ⟨g', hw⟩) hw⟩
  -- the sets that contain all elements of a large value
  have h₂ : {w | ∃ ρ : Γ K, ∀ x, ρ < v x → x ∈ S c w}.encard ≤ N := by
    by_contra h
    obtain ⟨w, hw, hw'⟩ := encard_gt_iff_exists_fin.1 h
    choose ρ hρ using hw'
    obtain ⟨i, hi⟩ := Finite.exists_max ρ
    obtain ⟨y, hy⟩ := v_surjective (ρ i)
    obtain ⟨x, hx⟩ := (O K).exists_lt_valuation ValuedField.ne_top y
    have hx' : ρ i < v x := hy ▸ hx
    exact encard_gt_iff_exists_fin.2 ⟨w, hw, fun j => hρ j x ((hi j).trans_lt hx')⟩ (hN c x)
  have h₁ : {w | (S c w).Infinite} ⊆ (⋃ g ∈ V c, {w | IsMaxRadius (S c w) g}) ∪
      {w | ∃ ρ : Γ K, ∀ x, ρ < v x → x ∈ S c w} := by
    intro w hw
    obtain ⟨ρ, hρ | hρ⟩ := exists_annulus_top (hSw c w)
    · exact .inr ⟨ρ, hρ⟩
    · have hbdd : ∃ ρ : Γ K, ∀ x ∈ S c w, v x ≤ ρ := ⟨ρ, fun x hx => not_lt.1 fun h => hρ x h hx⟩
      obtain ⟨g, hg, hg'⟩ := exists_max_radius (hSw c w) hbdd hw
      exact .inl (mem_biUnion (x := g) ⟨w, hbdd, hg, hg'⟩ ⟨hbdd, hg, hg'⟩)
  refine (encard_le_encard h₁).trans ((encard_union_le _ _).trans ?_)
  rw [Nat.cast_add, Nat.cast_mul]
  exact add_le_add (encard_biUnion_le_mul ((hN₆ c).resolve_left (not_infinite.2 hVfin))
    fun g _ => hN₅' g) h₂

end OneVariable

/-! ### Several variables -/

/-- The subset `S` of `K ^ n` contains a box: all points whose coordinates are close to those of a
given point. -/
def HasBox {n : ℕ} (S : Set (Fin n → K)) : Prop :=
  ∃ (a : Fin n → K) (ρ : Γ K), ρ ≠ 0 ∧ ∀ y : Fin n → K, (∀ i, v (y i - a i) < ρ) → y ∈ S

omit [IsAlgClosed K] in
@[fun_prop]
theorem def_hasBox {X : Type*} [PlotSpace valLang K X] {n : ℕ} {S : X → Set (Fin n → K)}
    (hS : Def[K] S) : Def[K] fun x => HasBox (S x) := by
  unfold HasBox
  fun_prop

/-- The version of `NoKinds.exists_encard_infinite_le` for several variables. -/
theorem NoKinds.exists_encard_box_le (hM : NoKinds K M) (n : ℕ) : ∀ {β : Type} [Finite β]
    {S : (β → K) → M → Set (Fin n → K)}, (Def[K] fun p : (β → K) × M => S p.1 p.2) → ∀ {N : ℕ},
      (∀ c x, {w | x ∈ S c w}.encard ≤ N) →
        ∃ N' : ℕ, ∀ c, {w | HasBox (S c w)}.encard ≤ N' := by
  induction n with
  | zero =>
    intro β _ S hS N hN
    refine ⟨N, fun c => (encard_le_encard ?_).trans (hN c default)⟩
    rintro w ⟨a, ρ, -, h⟩
    exact h _ fun i => i.elim0
  | succ n ih =>
    intro β _ S hS N hN
    -- fix the first coordinate
    obtain ⟨N₁, hN₁⟩ := ih (β := β ⊕ Unit) (S := fun c w =>
      {y | (Fin.cons (c (.inr ())) y : Fin (n + 1) → K) ∈ S (fun b => c (.inl b)) w}) (by
        refine .ofPred (.mem (hS.comp (g := fun q : ((β ⊕ Unit → K) × M) × (Fin n → K) =>
          (fun b => q.1.1 (.inl b), q.1.2)) (by fun_prop)) (by fun_prop))) (N := N)
      fun c y => hN _ _
    have hdef : Def[K] fun p : (β → K) × M => {x : K | HasBox
        {y : Fin n → K | (Fin.cons x y : Fin (n + 1) → K) ∈ S p.1 p.2}} := by
      refine .ofPred (def_hasBox (.ofPred (.mem (hS.comp (g := fun q :
        (((β → K) × M) × K) × (Fin n → K) => q.1.1) (by fun_prop)) (by fun_prop))))
    obtain ⟨N₂, hN₂⟩ := hM.exists_encard_infinite_le (S := fun c w => {x : K | HasBox
      {y : Fin n → K | (Fin.cons x y : Fin (n + 1) → K) ∈ S c w}}) hdef (N := N₁) fun c x =>
        hN₁ (Sum.elim c fun _ => x)
    refine ⟨N₂, fun c => (encard_le_encard ?_).trans (hN₂ c)⟩
    rintro w ⟨a, ρ, hρ, h⟩
    refine (infinite_ball (a 0) hρ).mono fun x hx => ⟨fun i => a i.succ, ρ, hρ, fun y hy => ?_⟩
    refine h _ (Fin.cases ?_ fun i => ?_)
    · simpa using hx
    · simpa using hy i

end P0021
