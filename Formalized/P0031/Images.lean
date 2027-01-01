module

public import Formalized.P0031.Indifferent

/-!
# P0031: images of coded sets

This file corresponds to Section 8 of the paper. Let `M` and `N` be countable recursively saturated
models of Peano arithmetic, let `α` be an isomorphism from the automorphism group of `M` to that of
`N`, and let `Φ : M → N` be a bijection that preserves the order and satisfies `Φ (g x) = α g (Φ x)`
for all automorphisms `g` of `M` and all `x` (`P0031.IsCompatible α Φ`). The map `Φ` need not
respect the addition, and the image of a coded set need not be a coded set.

* `P0031.IsCompatible.exists_transport`: Lemma 8.1 of the paper. On pairs of one type the map `Φ`
  carries a function that is definable without parameters to such a function of `N`.
* `P0031.Uniform`: Definition 8.2 of the paper. All elements of the coded set have the same type.
* `P0031.IsCompatible.exists_trace`: Lemma 8.3 of the paper.
* `P0031.IsCompatible.exists_image`: Proposition 8.4 of the paper. The image of a uniform set is a
  coded set.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0031

variable {M N : Type} [ORingStructure M] [ORingStructure N]

/-- The situation of Section 8 of the paper: `α` is an isomorphism of the automorphism groups, and
`Φ` is a bijection that preserves the order and satisfies `Φ (g x) = α g (Φ x)`. -/
structure IsCompatible (α : aut M ≃* aut N) (Φ : M ≃ N) : Prop where
  lt_iff (x y : M) : Φ x < Φ y ↔ x < y
  map_apply (g : aut M) (x : M) : Φ ((g : Equiv.Perm M) x) = (α g : Equiv.Perm N) (Φ x)

/-- The situation is symmetric: the maps `α⁻¹` and `Φ⁻¹` have the same properties. -/
theorem IsCompatible.symm {α : aut M ≃* aut N} {Φ : M ≃ N} (h : IsCompatible α Φ) :
    IsCompatible α.symm Φ.symm where
  lt_iff x y := by rw [← h.lt_iff]; simp
  map_apply g x := by
    apply Φ.injective
    rw [h.map_apply]
    simp

/-- **Definition 8.2 of the paper.** The coded set `X` is **uniform**: all its elements have the
same type. -/
def Uniform [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (X : M) : Prop := ∀ x ∈ X, ∀ y ∈ X, SameType x y

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable M] [Countable N]
  {α : aut M ≃* aut N} {Φ : M ≃ N}

namespace IsCompatible

omit [Countable N] in
/-- **Lemma 8.1 (i) of the paper.** If `a` and `b` have the same type, then so have `Φ a` and `Φ b`.
The converse is the same statement for `Φ⁻¹`. -/
theorem sameType (h : IsCompatible α Φ) (hM : RecursivelySaturated ℒₒᵣ M) {a b : M}
    (hab : SameType a b) : SameType (Φ a) (Φ b) := by
  obtain ⟨g, hg, rfl⟩ := hab.exists_aut hM
  rw [h.map_apply ⟨g, hg⟩]
  exact .of_aut (α ⟨g, hg⟩).2 _

/-- **Lemma 8.1 (ii) of the paper**, for functions of two variables. -/
theorem exists_transport₂ (h : IsCompatible α Φ) (hM : RecursivelySaturated ℒₒᵣ M)
    (hN : RecursivelySaturated ℒₒᵣ N) {f : M → M → M}
    (hf : DefFun fun v : Fin 2 → M ↦ f (v 0) (v 1)) (a b : M) :
    ∃ f' : N → N → N, (DefFun fun v : Fin 2 → N ↦ f' (v 0) (v 1)) ∧
      ∀ x y, SameType ⟪a, b⟫ ⟪x, y⟫ → Φ (f x y) = f' (Φ x) (Φ y) := by
  -- the element `Φ (f a b)` is fixed by all automorphisms that fix `Φ a` and `Φ b`
  obtain ⟨F, hF, hFab⟩ := exists_defFun_of_forall_aut hN (a := ⟪Φ a, Φ b⟫) (x := Φ (f a b))
    fun k hk hkab ↦ by
      rw [aut_pair hk] at hkab
      obtain ⟨hka, hkb⟩ := pair_ext_iff.mp hkab
      set g := α.symm ⟨k, hk⟩ with hg
      have hgk (x : M) : Φ ((g : Equiv.Perm M) x) = k (Φ x) := by
        rw [h.map_apply, hg, MulEquiv.apply_symm_apply]
      have hga : (g : Equiv.Perm M) a = a := Φ.injective ((hgk a).trans hka)
      have hgb : (g : Equiv.Perm M) b = b := Φ.injective ((hgk b).trans hkb)
      rw [← hgk, hf.aut₂ g.2, hga, hgb]
  refine ⟨fun x y ↦ F ⟪x, y⟫, by show_definable [hF.app₁], fun x y hxy ↦ ?_⟩
  obtain ⟨g, hg, rfl, rfl⟩ := hxy.exists_aut_pair hM
  have hgΦ (x : M) : Φ (g x) = (α ⟨g, hg⟩ : Equiv.Perm N) (Φ x) := h.map_apply ⟨g, hg⟩ x
  change _ = F ⟪Φ (g a), Φ (g b)⟫
  rw [← hf.aut₂ hg, hgΦ, hgΦ, hgΦ, ← hFab, hF.aut₁ (α ⟨g, hg⟩).2, aut_pair (α ⟨g, hg⟩).2]

/-- **Lemma 8.1 (ii) of the paper**, for functions of one variable. -/
theorem exists_transport (h : IsCompatible α Φ) (hM : RecursivelySaturated ℒₒᵣ M)
    (hN : RecursivelySaturated ℒₒᵣ N) {f : M → M} (hf : DefFun fun v : Fin 1 → M ↦ f (v 0))
    (a : M) : ∃ f' : N → N, (DefFun fun v : Fin 1 → N ↦ f' (v 0)) ∧
      ∀ x, SameType a x → Φ (f x) = f' (Φ x) := by
  obtain ⟨F, hF, h⟩ := h.exists_transport₂ hM hN (f := fun x _ ↦ f x)
    (by show_definable [hf.app₁]) a a
  exact ⟨fun x ↦ F x x, by show_definable [hF.app₂], fun x hx ↦
    h x x (hx.map (f := fun x ↦ ⟪x, x⟫) (by show_definable))⟩

/-- **Lemma 8.3 of the paper.** If `X` is uniform and `U` is a coded subset of `N`, then the set of
all `x ∈ X` with `Φ x ∈ U` is coded in `M`. The paper allows definable sets `U`, but the image of
`X` is bounded, and so this is the same. -/
theorem exists_trace (h : IsCompatible α Φ) (hM : RecursivelySaturated ℒₒᵣ M)
    (hN : RecursivelySaturated ℒₒᵣ N) {X : M} (hX : Uniform X) (U : N) :
    ∃ T : M, ∀ x, x ∈ T ↔ x ∈ X ∧ Φ x ∈ U := by
  by_cases hne : ∃ x₀, x₀ ∈ X
  swap
  · exact ⟨0, fun x ↦ by simpa using fun hx ↦ absurd ⟨x, hx⟩ hne⟩
  obtain ⟨x₀, hx₀⟩ := hne
  -- the elements of the image of `X` lie below the element `Φ X`
  have hc (x : M) (hx : x ∈ X) : Φ x < Φ X := (h.lt_iff _ _).mpr (lt_of_mem hx)
  obtain ⟨V, W, hVW, hU⟩ := exists_indifferent_iff hN (Φ X) U
  obtain ⟨f, hf, hf'⟩ := h.symm.exists_transport₂ hN hM (f := fun u Z ↦ znth Z u)
    (by show_definable) (Φ x₀) V
  have key (x : M) (hx : x ∈ X) (Z : N) (hZ : Z ∈ ({V, W} : Set N)) :
      Φ.symm (znth Z (Φ x)) = f x (Φ.symm Z) := by
    rw [hf' (Φ x) Z (hVW.2 V (by simp) Z hZ _ (hc x₀ hx₀) _ (hc x hx)
      (h.sameType hM (hX x₀ hx₀ x hx))), Equiv.symm_apply_apply]
  obtain ⟨T, hT⟩ := DefPred.exists_code (P := fun v : Fin 4 → M ↦ v 0 ∈ v 1 ∧
    f (v 0) (v 2) = f (v 0) (v 3)) (by show_definable [hf.app₂]) ![X, Φ.symm V, Φ.symm W] X
  replace hT (x : M) : x ∈ T ↔ x < X ∧ x ∈ X ∧ f x (Φ.symm V) = f x (Φ.symm W) := hT x
  refine ⟨T, fun x ↦ (hT x).trans ?_⟩
  rw [and_iff_right_of_imp fun h ↦ lt_of_mem h.1]
  refine and_congr_right fun hx ↦ ?_
  rw [← key x hx V (by simp), ← key x hx W (by simp), Φ.symm.injective.eq_iff, hU _ (hc x hx)]

/-- **Step 1 of the proof of Proposition 8.4 of the paper.** Let `a` be the increasing enumeration
of a uniform set. Some definable function of `N` maps the image of every element of the set to the
image of the next element. -/
theorem exists_successor (h : IsCompatible α Φ) (hM : RecursivelySaturated ℒₒᵣ M)
    (hN : RecursivelySaturated ℒₒᵣ N) {X a b : M} (hX : Uniform X) (ha : IsInc a)
    (hb : lh a = b + 1) (haX : ∀ i < b + 1, znth a i ∈ X) :
    ∃ σ : N → N → N → N, (DefFun fun v : Fin 3 → N ↦ σ (v 0) (v 1) (v 2)) ∧
      ∃ p q, ∀ i < b, σ (Φ (znth a i)) p q = Φ (znth a (i + 1)) := by
  -- the two sequences without the last and without the first entry
  have hsub (f : (Fin 2 → M) → M) (hf : DefFun f) (hlt : ∀ i < b, f ![i, a] < b + 1)
      (hinc : ∀ i < b, ∀ j < i, f ![j, a] < f ![i, a]) :
      ∃ a', IsInc a' ∧ lh a' = b ∧ ∀ i < b, znth a' i = znth a (f ![i, a]) := by
    obtain ⟨a', ha', hl, h⟩ := DefFun.exists_code (f := fun v : Fin 2 → M ↦ znth (v 1) (f v))
      (by show_definable [hf.comp]) ![a] b
    replace h : ∀ i < b, znth a' i = znth a (f ![i, a]) := h
    refine ⟨a', ⟨ha', fun i hi j hj ↦ ?_⟩, hl, h⟩
    rw [hl] at hi
    rw [h i hi, h j (hj.trans hi)]
    exact ha.2 _ (hb ▸ hlt i hi) _ (hinc i hi j hj)
  obtain ⟨a₀, ha₀, hl₀, h₀⟩ := hsub (fun v ↦ v 0) (.proj 0) (fun i hi ↦ hi.trans (lt_add_one b))
    fun i _ j hj ↦ hj
  obtain ⟨a₁, ha₁, hl₁, h₁⟩ := hsub (fun v ↦ v 0 + 1) (by show_definable)
    (fun i hi ↦ add_lt_add_left hi 1) fun i _ j hj ↦ add_lt_add_left hj 1
  replace h₀ : ∀ i < b, znth a₀ i = znth a i := h₀
  replace h₁ : ∀ i < b, znth a₁ i = znth a (i + 1) := h₁
  have hm (i : M) (hi : i < b) : znth a i ∈ X ∧ znth a (i + 1) ∈ X :=
    ⟨haX i (hi.trans (lt_add_one b)), haX (i + 1) (add_lt_add_left hi 1)⟩
  obtain ⟨V, W, hVW, hVW'⟩ := exists_indifferent_eq hM (c := X) ha₀ ha₁ (hl₁.trans hl₀.symm)
    (fun i hi ↦ by rw [hl₀] at hi; rw [h₀ i hi]; exact lt_of_mem (hm i hi).1)
    (fun i hi ↦ by rw [hl₀] at hi; rw [h₁ i hi]; exact lt_of_mem (hm i hi).2)
  replace hVW' : ∀ i < b, znth V (znth a i) = znth W (znth a (i + 1)) := fun i hi ↦ by
    rw [← h₀ i hi, ← h₁ i hi]
    exact hVW' i (hl₀.symm ▸ hi)
  -- the function that maps `(u, Z)` to `Z(u)`, and the function that finds `u`
  let u₀ := znth a 0
  have hu₀ : u₀ ∈ X := haX 0 (by simp)
  have hty (u : M) (hu : u ∈ X) (Z : M) (hZ : Z ∈ ({V, W} : Set M)) :
      SameType ⟪u₀, V⟫ ⟪u, Z⟫ :=
    hVW.2 V (by simp) Z hZ _ (lt_of_mem hu₀) _ (lt_of_mem hu) (hX _ hu₀ _ hu)
  obtain ⟨f₁, hf₁, hf₁'⟩ := h.exists_transport₂ hM hN (f := fun u Z ↦ znth Z u)
    (by show_definable) u₀ V
  obtain ⟨F, hF, hF'⟩ := exists_least (P := fun v : Fin 3 → M ↦ v 0 < lh (v 2) ∧
    znth (v 2) (v 0) = v 1) (by show_definable)
  have hFu (u : M) (hu : u ∈ X) (Z : M) (hZ : Z ∈ ({V, W} : Set M)) :
      F ![znth Z u, Z] = u := by
    have hZ' := hVW.1 Z hZ
    have hu' : u < lh Z := (lt_of_mem hu).trans_le hZ'.2
    have h₂ := (hF' ![znth Z u, Z] ⟨u, hu', rfl⟩).1
    exact (hZ'.1.eq_iff h₂.1 hu').mp h₂.2
  obtain ⟨f₂, hf₂, hf₂'⟩ := h.exists_transport₂ hM hN (f := fun z Z ↦ F ![z, Z])
    (by show_definable [hF.comp]) (znth V u₀) V
  replace hf₂' (u : M) (hu : u ∈ X) (Z : M) (hZ : Z ∈ ({V, W} : Set M)) :
      Φ u = f₂ (Φ (znth Z u)) (Φ Z) := by
    have h₂ := (hty u hu Z hZ).map (f := fun x ↦ ⟪znth (π₂ x) (π₁ x), π₂ x⟫) (by show_definable)
    simp only [pi₁_pair, pi₂_pair] at h₂
    have h₃ := hf₂' _ _ h₂
    rwa [hFu u hu Z hZ] at h₃
  refine ⟨fun y p q ↦ f₂ (f₁ y p) q, by show_definable [hf₁.app₂, hf₂.app₂], Φ V, Φ W,
    fun i hi ↦ ?_⟩
  change f₂ (f₁ (Φ (znth a i)) (Φ V)) (Φ W) = _
  rw [← hf₁' _ _ (hty _ (hm i hi).1 V (by simp)), hVW' i hi,
    ← hf₂' _ (hm i hi).2 W (by simp)]

/-- **Proposition 8.4 of the paper.** The image of a uniform set is a coded set. By Lemma 8.1 (i)
it is uniform, too. -/
theorem exists_image (h : IsCompatible α Φ) (hM : RecursivelySaturated ℒₒᵣ M)
    (hN : RecursivelySaturated ℒₒᵣ N) {X : M} (hX : Uniform X) :
    ∃ Y : N, ∀ x, Φ x ∈ Y ↔ x ∈ X := by
  obtain ⟨a, ha, haX⟩ := exists_isInc_enum X
  rcases zero_or_succ (lh a) with hb | ⟨b, hb⟩
  · exact ⟨0, fun x ↦ by simp [haX, hb]⟩
  rw [hb] at haX
  have haX' (i : M) (hi : i < b + 1) : znth a i ∈ X := (haX _).mpr ⟨i, hi, rfl⟩
  obtain ⟨σ, hσ, p, q, hσ'⟩ := h.exists_successor hM hN hX ha hb haX'
  -- the iteration of `σ`, beginning with the image of the least element
  obtain ⟨G, hG, hG₀, hGs⟩ := exists_rec (F := fun v : Fin 5 → N ↦ σ (v 0) (v 3) (v 4))
    (hσ.comp (F := fun v : Fin 5 → N ↦ ![v 0, v 3, v 4]) (by show_definable))
      (z := fun v : Fin 3 → N ↦ v 0) (.proj 0)
  let z (j : N) : N := G ![j, Φ (znth a 0), p, q]
  have hz₀ : z 0 = Φ (znth a 0) := hG₀ ![Φ (znth a 0), p, q]
  have hzs (j : N) : z (j + 1) = σ (z j) p q := hGs j ![Φ (znth a 0), p, q]
  have hzle {j : N} (hj : ∀ i < j, z i < z (i + 1)) (l : N) : ∀ t, l + t ≤ j → z l ≤ z (l + t) := by
    refine DefPred.ind (P := fun v : Fin 6 → N ↦ v 1 + v 0 ≤ v 2 →
      G ![v 1, v 3, v 4, v 5] ≤ G ![v 1 + v 0, v 3, v 4, v 5]) (by show_definable [hG.comp])
        ![l, j, Φ (znth a 0), p, q] (fun _ ↦ ?_) fun t ih ht ↦ ?_
    · change z l ≤ z (l + 0)
      rw [add_zero]
    · replace ht : l + (t + 1) ≤ j := ht
      rw [← add_assoc] at ht
      have h₁ : z l ≤ z (l + t) := ih ((lt_add_one _).le.trans ht)
      change z l ≤ z (l + (t + 1))
      rw [← add_assoc]
      exact h₁.trans (hj _ (succ_le_iff_lt.mp ht)).le
  -- the set `U` of the paper
  obtain ⟨U, hU⟩ := DefPred.exists_code (P := fun v : Fin 4 → N ↦ ∃ j,
      (∀ i < j, G ![i, v 1, v 2, v 3] < G ![i + 1, v 1, v 2, v 3]) ∧ G ![j, v 1, v 2, v 3] = v 0)
    (by show_definable [hG.comp]) ![Φ (znth a 0), p, q] (Φ (znth a b) + 1)
  replace hU (y : N) : y ∈ U ↔ y ≤ Φ (znth a b) ∧ ∃ j, (∀ i < j, z i < z (i + 1)) ∧ z j = y := by
    rw [← lt_succ_iff_le]
    exact hU y
  have hΦle {i j : M} (hj : j < b + 1) (hij : i ≤ j) : Φ (znth a i) ≤ Φ (znth a j) := by
    rcases hij.lt_or_eq with hij | rfl
    exacts [((h.lt_iff _ _).mpr (ha.2 j (hb ▸ hj) i hij)).le, le_rfl]
  -- every element of the image of `X` belongs to `U`
  have hXU : ∀ i, i ≤ b → Φ (znth a i) ∈ U := by
    obtain ⟨T, hT⟩ := h.exists_trace hM hN hX U
    suffices ∀ i, i ≤ b → znth a i ∈ T from fun i hi ↦ ((hT _).mp (this i hi)).2
    refine DefPred.ind (P := fun v : Fin 4 → M ↦ v 0 ≤ v 2 → znth (v 1) (v 0) ∈ v 3)
      (by show_definable) ![a, b, T] (fun _ ↦ ?_) fun i ih hi ↦ ?_
    · refine (hT _).mpr ⟨haX' 0 (by simp), (hU _).mpr ⟨hΦle (lt_add_one b) (by simp), 0, ?_, hz₀⟩⟩
      simp
    · replace hi : i + 1 ≤ b := hi
      have hi' : i < b := succ_le_iff_lt.mp hi
      replace ih : znth a i ∈ T := ih hi'.le
      change znth a (i + 1) ∈ T
      obtain ⟨-, j, hj, hj'⟩ := (hU _).mp ((hT _).mp ih).2
      have h₁ : z (j + 1) = Φ (znth a (i + 1)) := by rw [hzs, hj', hσ' i hi']
      refine (hT _).mpr ⟨haX' _ (add_lt_add_left hi' 1), (hU _).mpr
        ⟨hΦle (lt_add_one b) hi, j + 1, fun l hl ↦ ?_, h₁⟩⟩
      rcases (lt_succ_iff_le.mp hl).lt_or_eq with hl | rfl
      · exact hj l hl
      · rw [h₁, hj', h.lt_iff]
        exact ha.2 _ (hb ▸ add_lt_add_left hi' 1) i (lt_add_one i)
  -- every element of `U` belongs to the image of `X`
  have hUX (y : N) (hy : y ∈ U) : ∃ x ∈ X, Φ x = y := by
    obtain ⟨hyb, j, hj, rfl⟩ := (hU y).mp hy
    obtain ⟨U', hU'⟩ := DefPred.exists_code (P := fun v : Fin 1 → N ↦ v 0 = v 0)
      (by show_definable) ![] (z j + 1)
    replace hU' (y : N) : y ∈ U' ↔ y ≤ z j := by
      rw [← lt_succ_iff_le]
      exact (hU' y).trans (and_iff_left rfl)
    obtain ⟨T, hT⟩ := h.exists_trace hM hN hX U'
    simp only [hU'] at hT
    by_cases hbT : znth a b ∈ T
    · exact ⟨_, haX' b (lt_add_one b), ((hT _).mp hbT).2.antisymm hyb⟩
    -- the least element of `X` whose image is greater than `z j`
    obtain ⟨i, ⟨hi, hiT⟩, hmin⟩ := DefPred.exists_min (P := fun v : Fin 4 → M ↦ v 0 ≤ v 2 ∧
      znth (v 1) (v 0) ∉ v 3) (by show_definable) ![a, b, T] ⟨b, le_rfl, hbT⟩
    replace hi : i ≤ b := hi
    replace hiT : znth a i ∉ T := hiT
    replace hmin (l : M) (hl : l < i) : znth a l ∈ T := by
      by_contra h
      exact hmin l hl ⟨hl.le.trans hi, h⟩
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · refine absurd ((hT _).mpr ⟨haX' 0 (by simp), ?_⟩) hiT
      have := hzle hj 0 j (by simp)
      rwa [zero_add, hz₀] at this
    have hi' : i < b := succ_le_iff_lt.mp hi
    have hi₁ := ((hT _).mp (hmin i (lt_add_one i))).2
    have hi₂ : z j < Φ (znth a (i + 1)) := by
      by_contra! h₁
      exact hiT ((hT _).mpr ⟨haX' _ (add_lt_add_left hi' 1), h₁⟩)
    obtain ⟨-, l, hl, hl'⟩ := (hU _).mp (hXU i hi'.le)
    refine ⟨_, haX' i (hi'.trans (lt_add_one b)), ?_⟩
    rw [← hl']
    rcases lt_trichotomy l j with h₁ | rfl | h₁
    · obtain ⟨t, ht⟩ := exists_add_of_le (succ_le_iff_lt.mpr h₁)
      have h₂ := hzle hj (l + 1) t ht.ge
      rw [← ht, hzs, hl', hσ' i hi'] at h₂
      exact absurd hi₂ h₂.not_gt
    · rfl
    · obtain ⟨t, ht⟩ := exists_add_of_le (succ_le_iff_lt.mpr h₁)
      have h₂ := hzle hl (j + 1) t ht.ge
      rw [← ht, hl'] at h₂
      exact absurd ((hl j h₁).trans_le (h₂.trans hi₁)) (_root_.lt_irrefl _)
  refine ⟨U, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · obtain ⟨x', hx', h₁⟩ := hUX _ hx
    exact Φ.injective h₁ ▸ hx'
  · obtain ⟨i, hi, rfl⟩ := (haX x).mp hx
    exact hXU i (lt_succ_iff_le.mp hi)

end IsCompatible

end P0031
