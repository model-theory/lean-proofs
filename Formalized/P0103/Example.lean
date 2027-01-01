module

public import Formalized.P0103.Defs
public import Formalized.P0103.Structure
import Formalized.P0103.Criterion
import Formalized.P0103.Helly
import Formalized.P0103.Ramsey

/-!
# A formula without ULCFS whose conjunctions are resilient

We consider the structure `P0103.Carrier r` for a directed graph `r` without closed walks of length
at most `4`, and its complete theory. Let `φ(x; y)` be the formula `P0103.largeFormula`, which says
that `x` belongs to the set `D (outer r v)` of the parameter `y = (v, D)`.

* `P0103.isResilientFor_conjCopies_largeFormula`: **all formulas `φ(x; y₁) ∧ … ∧ φ(x; yₜ)` are
  resilient.** By the criterion `FirstOrder.Language.isResilientFor_conjCopies` this follows from
  the Helly property (`P0103.exists_forall_inLarge`) and from the theorem on pairs
  (`P0103.exists_pairCover`).
* `P0103.not_hasULCFSFor_largeFormula`: suppose that for every `n` there is a finite set `W` of
  vertices in which any `n` vertices are dominated by a vertex in `W`. Then **`φ(x; y)` does not
  have ULCFS for `k = 2`.** For given `Δ` and `n` we take for `B` the set of all parameters
  `(v, v ^ j (core r v))` with `v ∈ W` and `0 ≤ j < R` for a large number `R`, and the type of `1`
  over `B`. If `C` is a subset of `B` with at most `n` elements, then a vertex `w` in `W` dominates
  all vertices that occur in `C`. Multiplication by powers of `w` fixes the elements of `C` and
  moves the parameters `(w, w ^ j (core r w))`. By Ramsey's theorem some of these parameters form a
  sequence that is indiscernible for `Δ` over `C`, and after a translation it begins with
  `(w, core r w)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FreeGroup Set

namespace P0103

variable {V : Type} [DecidableEq V] {r : V → V → Prop}

/-- The formula `φ(x; y)` with the parameter `y` is true for the elements of `D_y (outer r v)`. -/
theorem realize_largeFormula_param {a : Fin 1 → Carrier r} {y : Par r} :
    largeFormula.Realize (Sum.elim a fun _ => param y) ↔ ∃ x, a 0 = point x ∧ InLarge x y := by
  rw [realize_largeFormula]
  constructor
  · intro h
    obtain ⟨x, y', hx, hy, h⟩ := h.exists_eq
    exact ⟨x, hx, Sum.inr_injective hy ▸ h⟩
  · rintro ⟨x, hx, h⟩
    rw [hx]
    exact h

/-- **All conjunctions of the formula `x ∈ D_y (outer r v)` are resilient.** -/
theorem isResilientFor_conjCopies_largeFormula (hr : NoShortCycles r) (ι : Type) [Finite ι] :
    (lang.completeTheory (Carrier r)).IsResilientFor (largeFormula.conjCopies ι) := by
  choose μ hμ using exists_formula_pairCover (r := r)
  obtain ⟨n, hn⟩ := exists_pairCover hr
  refine isResilientFor_conjCopies (N := Carrier r) (fun K _ y h => ?_)
    (fun p : (Fin 2 → Fin 3) × Bool => μ p.1 p.2) (n := n) (fun y hy ⟨x, hx⟩ => ?_) ι
  · -- the Helly property
    have hy (k) : ∃ z, y k = fun _ => param z := by
      obtain ⟨x, hx, -⟩ := h k k
      obtain ⟨-, z, -, hz, -⟩ := (realize_largeFormula.1 hx).exists_eq
      exact ⟨z, funext fun l => by rw [Subsingleton.elim l 0, hz]⟩
    choose z hz using hy
    obtain rfl : y = fun k _ => param (z k) := funext hz
    simp only [realize_largeFormula_param] at h ⊢
    obtain ⟨x, hx⟩ := exists_forall_inLarge hr (y := z) fun k l => by
      obtain ⟨_, ⟨x, hx, h₁⟩, x', hx', h₂⟩ := h k l
      exact ⟨x, h₁, Sum.inl_injective (hx.symm.trans hx') ▸ h₂⟩
    exact ⟨fun _ => point x, fun k => ⟨x, rfl, hx k⟩⟩
  · -- pairs
    have hy' (s i) : ∃ z, y s i = fun _ => param z := by
      obtain ⟨-, z, -, hz, -⟩ := (realize_largeFormula.1 (hx s i)).exists_eq
      exact ⟨z, funext fun l => by rw [Subsingleton.elim l 0, hz]⟩
    choose z hz using hy'
    obtain rfl : y = fun s i _ => param (z s i) := funext fun s => funext (hz s)
    simp only [realize_largeFormula_param] at hx
    -- the common solution `p`, and the translation that moves it to `1`
    obtain ⟨p, hp⟩ : ∃ p, ∀ s i, InLarge p (z s i) := by
      rcases isEmpty_or_nonempty (Fin n) with h | ⟨⟨i⟩⟩
      · exact ⟨1, fun _ i => isEmptyElim i⟩
      · obtain ⟨p, hp, -⟩ := hx 0 i
        refine ⟨p, fun s i => ?_⟩
        obtain ⟨x', hx', h⟩ := hx s i
        exact Sum.inl_injective (hp.symm.trans hx') ▸ h
    obtain ⟨t, d, i, k, hk, ⟨x', hx'⟩, h⟩ := hn (fun s i => p⁻¹ • z s i)
      (fun s i j hij => hy s (congrArg (fun z _ => param z) (smul_left_cancel _ hij)))
      fun s i => by simpa using (inLarge_smul p⁻¹).2 (hp s i)
    have key (a : Fin 1 → Carrier r) :
        (μ t d).Realize (Sum.elim a fun q => param (z q.1.1 (k q.1.1 q.1.2))) ↔
          ∃ x, translation p⁻¹ (a 0) = point x ∧
            PairCover t d x fun s l => p⁻¹ • z s (k s l) := by
      rw [← StrongHomClass.realize_formula (translation p⁻¹), Sum.comp_elim]
      exact hμ t d (translation p⁻¹ ∘ a) fun s l => p⁻¹ • z s (k s l)
    refine ⟨(t, d), i, k, hk, ⟨fun _ => point (p * x'), (key _).2 ⟨x', ?_, hx'⟩⟩, fun a ha s => ?_⟩
    · rw [translation_point, inv_mul_cancel_left]
    · obtain ⟨x, hx, hxc⟩ := (key a).1 ha
      have h₁ := (inLarge_smul (x := p * x) (y := z s i) p⁻¹).1 (by
        rw [inv_mul_cancel_left]
        exact h x hxc s)
      refine realize_largeFormula_param.2 ⟨p * x, (translation p⁻¹).injective ?_, h₁⟩
      rw [hx, translation_point, inv_mul_cancel_left]

/-- **The formula `x ∈ D_y (outer r v)` does not have ULCFS** for `k = 2`, if for every `n` there is
a finite set `W` of vertices in which any `n` vertices are dominated by a vertex in `W`. -/
theorem not_hasULCFSFor_largeFormula (hr : ∀ v, ¬ r v v)
    (hdom : ∀ n : ℕ, ∃ W : Finset V, ∀ C ⊆ W, C.card ≤ n → ∃ w ∈ W, ∀ v ∈ C, r w v) :
    ¬ (lang.completeTheory (Carrier r)).HasULCFSFor largeFormula 2 := by
  classical
  rintro ⟨Δ, n, hn, H⟩
  obtain ⟨W, hW⟩ := hdom n
  obtain ⟨R, hR⟩ := exists_forall_exists_isIndiscernibleFor.{0, 0, 0} Δ n n
  -- the parameters `(v, v ^ j (core r v))`
  let b (v : V) (j : ℤ) : Fin 1 → Carrier r := fun _ => param (stdPar r v j)
  let B : Finset (Fin 1 → Carrier r) := (W ×ˢ Finset.range R).image fun p => b p.1 p.2
  have hB {v : V} (hv : v ∈ W) {j : ℕ} (hj : j < R) : b v j ∈ B :=
    Finset.mem_image_of_mem (fun p : V × ℕ => b p.1 p.2)
      (Finset.mk_mem_product hv (Finset.mem_range.2 hj))
  obtain ⟨C, hCB, hC, hdiv⟩ := H (Carrier r) B fun _ => point 1
  -- a vertex that dominates all vertices that occur in `C`
  have hC' (c : C) : ∃ p ∈ W ×ˢ Finset.range R, b p.1 p.2 = c.1 := Finset.mem_image.1 (hCB c.2)
  choose p hpW hp using hC'
  obtain ⟨w, hwW, hw⟩ := hW (Finset.univ.image fun c => (p c).1) (fun v hv => by
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hv
    exact (Finset.mem_product.1 (hpW c)).1)
    (Finset.card_image_le.trans (by simpa using hC))
  have hfix (i : ℤ) : (translation (r := r) (of w ^ i)).Fixes
      (tupleEntries (C : Set (Fin 1 → Carrier r))) := by
    rintro _ ⟨c, hc, l, rfl⟩
    have h : c = b (p ⟨c, hc⟩).1 (p ⟨c, hc⟩).2 := (hp ⟨c, hc⟩).symm
    rw [h]
    exact congrArg param (zpow_smul_stdPar_of_arrow
      (hw _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))) (hr _) i _)
  -- a sequence that is indiscernible for `Δ` over the entries of `C`
  obtain ⟨z, hz⟩ := exists_subset_range (C.image fun c => c 0) (Finset.card_image_le.trans hC)
  obtain ⟨e, he⟩ := hR (Carrier r) z fun j => b w (j : ℕ)
  have hz' : tupleEntries (C : Set (Fin 1 → Carrier r)) ⊆ range z := by
    rintro _ ⟨c, hc, l, rfl⟩
    rw [Subsingleton.elim l 0]
    exact hz (Finset.mem_coe.2 (Finset.mem_image_of_mem (fun c : Fin 1 → Carrier r => c 0) hc))
  -- after a translation it begins with `(w, core r w)`
  let e₀ : Fin R := e ⟨0, hn⟩
  have he₀ (i : Fin n) : (e₀ : ℕ) ≤ e i := e.monotone (Fin.mk_le_of_le_val (Nat.zero_le _))
  have hR₀ : 0 < R := e₀.pos
  refine hdiv (b w 0) (by exact_mod_cast hB hwW hR₀)
    (realize_largeFormula_param.2 ⟨1, rfl, (inCoset_stdPar w 0).inLarge⟩)
    ⟨fun i => translation (of w ^ (-(e₀ : ℕ) : ℤ)) ∘ b w (e i : ℕ), ?_, fun i => ?_, fun _ => ?_,
      fun s hs => ?_⟩
  · have := (he.mono Finset.Subset.rfl hz').image (translation (of w ^ (-(e₀ : ℕ) : ℤ)))
    rwa [(hfix _).image_eq] at this
  · have h : translation (of w ^ (-(e₀ : ℕ) : ℤ)) ∘ b w (e i : ℕ) =
        b w (((e i : ℕ) - (e₀ : ℕ) : ℕ) : ℤ) := by
      refine funext fun _ => (congrArg param (zpow_smul_stdPar w _ _)).trans ?_
      rw [Nat.cast_sub (he₀ i), neg_add_eq_sub]
    have h' := hB hwW ((Nat.sub_le (e i : ℕ) e₀).trans_lt (e i).2)
    rw [← h] at h'
    exact h'
  · refine funext fun _ => (congrArg param (zpow_smul_stdPar w _ _)).trans ?_
    rw [neg_add_cancel]
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hs
    rintro ⟨a, ha⟩
    have key (i : Fin n) (h : largeFormula.Realize
        (Sum.elim a (translation (of w ^ (-(e₀ : ℕ) : ℤ)) ∘ b w (e i : ℕ)))) :
        ∃ x, a 0 = point x ∧ InLarge x (stdPar r w (-(e₀ : ℕ) + (e i : ℕ))) := by
      rw [← zpow_smul_stdPar]
      exact realize_largeFormula_param.1 h
    obtain ⟨x, hx, h⟩ := key i (ha i (by simp))
    obtain ⟨x', hx', h'⟩ := key j (ha j (by simp))
    have := eq_of_inLarge_stdPar h (Sum.inl_injective (hx.symm.trans hx') ▸ h')
    exact hij (e.injective (Fin.ext (by omega)))

end P0103
