module

public import Formalized.Common.PeanoAut
public import Formalized.Common.RecursiveFormulas

/-!
# Automorphisms that fix an initial segment

Let `M` be a countable recursively saturated model of Peano arithmetic, and let `J` be an initial
segment of `M` that is closed under exponentiation (`IsExpCut`).

* `IsExpCut.exists_stab`: if `u` and `u'` satisfy the same formulas with parameters up to some
  element `e ∉ J`, then an automorphism that fixes every element of `J` maps `u` to `u'`.
* `expSegment d`: the smallest such segment that contains `d`. It is the set of all `x` with
  `x ≤ expₙ(d)` for some `n`.
* `stab_expSegment`: an automorphism that fixes all elements up to `d` fixes all elements of
  `expSegment d`.
* `exists_stab_of_sameOver_expSegment`: if `u` and `u'` satisfy the same formulas with parameters
  from `expSegment d`, then an automorphism that fixes all elements of `expSegment d` maps `u` to
  `u'`.

The role of exponentiation was found by Smoryński, and the last statement is essentially a lemma of
Kotlarski, Smoryński and Vencovská. The proof is a back-and-forth argument. In each step the truth
table of finitely many formulas for all parameters up to a small element is one parameter.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- An initial segment that contains `0` and is closed under exponentiation. It can be all of
`M`. -/
structure IsExpCut (J : Set M) : Prop where
  zero_mem : 0 ∈ J
  le_mem {x y : M} : y ∈ J → x ≤ y → x ∈ J
  exp_mem {x : M} : x ∈ J → Exp.exp x ∈ J

namespace IsExpCut

variable {J : Set M}

theorem lt_of_notMem (hJ : IsExpCut J) {x e : M} (hx : x ∈ J) (he : e ∉ J) : x < e :=
  lt_of_not_ge fun h ↦ he (hJ.le_mem hx h)

theorem succ_mem (hJ : IsExpCut J) {x : M} (hx : x ∈ J) : x + 1 ∈ J :=
  hJ.le_mem (hJ.exp_mem hx) (succ_le_iff_lt.mpr (lt_exp x))

theorem natCast_mem (hJ : IsExpCut J) (n : ℕ) : (n : M) ∈ J := by
  induction n with
  | zero => simpa using hJ.zero_mem
  | succ n ih => simpa using hJ.succ_mem ih

theorem isNonstandardElement (hJ : IsExpCut J) {e : M} (he : e ∉ J) : IsNonstandardElement e :=
  fun n ↦ hJ.lt_of_notMem (hJ.natCast_mem n) he

theorem add_self_mem (hJ : IsExpCut J) {x : M} (hx : x ∈ J) : x + x ∈ J := by
  refine hJ.le_mem (hJ.exp_mem (hJ.succ_mem hx)) ?_
  rw [exp_succ, two_mul]
  exact add_le_add (lt_exp x).le (lt_exp x).le

theorem pair_mem (hJ : IsExpCut J) {x y : M} (hx : x ∈ J) (hy : y ∈ J) : ⟪x, y⟫ ∈ J := by
  have key {z : M} (hz : z ∈ J) : ⟪z, z⟫ ∈ J := by
    have h₁ : z + z + 1 ≤ Exp.exp (z + z) := succ_le_iff_lt.mpr (lt_exp _)
    refine hJ.le_mem (hJ.exp_mem (hJ.add_self_mem (hJ.add_self_mem hz)))
      ((pair_polybound z z).trans ?_)
    rw [exp_add, sq]
    exact mul_le_mul' h₁ h₁
  rcases le_total x y with h | h
  exacts [hJ.le_mem (key hy) (pair_le_pair h le_rfl), hJ.le_mem (key hx) (pair_le_pair le_rfl h)]

/-- Above the segment `J` there is still room for the truth tables that we need. -/
theorem exists_notMem_le (hJ : IsExpCut J) {e : M} (he : e ∉ J) :
    ∃ e' ∉ J, ⟪Exp.exp ⟪e' + 1, e' + 1⟫, e' + 1⟫ ≤ e := by
  let f (y : M) : M := ⟪Exp.exp ⟪y, y⟫, y⟫
  have hf {y : M} (hy : y ∈ J) : f y ∈ J := hJ.pair_mem (hJ.exp_mem (hJ.pair_mem hy hy)) hy
  have hle (y : M) : y ≤ f y := le_pair_right _ _
  -- the least `y` such that `f (y + 1)` is too large
  obtain ⟨y, hy, hmin⟩ := DefPred.exists_min (P := fun v : Fin 2 → M ↦ v 1 < f (v 0 + 1))
    (by show_definable) ![e] ⟨e, (lt_succ_iff_le.mpr le_rfl).trans_le (hle (e + 1))⟩
  replace hy : e < f (y + 1) := hy
  have hyJ : y ∉ J := fun h ↦ (hJ.lt_of_notMem (hf (hJ.succ_mem h)) he).not_gt hy
  obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := by
    refine ⟨y - 1, (sub_add_self_of_le (one_le_of_zero_lt _ (pos_iff_ne_zero.mpr ?_))).symm⟩
    rintro rfl
    exact hyJ hJ.zero_mem
  exact ⟨y', fun h ↦ hyJ (hJ.succ_mem h), not_lt.mp (hmin y' (by simp))⟩

/-- One step of the back-and-forth argument. -/
theorem exists_sameOver_pair (hM : RecursivelySaturated ℒₒᵣ M) {e e' : M}
    (he' : IsNonstandardElement e') (he : ⟪Exp.exp ⟪e' + 1, e' + 1⟫, e' + 1⟫ ≤ e) {u u' : M}
    (hu : SameOver (Set.Iic e) u u') (x : M) : ∃ x', SameOver (Set.Iic e') ⟪u, x⟫ ⟪u', x'⟫ := by
  -- the relations that say that `x'` looks right for the first formulas
  let P (m : ℕ) (v : Fin 4 → M) : Prop := ∀ m' ≤ m, ∀ i < v 1,
    (M ⊧/![⟪v 2, v 0⟫, i] (nthFormula 2 m') ↔ ⟪(m' : M), i⟫ ∈ v 3)
  have hP : RecPred P := RecPred.ball (P := fun m' (v : Fin 4 → M) ↦ ∀ i < v 1,
    (M ⊧/![⟪v 2, v 0⟫, i] (nthFormula 2 m') ↔ ⟪(m' : M), i⟫ ∈ v 3)) (by show_definable)
  -- the truth table of `⟪u, x⟫`
  obtain ⟨T, hT⟩ := exists_table_of_recPred hM
    (P := fun m (v : Fin 2 → M) ↦ M ⊧/![v 1, v 0] (nthFormula 2 m)) (by show_definable)
      ![⟪u, x⟫] (e' + 1)
  obtain ⟨x', hx'⟩ := exists_forall_of_recPred hM hP ![e' + 1, u', T] fun m ↦ by
    -- the part of the table that matters is small
    obtain ⟨t, ht⟩ := DefPred.exists_code (P := fun v : Fin 2 → M ↦ v 0 ∈ v 1)
      (by show_definable) ![T] ⟪((m + 1 : ℕ) : M), e' + 1⟫
    have hte : ⟪t, e' + 1⟫ ≤ e := by
      refine (pair_le_pair ?_ le_rfl).trans he
      refine (lt_exp_iff.mpr fun z hz ↦ ((ht z).mp hz).1).le.trans (exp_monotone_le.mpr ?_)
      exact pair_le_pair ((he' (m + 1)).le.trans (by simp)) le_rfl
    have ht' (m' : ℕ) (hm' : m' ≤ m) (i : M) (hi : i < e' + 1) :
        ⟪(m' : M), i⟫ ∈ t ↔ ⟪(m' : M), i⟫ ∈ T :=
      (ht _).trans (and_iff_right (pair_lt_pair (by exact_mod_cast Nat.lt_succ_of_le hm') hi))
    have key := hu.pred (P := fun v ↦ ∃ x', P m ![x', π₂ (v 1), v 0, π₁ (v 1)])
      (by show_definable [(hP.defPred m).comp]) hte
    obtain ⟨x', hx'⟩ := key.mp ⟨x, fun m' hm' i hi ↦ by
      have hi' : i < e' + 1 := by simpa using hi
      simpa [ht' m' hm' i hi'] using (hT m' i hi').symm⟩
    refine ⟨x', fun k hk m' hm' i hi ↦ ?_⟩
    simpa [ht' m' (hm'.trans hk) i hi] using hx' m' (hm'.trans hk) i (by simpa using hi)
  refine ⟨x', fun φ i hi ↦ ?_⟩
  have hi' : i < e' + 1 := lt_succ_iff_le.mpr hi
  have h₁ := hx' (Encodable.encode φ) _ le_rfl i hi'
  have h₂ := hT (Encodable.encode φ) i hi'
  rw [nthFormula_encode] at h₁ h₂
  exact h₂.symm.trans h₁.symm

/-- **Homogeneity over an initial segment.** If two elements satisfy the same formulas with
parameters up to some element that does not belong to the segment `J`, then they are conjugate under
an automorphism that fixes all elements of `J`. -/
theorem exists_stab [Countable M] (hM : RecursivelySaturated ℒₒᵣ M) (hJ : IsExpCut J) {e : M}
    (he : e ∉ J) {u u' : M} (hu : SameOver (Set.Iic e) u u') : ∃ g ∈ stab J, g u = u' := by
  have step {u u' : M} (hu : ∃ e ∉ J, SameOver (Set.Iic e) u u') (x : M) :
      ∃ x', ∃ e ∉ J, SameOver (Set.Iic e) ⟪u, x⟫ ⟪u', x'⟫ := by
    obtain ⟨e, he, hu⟩ := hu
    obtain ⟨e', he', hee'⟩ := hJ.exists_notMem_le he
    obtain ⟨x', hx'⟩ := exists_sameOver_pair hM (hJ.isNonstandardElement he') hee' hu x
    exact ⟨x', e', he', hx'⟩
  obtain ⟨g, hg, hgu, hgE⟩ := exists_aut_of_backAndForth
    (E := fun u u' ↦ ∃ e ∉ J, SameOver (Set.Iic e) u u')
    (fun ⟨e, _, h⟩ P hP ↦ h.pred (P := fun v ↦ P ![v 0]) (by show_definable [hP.comp])
      (i := 0) (by simp))
    (fun ⟨e, he, h⟩ f hf ↦ ⟨e, he, h.map hf⟩) step (fun ⟨e, he, h⟩ x' ↦ by
      obtain ⟨x, e', he', hx⟩ := step ⟨e, he, h.symm⟩ x'
      exact ⟨x, e', he', hx.symm⟩) ⟨e, he, hu⟩
  refine ⟨g, mem_stab_iff.mpr ⟨hg, fun i hi ↦ ?_⟩, hgu⟩
  obtain ⟨e, he, h⟩ := hgE i
  exact (h.pred (P := fun v ↦ v 0 = v 1) (by show_definable) (i := i)
    (hJ.lt_of_notMem hi he).le).mp rfl

end IsExpCut

/-! ### The segment of an element -/

/-- The set of all `x` with `x ≤ expₙ(d)` for some natural number `n`. -/
def expSegment (d : M) : Set M := {x | ∃ n : ℕ, x ≤ Exp.exp^[n] d}

variable {d : M}

theorem le_mem_expSegment {x : M} (hx : x ≤ d) : x ∈ expSegment d := ⟨0, hx⟩

theorem isExpCut_expSegment (d : M) : IsExpCut (expSegment d) where
  zero_mem := ⟨0, by simp⟩
  le_mem := fun ⟨n, hn⟩ hx ↦ ⟨n, hx.trans hn⟩
  exp_mem := fun ⟨n, hn⟩ ↦ ⟨n + 1, by
    rw [Function.iterate_succ_apply']
    exact exp_monotone_le.mpr hn⟩

/-- An automorphism that fixes all elements up to `d` fixes all elements of `expSegment d`. -/
theorem stab_expSegment (d : M) : stab (Set.Iic d) = stab (expSegment d) := by
  refine le_antisymm (fun g hg ↦ mem_stab_iff.mpr ⟨hg.1, ?_⟩)
    (stab_anti fun x hx ↦ le_mem_expSegment hx)
  rintro x ⟨n, hn⟩
  suffices h : ∀ n : ℕ, ∀ x ≤ Exp.exp^[n] d, g x = x from h n x hn
  intro n
  induction n with
  | zero => exact fun x hx ↦ apply_of_mem_stab hg hx
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply'] at hx
    refine aut_apply_of_lt_exp hg.1 (e := Exp.exp^[n] d + 1) (fun x hx ↦ ih x ?_) ?_
    · exact lt_succ_iff_le.mp hx
    · exact hx.trans_lt (exp_monotone.mpr (by simp))

/-- The iterated exponential function, also for nonstandard numbers. -/
theorem exists_iterate_exp : ∃ E : M → M → M, (DefFun fun v : Fin 2 → M ↦ E (v 0) (v 1)) ∧
    ∀ (n : ℕ) (d : M), E n d = Exp.exp^[n] d := by
  obtain ⟨G, hG, hG0, hGs⟩ := exists_rec (F := fun v : Fin 3 → M ↦ Exp.exp (v 0))
    (by show_definable) (z := fun v : Fin 1 → M ↦ v 0) (.proj 0)
  refine ⟨fun x d ↦ G ![x, d], by show_definable [hG.comp], fun n d ↦ ?_⟩
  induction n with
  | zero => simpa using hG0 ![d]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    simpa using hGs n ![d]

/-- If two elements satisfy the same formulas with parameters from `expSegment d`, then this is true
for all parameters up to some element that does not belong to `expSegment d`. -/
theorem exists_notMem_expSegment (hM : RecursivelySaturated ℒₒᵣ M) {u u' : M}
    (hu : SameOver (expSegment d) u u') : ∃ e ∉ expSegment d, SameOver (Set.Iic e) u u' := by
  obtain ⟨E, hE, hE'⟩ := exists_iterate_exp (M := M)
  obtain ⟨e, he⟩ := exists_forall_of_recPred hM (P := fun m (v : Fin 4 → M) ↦ E m (v 1) < v 0 ∧
      ∀ i ≤ v 0, (M ⊧/![v 2, i] (nthFormula 2 m) ↔ M ⊧/![v 3, i] (nthFormula 2 m)))
    (by show_definable [RecFun.app₂ (h := hE)]) ![d, u, u'] fun m ↦ by
      refine ⟨Exp.exp^[m + 1] d, fun m' hm' ↦ ⟨?_, fun i hi ↦ hu _ i ⟨m + 1, hi⟩⟩⟩
      change E m' d < Exp.exp^[m + 1] d
      rw [hE']
      have h₁ : StrictMono fun k ↦ Exp.exp^[k] d := strictMono_nat_of_lt_succ fun k ↦ by
        rw [Function.iterate_succ_apply']
        exact lt_exp _
      exact h₁ (Nat.lt_succ_of_le hm')
  refine ⟨e, ?_, fun φ i hi ↦ ?_⟩
  · rintro ⟨n, hn⟩
    have h₁ : E n d < e := (he n).1
    rw [hE'] at h₁
    exact hn.not_gt h₁
  · have h₁ := (he (Encodable.encode φ)).2 i hi
    rwa [nthFormula_encode] at h₁

/-- **Homogeneity over the segment of `d`.** -/
theorem exists_stab_of_sameOver_expSegment [Countable M] (hM : RecursivelySaturated ℒₒᵣ M)
    {u u' : M} (hu : SameOver (expSegment d) u u') : ∃ g ∈ stab (expSegment d), g u = u' := by
  obtain ⟨e, he, hu⟩ := exists_notMem_expSegment hM hu
  exact (isExpCut_expSegment d).exists_stab hM he hu

end FFL.FirstOrder.Arithmetic
