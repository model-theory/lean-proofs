module

public import Formalized.P0032.Uniform

/-!
# P0032: automorphisms that fix a good cut

This file contains Lemma 7.4 of the paper: two tuples are conjugate under the
pointwise stabilizer `stab I` of a good cut `I` if and only if they satisfy the same formulas with
parameters from `I`. We prove the interesting direction (`P0032.IsGoodCut.exists_stab`). The proof
is a back-and-forth argument, and each step uses uniform saturation.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0032

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {I : Set M} {e : M} {c : M → M → M}

/-- The tuples `u` and `u'` satisfy the same formulas with parameters from `I`. In the paper this is
`u ≡_I u'`. One parameter `i` is enough, because a good cut is closed under pairs. -/
def SameTypeOver (I : Set M) {n : ℕ} (u u' : Fin n → M) : Prop :=
  ∀ (φ : ArithmeticSemisentence (n + 1)), ∀ i ∈ I, M ⊧/(Fin.snoc u i) φ ↔ M ⊧/(Fin.snoc u' i) φ

theorem aut_tup {g : Equiv.Perm M} (hg : g ∈ aut M) {k : ℕ} (x : M) (y : Fin k → M) :
    g (tup x y) = tup (g x) (g ∘ y) :=
  DefFun.aut (f := fun v : Fin (k + 1) → M ↦ tup (v 0) fun j ↦ v j.succ) (by show_definable) hg
    (x :> y)

namespace IsGoodCut

/-- One step of the back-and-forth argument. -/
theorem exists_sameOver_pair (hM : RecursivelySaturated ℒₒᵣ M) (h : IsGoodCut I e c) {u u' : M}
    (hu : SameOver I u u') (x : M) : ∃ x', SameOver I ⟪u, x⟫ ⟪u', x'⟫ := by
  have he : IsNonstandardElement e := h.isNonstandardElement h.notMem
  -- these relations say that `x'` looks right for the first formulas and the parameters below `s`
  let P (m : ℕ) (v : Fin 4 → M) : Prop := ∀ m' ≤ m, ∀ i < v 1,
    (M ⊧/![⟪v 2, v 0⟫, i] (nthFormula 2 m') ↔ ⟪(m' : M), i⟫ ∈ v 3)
  have hP : RecPred P := RecPred.ball (P := fun m' (v : Fin 4 → M) ↦ ∀ i < v 1,
    (M ⊧/![⟪v 2, v 0⟫, i] (nthFormula 2 m') ↔ ⟪(m' : M), i⟫ ∈ v 3))
      (by show_definable)
  -- the truth table of `⟪u, x⟫`
  obtain ⟨T, hT⟩ := exists_table_of_recPred hM
    (P := fun m (v : Fin 2 → M) ↦ M ⊧/![v 1, v 0] (nthFormula 2 m))
      (by show_definable) ![⟪u, x⟫] e
  obtain ⟨s, hs, x', hx'⟩ := h.exists_uniform hM ![u', T] hP
    (fun m m' s s' x hm hs h₁ m'' hm'' i hi ↦ h₁ m'' (hm''.trans hm) i (hi.trans_le hs))
      fun m s hs ↦ by
    -- the part of the table that matters is an element of the cut
    obtain ⟨t, ht⟩ := DefPred.exists_code (P := fun v : Fin 2 → M ↦ v 0 ∈ v 1)
      (by show_definable) ![T] ⟪((m + 1 : ℕ) : M), s⟫
    have htI : t ∈ I := h.lt_mem (h.exp_mem (h.pair_mem (h.natCast_mem (m + 1)) hs))
      (lt_exp_iff.mpr fun z hz ↦ ((ht z).mp hz).1)
    have ht' (m' : ℕ) (hm' : m' ≤ m) (i : M) (hi : i < s) :
        ⟪(m' : M), i⟫ ∈ t ↔ ⟪(m' : M), i⟫ ∈ T :=
      (ht _).trans (and_iff_right (pair_lt_pair (by exact_mod_cast Nat.lt_succ_of_le hm') hi))
    have key := hu.pred (P := fun v ↦ ∃ x', P m ![x', π₂ (v 1), v 0, π₁ (v 1)])
      (by show_definable [(hP.defPred m).comp]) (h.pair_mem htI hs)
    obtain ⟨x', hx'⟩ := key.mp ⟨x, fun m' hm' i hi ↦ by
      have hi' : i < s := by simpa using hi
      simpa [ht' m' hm' i hi'] using
        (hT m' i (hi'.trans (h.lt_of_mem_of_notMem hs h.notMem))).symm⟩
    refine ⟨x', fun m' hm' i hi ↦ ?_⟩
    simpa [ht' m' hm' i hi] using hx' m' hm' i (by simpa using hi)
  refine ⟨x', fun φ i hi ↦ ?_⟩
  have h₁ := hx' (Encodable.encode φ) _ le_rfl i (h.lt_of_mem_of_notMem hi hs)
  have h₂ := hT (Encodable.encode φ) i (h.lt_of_mem_of_notMem hi h.notMem)
  rw [nthFormula_encode] at h₁ h₂
  exact h₂.symm.trans h₁.symm

/-- **Homogeneity over a good cut**, for single elements. -/
theorem exists_stab_of_sameOver [Countable M] (hM : RecursivelySaturated ℒₒᵣ M)
    (h : IsGoodCut I e c) {u u' : M} (hu : SameOver I u u') : ∃ g ∈ stab I, g u = u' :=
  Arithmetic.exists_stab_of_sameOver h.zero_mem (fun hu ↦ h.exists_sameOver_pair hM hu) hu

/-- **Homogeneity over a good cut** (Lemma 7.4 of the paper). -/
theorem exists_stab [Countable M] (hM : RecursivelySaturated ℒₒᵣ M) (h : IsGoodCut I e c) {n : ℕ}
    {u u' : Fin n → M} (hu : SameTypeOver I u u') : ∃ g ∈ stab I, ∀ i, g (u i) = u' i := by
  obtain ⟨g, hg, hgu⟩ := h.exists_stab_of_sameOver hM (u := tup 0 u) (u' := tup 0 u')
    fun φ i hi ↦ by
      obtain ⟨φ', hφ'⟩ : DefPred fun v : Fin (n + 1) → M ↦
          M ⊧/![tup 0 fun k : Fin n ↦ v k.castSucc, v (Fin.last n)] φ := by show_definable
      have := hu φ' i hi
      simpa [hφ'] using this
  refine ⟨g, hg, fun i ↦ ?_⟩
  rw [aut_tup hg.1] at hgu
  exact congrFun (tup_injective hgu).2 i

end IsGoodCut

end P0032
