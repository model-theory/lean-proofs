module

public import Formalized.P0032.ClosedPairs
public import Formalized.P0032.ExistsGoodCut
public import Formalized.Common.WeakAmalgamation

/-!
# P0032: the small index property over a cut

Let `M` be a countable recursively saturated model of Peano arithmetic. We show that below every
nonstandard element there is a cut `I` whose pointwise stabilizer `stab I` has the small index
property (`P0032.exists_isCut_smallIndex`). This is Theorem 3.4 of the paper, and Section 7 there
contains the proof.

For a good cut the group `stab I` has weak amalgamation (`P0032.IsGoodCut.weakAmalgamation`). This
is Proposition 7.6 of the paper, and the theorem follows from it by
`Formalized.Common.WeakAmalgamation`. For weak amalgamation we start with an open set of tuples of
automorphisms. We take closed sequences `a'` and `b'₁, …, b'ₙ` as in `Formalized.P0032.ClosedPairs`,
and we consider all tuples `g` with `gₖ a' = b'ₖ`. Any two basic open sets of such tuples can be
moved into each other (`P0032.IsGoodCut.exists_conj`). This is Step 3 of the proof in the paper.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping Topology
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinal

namespace P0032

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {I : Set M} {e : M} {c : M → M → M}
  {n : ℕ}

theorem aut_nth {g : Equiv.Perm M} (hg : g ∈ aut M) (x : M) (k : ℕ) :
    g (nth x k) = nth (g x) k :=
  DefFun.aut₁ (f := fun x ↦ nth x (k : M)) (by show_definable) hg x

/-- Let `a'` and `b'` be closed sequences for `a` and `b`, as in `IsGoodCut.exists_entry`, and let
`u` and `w` be tuples of automorphisms over the cut that map `a'` to `b'`. Then there is a tuple `x`
that agrees with `u` at `a₁` such that a conjugate of `x`, by an automorphism that fixes `a`, agrees
with `w` at `a₂`. -/
theorem IsGoodCut.exists_conj [Countable M] (hM : RecursivelySaturated ℒₒᵣ M)
    (h : IsGoodCut I e c) {a a' : M} {b b' : Fin n → M}
    (hcl : ∀ g : Fin n → Equiv.Perm M, (∀ k, g k ∈ stab I) → (∀ k, g k a' = b' k) →
      ∀ {P : (Fin 3 → M) → Prop}, DefPred P → ∀ (x : M), ∀ i ∈ I,
        P ![tup x fun k ↦ g k x, tup a b, i] →
          ∃ j ∈ I, P ![tup (entry a' j) fun k ↦ entry (b' k) j, tup a b, i])
    (a₁ a₂ : M) (u w : Fin n → Equiv.Perm M) (hu : ∀ k, u k ∈ stab I) (hw : ∀ k, w k ∈ stab I)
    (hu' : ∀ k, u k a' = b' k) (hw' : ∀ k, w k a' = b' k) :
    ∃ g ∈ stab I, g a = a ∧ ∃ x : Fin n → Equiv.Perm M, (∀ k, x k ∈ stab I) ∧
      (∀ k, x k a₁ = u k a₁) ∧ ∀ k, g (x k (g⁻¹ a₂)) = w k a₂ := by
  -- we look for a tuple `z` such that `⟪z, a⟫` has the same type over the cut as the pair for `w`
  -- and `a₂`, and such that `u` can be extended to a map with `z₀ ↦ zₖ`
  let P (m : ℕ) (v : Fin (n + 5) → M) : Prop := ∀ m' ≤ m, ∀ i < v 1,
    (M ⊧/![⟪v 0, v 2⟫, i] (nthFormula 2 m') ↔ M ⊧/![⟪v 4, v 2⟫, i] (nthFormula 2 m')) ∧
      ∀ k : Fin n, (M ⊧/![⟪v 3, nth (v 0) 0⟫, i] (nthFormula 2 m') ↔
        M ⊧/![⟪v k.succ.succ.succ.succ.succ, nth (v 0) ((k : ℕ) + 1)⟫, i] (nthFormula 2 m'))
  have hP : RecPred P := RecPred.ball (by show_definable)
  let W : M := tup a₂ fun k ↦ w k a₂
  obtain ⟨s, hs, z, hz⟩ := h.exists_uniform hM (a :> a₁ :> W :> fun k ↦ u k a₁) hP
    (fun m m' s s' x hm hs h₁ m'' hm'' i hi ↦ h₁ m'' (hm''.trans hm) i (hi.trans_le hs))
      fun m s hs ↦ by
    -- the truth table for the first pair is an element of the cut
    obtain ⟨t, ht⟩ := DefPred.exists_code (P := fun v : Fin 2 → M ↦ ∃ m' : Fin (m + 1),
      π₁ (v 0) = ((m' : ℕ) : M) ∧ M ⊧/![v 1, π₂ (v 0)] (nthFormula 2 m')) (by show_definable)
        ![⟪W, a⟫] ⟪((m + 1 : ℕ) : M), s⟫
    have htI : t ∈ I := h.lt_mem (h.exp_mem (h.pair_mem (h.natCast_mem (m + 1)) hs))
      (lt_exp_iff.mpr fun z hz ↦ ((ht z).mp hz).1)
    have ht' (m' : ℕ) (hm' : m' ≤ m) (i : M) (hi : i < s) :
        ⟪(m' : M), i⟫ ∈ t ↔ M ⊧/![⟪W, a⟫, i] (nthFormula 2 m') := by
      rw [ht]
      constructor
      · rintro ⟨-, m'', h₁, h₂⟩
        have h₃ : m' = m'' := by simpa using h₁
        subst h₃
        simpa using h₂
      · exact fun h₁ ↦ ⟨pair_lt_pair (by exact_mod_cast Nat.lt_succ_of_le hm') hi,
          ⟨m', Nat.lt_succ_of_le hm'⟩, by simp, by simpa using h₁⟩
    -- some entries of the closed sequences look right
    obtain ⟨j, hj, hφ⟩ := hcl w hw hw' (P := fun v ↦ ∀ m' : Fin (m + 1), ∀ i < π₂ (v 2),
      (M ⊧/![⟪v 0, nth (v 1) 0⟫, i] (nthFormula 2 m') ↔ ⟪((m' : ℕ) : M), i⟫ ∈ π₁ (v 2)))
        (by show_definable) a₂ ⟪t, s⟫ (h.pair_mem htI hs) fun m' i hi ↦ by
      have hi' : i < s := by simpa using hi
      simpa [nth_tup_zero, W] using (ht' m' (Nat.le_of_lt_succ m'.2) i hi').symm
    refine ⟨tup (entry a' j) fun k ↦ entry (b' k) j, fun m' hm' i hi ↦ ⟨?_, fun k ↦ ?_⟩⟩
    · have h₁ := hφ ⟨m', Nat.lt_succ_of_le hm'⟩ i (by simpa using hi)
      have h₂ := ht' m' hm' i hi
      simpa [nth_tup_zero, h₂] using h₁
    · -- here `u k` is an automorphism that maps the one element to the other
      have hiI : i ∈ I := h.lt_mem hs hi
      have h₁ := eval_aut₂ (hu k).1 (nthFormula 2 m') ⟪a₁, entry a' j⟫ i
      rw [apply_of_mem_stab (hu k) hiI, aut_pair (hu k).1, entry, aut_znth (hu k).1, hu',
        apply_of_mem_stab (hu k) hj] at h₁
      simpa [nth_tup_zero, nth_tup_succ] using h₁.symm
  -- all formulas with parameters from the cut
  have hall (φ : ArithmeticSemisentence 2) (i : M) (hi : i ∈ I) :=
    hz (Encodable.encode φ) _ le_rfl i (h.lt_of_mem_of_notMem hi hs)
  simp only [nthFormula_encode] at hall
  -- the conjugating automorphism
  obtain ⟨g, hg, hgz⟩ := h.exists_stab_of_sameOver hM (u := ⟪z, a⟫) (u' := ⟪W, a⟫)
    fun φ i hi ↦ (hall φ i hi).1
  rw [aut_pair hg.1] at hgz
  obtain ⟨hgW, hga⟩ := pair_ext_iff.mp hgz
  have hgz₀ : g (nth z 0) = a₂ := by
    have := aut_nth hg.1 z 0
    rwa [Nat.cast_zero, hgW, nth_tup_zero] at this
  have hgzk (k : Fin n) : g (nth z ((k : ℕ) + 1)) = w k a₂ := by
    have := aut_nth hg.1 z ((k : ℕ) + 1)
    rwa [Nat.cast_succ, hgW, nth_tup_succ] at this
  -- the tuple `x`
  have hx (k : Fin n) : ∃ x ∈ stab I, x a₁ = u k a₁ ∧ x (nth z 0) = nth z ((k : ℕ) + 1) := by
    obtain ⟨x, hx, hxz⟩ := h.exists_stab_of_sameOver hM (u := ⟪a₁, nth z 0⟫)
      (u' := ⟪u k a₁, nth z ((k : ℕ) + 1)⟫) fun φ i hi ↦ (hall φ i hi).2 k
    rw [aut_pair hx.1] at hxz
    exact ⟨x, hx, pair_ext_iff.mp hxz⟩
  choose x hx hx₁ hx₂ using hx
  refine ⟨g, hg, hga, x, hx, hx₁, fun k ↦ ?_⟩
  rw [show g⁻¹ a₂ = nth z 0 by rw [← hgz₀]; simp, hx₂, hgzk]

/-! ### Weak amalgamation -/

section Topology

variable [TopologicalSpace M] [DiscreteTopology M]

/-- A nonempty open set of tuples of automorphisms contains all tuples that agree at a suitable
element with a given tuple of the set. -/
theorem exists_forall_apply_eq_imp {Γ : Subgroup (Equiv.Perm M)} (hΓ : Γ ≤ aut M)
    {O : Set (Fin n → Γ)} (hO : IsOpen O) {g₀ : Fin n → Γ} (hg₀ : g₀ ∈ O) :
    ∃ a : M, ∀ g : Fin n → Γ,
      (∀ k, (g k : Equiv.Perm M) a = (g₀ k : Equiv.Perm M) a) → g ∈ O := by
  have h₁ := hO.mem_nhds hg₀
  rw [nhds_pi, Filter.mem_pi'] at h₁
  obtain ⟨J, U, hU, hsub⟩ := h₁
  have h₂ (k : Fin n) : ∃ a : M, ∀ h : Γ,
      (h : Equiv.Perm M) a = (g₀ k : Equiv.Perm M) a → h ∈ U k := by
    have h₃ : (fun h ↦ g₀ k * h) ⁻¹' U k ∈ 𝓝 (1 : Γ) :=
      (continuous_const_mul (g₀ k)).continuousAt.preimage_mem_nhds (by simpa using hU k)
    obtain ⟨a, ha⟩ := exists_stabilizer_subset hΓ h₃
    refine ⟨a, fun h hh ↦ ?_⟩
    have h₄ := ha ((g₀ k)⁻¹ * h) (by
      change ((g₀ k : Equiv.Perm M)⁻¹ * (h : Equiv.Perm M)) a = a
      rw [Equiv.Perm.mul_apply, hh]
      simp)
    simpa using h₄
  choose a ha using h₂
  obtain ⟨a', ha'⟩ := exists_code_tuple a
  exact ⟨a', fun g hg ↦ hsub fun k _ ↦
    ha k _ (ha' _ (hΓ (g k).2) _ (hΓ (g₀ k).2) (hg k) k)⟩

/-- **Weak amalgamation** for the pointwise stabilizer of a good cut (Proposition 7.6 of the
paper). -/
theorem IsGoodCut.weakAmalgamation [Countable M] (hM : RecursivelySaturated ℒₒᵣ M)
    (h : IsGoodCut I e c) : WeakAmalgamation (stab I) := by
  rintro n V hV O hO ⟨g₀, hg₀⟩
  have hΓ : stab I ≤ aut M := stab_le_aut I
  obtain ⟨a₀, ha₀⟩ := exists_stabilizer_subset hΓ hV
  obtain ⟨a₁, ha₁⟩ := exists_forall_apply_eq_imp hΓ hO hg₀
  let a : M := ⟪a₀, a₁⟫
  obtain ⟨f, hf, hfs⟩ := h.exists_same hM a (fun k ↦ g₀ k) (fun k ↦ (g₀ k).2)
  obtain ⟨a', b', ha', hb', hab', hcl⟩ :=
    h.exists_entry (a := f a) (b := fun k ↦ f ((g₀ k : Equiv.Perm M) a)) hfs
  let F : stab I := ⟨f, hf⟩
  have hcont (A B : stab I) : Continuous fun (g : Fin n → stab I) k ↦ A * g k * B :=
    continuous_pi fun k ↦ (continuous_const.mul (continuous_apply k)).mul continuous_const
  have hopen : IsOpen {g : Fin n → stab I | ∀ k, (g k : Equiv.Perm M) a' = b' k} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k ↦ (isOpen_setOf_apply_eq (stab I) a' (b' k)).preimage
      (continuous_apply k : Continuous fun g : Fin n → stab I ↦ g k)
  let O' : Set (Fin n → stab I) :=
    (fun g k ↦ F * g k * F⁻¹) ⁻¹' {g | ∀ k, (g k : Equiv.Perm M) a' = b' k}
  refine ⟨O', fun g hg ↦ ha₁ g fun k ↦ ?_, hopen.preimage (hcont F F⁻¹), ?_, ?_⟩
  · -- `O'` is contained in `O`
    have h₁ : ((F * g k * F⁻¹ : stab I) : Equiv.Perm M) a' = b' k := hg k
    have h₂ : ((F * g k * F⁻¹ : stab I) : Equiv.Perm M) (f a) =
        f ((g₀ k : Equiv.Perm M) a) := by
      rw [← ha', entry, aut_znth (F * g k * F⁻¹).2.1, h₁, aut_zero (F * g k * F⁻¹).2.1]
      exact hb' k
    have h₃ : f ((g k : Equiv.Perm M) a) = f ((g₀ k : Equiv.Perm M) a) := by
      rw [← h₂]
      change _ = f ((g k : Equiv.Perm M) (f⁻¹ (f a)))
      simp
    have h₄ := f.injective h₃
    rw [aut_pair (g k).2.1, aut_pair (g₀ k).2.1] at h₄
    exact (pair_ext_iff.mp h₄).2
  · -- `O'` is not empty
    have h₁ (k : Fin n) : ∃ u ∈ stab I, u a' = b' k :=
      h.exists_stab_of_sameOver hM fun φ i hi ↦ by
        obtain ⟨s, hs, hφ⟩ := h.eval_iff φ hi
        exact hφ _ _ (hab' s hs k)
    choose u hu hu' using h₁
    refine ⟨fun k ↦ F⁻¹ * ⟨u k, hu k⟩ * F, fun k ↦ ?_⟩
    change f (f⁻¹ (u k (f (f⁻¹ a')))) = b' k
    simp [hu']
  · -- conjugation is transitive on `O'`
    rintro O₁ O₂ hO₁ hO₂ hsub₁ hsub₂ ⟨u, hu⟩ ⟨w, hw⟩
    have hinv (g : stab I) : F⁻¹ * (F * g * F⁻¹) * F = g := by group
    obtain ⟨c₁, hc₁⟩ := exists_forall_apply_eq_imp hΓ (hO₁.preimage (hcont F⁻¹ F))
      (g₀ := fun k ↦ F * u k * F⁻¹) (by simpa [Set.mem_preimage, hinv] using hu)
    obtain ⟨c₂, hc₂⟩ := exists_forall_apply_eq_imp hΓ (hO₂.preimage (hcont F⁻¹ F))
      (g₀ := fun k ↦ F * w k * F⁻¹) (by simpa [Set.mem_preimage, hinv] using hw)
    obtain ⟨g, hg, hga, x, hx, hx₁, hx₂⟩ := h.exists_conj hM hcl c₁ c₂
      (fun k ↦ ((F * u k * F⁻¹ : stab I) : Equiv.Perm M))
      (fun k ↦ ((F * w k * F⁻¹ : stab I) : Equiv.Perm M))
      (fun k ↦ (F * u k * F⁻¹).2) (fun k ↦ (F * w k * F⁻¹).2) (hsub₁ hu) (hsub₂ hw)
    let G : stab I := ⟨g, hg⟩
    let X (k : Fin n) : stab I := ⟨x k, hx k⟩
    refine ⟨F⁻¹ * G * F, ha₀ _ ?_, fun k ↦ F⁻¹ * X k * F, hc₁ X hx₁, ?_⟩
    · have h₁ : ((F⁻¹ * G * F : stab I) : Equiv.Perm M) a = a := by
        change f⁻¹ (g (f a)) = a
        rw [hga]
        simp
      rw [aut_pair (F⁻¹ * G * F).2.1] at h₁
      exact (pair_ext_iff.mp h₁).1
    · have h₁ := hc₂ (fun k ↦ G * X k * G⁻¹) hx₂
      have h₂ : conjTuple (F⁻¹ * G * F) (fun k ↦ F⁻¹ * X k * F) =
          fun k ↦ F⁻¹ * (G * X k * G⁻¹) * F := by
        funext k
        simp only [conjTuple]
        group
      rw [h₂]
      exact h₁

/-! ### The small index property -/

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [TopologicalSpace M] [DiscreteTopology M] in
/-- A **cut** contains `0`, it is an initial segment, and it is closed under successors. (A cut of
the paper is also different from `M`; this follows if some element does not belong to it.) -/
structure IsCut (I : Set M) : Prop where
  zero_mem : 0 ∈ I
  lt_mem {x y : M} : y ∈ I → x < y → x ∈ I
  succ_mem {x : M} : x ∈ I → x + 1 ∈ I

/-- **The small index property over a cut** (Theorem 3.4 of the paper). The cut that we construct is
strong. The theorem does not say this, because it is not needed any more. -/
theorem exists_isCut_smallIndex [Countable M] (hM : RecursivelySaturated ℒₒᵣ M) {d : M}
    (hd : IsNonstandardElement d) : ∃ I : Set M, IsCut I ∧ d ∉ I ∧
      ∀ H : Subgroup (stab I), #(stab I ⧸ H) < 𝔠 → IsOpen (H : Set (stab I)) := by
  obtain ⟨I, e, c, h, hdI⟩ := exists_isGoodCut hM hd
  exact ⟨I, ⟨h.zero_mem, h.lt_mem, h.succ_mem⟩, hdI,
    fun H hH ↦ (h.weakAmalgamation hM).isOpen_of_mk_quotient_lt H hH⟩

end Topology

end P0032
