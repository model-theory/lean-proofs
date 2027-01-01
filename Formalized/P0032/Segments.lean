module

public import Formalized.Common.PeanoSegments

/-!
# P0032: automorphisms that fix an initial segment

Let `M` be a countable recursively saturated model of Peano arithmetic. This file corresponds to
Section 3.1 of the paper. For a nonstandard element `d` the paper writes `K_d` for the group of all
automorphisms that fix all elements up to `d`; here this is `stab (Set.Iic d)`. The union of these
groups is the group `T` of the paper (`P0032.GermTrivial`), and `stab (insert a (Set.Iic d))` is the
group `K_d ∩ G_a`.

* `P0032.exists_mem_stab_insert`: Lemma 3.1 (ii) of the paper. Part (i) is `stab_expSegment`.
* `P0032.exists_germTrivial_apply_eq`: Lemma 3.1 (iii) of the paper. The group `T` is dense in the
  group of all automorphisms.
* `P0032.eq_top_of_isOpen_of_normal`: Lemma 3.2 of the paper. The group `K_d ∩ G_a` has no proper
  open normal subgroup.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0032

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The automorphism `g` fixes all elements up to some nonstandard element. In the paper the set of
these automorphisms is the group `T`. -/
def GermTrivial (g : Equiv.Perm M) : Prop := ∃ d, IsNonstandardElement d ∧ g ∈ stab (Set.Iic d)

theorem conj_mem_stab_Iic {g h : Equiv.Perm M} {d : M} (hg : g ∈ stab (Set.Iic d))
    (hh : h ∈ aut M) : h * g * h⁻¹ ∈ stab (Set.Iic (h d)) := by
  refine mem_stab_iff.mpr ⟨mul_mem (mul_mem hh hg.1) (inv_mem hh), fun x hx ↦ ?_⟩
  have h₁ : h⁻¹ x ≤ d := by
    rw [← aut_le hh]
    simpa using hx
  change h (g (h⁻¹ x)) = x
  rw [apply_of_mem_stab hg h₁]
  simp

theorem aut_isNonstandardElement {h : Equiv.Perm M} (hh : h ∈ aut M) {d : M}
    (hd : IsNonstandardElement d) : IsNonstandardElement (h d) := fun n ↦ by
  rw [← aut_natCast hh, aut_lt hh]
  exact hd n

/-- The group `T` is normal in the group of all automorphisms. -/
theorem GermTrivial.conj {g h : Equiv.Perm M} (hg : GermTrivial g) (hh : h ∈ aut M) :
    GermTrivial (h * g * h⁻¹) := by
  obtain ⟨d, hd, hg⟩ := hg
  exact ⟨h d, aut_isNonstandardElement hh hd, conj_mem_stab_Iic hg hh⟩

variable [Countable M]

/-- Lemma 3.1 (ii) of the paper, with parameters up to some element above the segment. -/
theorem exists_mem_stab_insert_of_notMem (hM : RecursivelySaturated ℒₒᵣ M) {d a u u' e : M}
    (he : e ∉ expSegment d) (hu : SameOver (Set.Iic e) ⟪u, a⟫ ⟪u', a⟫) :
    ∃ h ∈ stab (insert a (Set.Iic d)), h u = u' := by
  obtain ⟨h, hh, hhu⟩ := (isExpCut_expSegment d).exists_stab hM he hu
  rw [aut_pair hh.1] at hhu
  obtain ⟨h₁, h₂⟩ := pair_ext_iff.mp hhu
  refine ⟨h, mem_stab_iff.mpr ⟨hh.1, ?_⟩, h₁⟩
  rintro x (rfl | hx)
  exacts [h₂, apply_of_mem_stab hh (le_mem_expSegment hx)]

/-- **Lemma 3.1 (ii) of the paper.** If `u` and `u'` satisfy the same formulas with the parameter
`a` and with parameters from the segment of `d`, then an element of `K_d ∩ G_a` maps `u` to `u'`. -/
theorem exists_mem_stab_insert (hM : RecursivelySaturated ℒₒᵣ M) {d a u u' : M}
    (hu : SameOver (expSegment d) ⟪u, a⟫ ⟪u', a⟫) :
    ∃ h ∈ stab (insert a (Set.Iic d)), h u = u' := by
  obtain ⟨e, he, hu⟩ := exists_notMem_expSegment hM hu
  exact exists_mem_stab_insert_of_notMem hM he hu

omit [Countable M] in
/-- The iterated exponential functions map standard numbers to standard numbers. -/
theorem exists_natCast_iterate_exp (n k : ℕ) : ∃ l : ℕ, Exp.exp^[n] (k : M) = l := by
  induction n with
  | zero => exact ⟨k, rfl⟩
  | succ n ih =>
    obtain ⟨l, hl⟩ := ih
    have h₁ (l : ℕ) : ∃ l' : ℕ, Exp.exp (l : M) = l' := by
      induction l with
      | zero => exact ⟨1, by simp⟩
      | succ l ih =>
        obtain ⟨l', hl'⟩ := ih
        refine ⟨2 * l', ?_⟩
        push_cast
        rw [exp_succ, hl']
    obtain ⟨l', hl'⟩ := h₁ l
    exact ⟨l', by rw [Function.iterate_succ_apply', hl, hl']⟩

/-- **Lemma 3.1 (iii) of the paper.** The group `T` is dense: for every automorphism `g` and every
element `u` some element of `T` agrees with `g` at `u`. -/
theorem exists_germTrivial_apply_eq (hM : RecursivelySaturated ℒₒᵣ M) {g : Equiv.Perm M}
    (hg : g ∈ aut M) (u : M) : ∃ t ∈ aut M, GermTrivial t ∧ t u = g u := by
  -- a nonstandard `d` such that `u` and `g u` look the same for parameters above the segment of `d`
  obtain ⟨E, hE, hE'⟩ := exists_iterate_exp (M := M)
  obtain ⟨z, hz⟩ := exists_forall_of_recPred hM (P := fun m (v : Fin 3 → M) ↦
      (m : M) < π₁ (v 0) ∧ E m (π₁ (v 0)) < π₂ (v 0) ∧ ∀ i ≤ π₂ (v 0),
        (M ⊧/![v 1, i] (nthFormula 2 m) ↔ M ⊧/![v 2, i] (nthFormula 2 m)))
    (by show_definable [RecFun.app₂ (h := hE)]) ![u, g u] fun m ↦ by
      obtain ⟨l, hl⟩ := exists_natCast_iterate_exp (M := M) m (m + 1)
      refine ⟨⟪((m + 1 : ℕ) : M), ((l + 1 : ℕ) : M)⟫, fun m' hm' ↦ ⟨?_, ?_, fun i hi ↦ ?_⟩⟩
      · change (m' : M) < π₁ ⟪((m + 1 : ℕ) : M), ((l + 1 : ℕ) : M)⟫
        rw [pi₁_pair]
        exact_mod_cast Nat.lt_succ_of_le hm'
      · change E m' (π₁ ⟪((m + 1 : ℕ) : M), ((l + 1 : ℕ) : M)⟫) <
          π₂ ⟪((m + 1 : ℕ) : M), ((l + 1 : ℕ) : M)⟫
        rw [pi₁_pair, pi₂_pair, hE']
        have h₁ : Monotone fun k ↦ Exp.exp^[k] ((m + 1 : ℕ) : M) :=
          monotone_nat_of_le_succ fun k ↦ by
            rw [Function.iterate_succ_apply']
            exact (lt_exp _).le
        refine (h₁ hm').trans_lt ?_
        change Exp.exp^[m] ((m + 1 : ℕ) : M) < _
        rw [hl]
        exact_mod_cast Nat.lt_succ_self l
      · obtain ⟨i, rfl⟩ := eq_nat_of_le_nat (n := l + 1) (by simpa using hi)
        have h₁ := eval_aut₂ hg (nthFormula 2 m') u i
        rw [aut_natCast hg] at h₁
        exact h₁.symm
  have hd : IsNonstandardElement (π₁ z) := fun n ↦ (hz n).1
  have he : π₂ z ∉ expSegment (π₁ z) := by
    rintro ⟨n, hn⟩
    have h₁ : E n (π₁ z) < π₂ z := (hz n).2.1
    rw [hE'] at h₁
    exact hn.not_gt h₁
  obtain ⟨t, ht, htu⟩ := (isExpCut_expSegment (π₁ z)).exists_stab hM he (u := u) (u' := g u)
    fun φ i hi ↦ by
      have h₁ := (hz (Encodable.encode φ)).2.2 i hi
      rwa [nthFormula_encode] at h₁
  exact ⟨t, ht.1, ⟨_, hd, stab_expSegment (π₁ z) ▸ ht⟩, htu⟩

/-- **Lemma 3.2 of the paper.** The group `K_d ∩ G_a` has no proper open normal subgroup. Here it is
not important that `d` is nonstandard. -/
theorem eq_top_of_isOpen_of_normal [TopologicalSpace M] [DiscreteTopology M]
    (hM : RecursivelySaturated ℒₒᵣ M) (d a : M) (V : Subgroup (stab (insert a (Set.Iic d))))
    [V.Normal] (hV : IsOpen (V : Set (stab (insert a (Set.Iic d))))) : V = ⊤ := by
  let L := stab (insert a (Set.Iic d))
  have hLE {g : Equiv.Perm M} (hg : g ∈ L) : ∀ i ∈ expSegment d, g i = i := by
    have h₁ : g ∈ stab (Set.Iic d) := stab_anti (Set.subset_insert _ _) hg
    rw [stab_expSegment] at h₁
    exact fun i hi ↦ apply_of_mem_stab h₁ hi
  have hLa {g : Equiv.Perm M} (hg : g ∈ L) : g a = a :=
    apply_of_mem_stab hg (Set.mem_insert _ _)
  obtain ⟨c, hc⟩ := (isOpen_iff_exists_stabilizer (stab_le_aut _)).mp hV
  refine eq_top_iff.mpr fun g _ ↦ ?_
  have hg := g.2.1
  set c' := (g : Equiv.Perm M) c with hc'
  -- an element `y` that looks like `c`, such that `c` and `c'` look the same over `y`
  obtain ⟨E, hE, hE'⟩ := exists_iterate_exp (M := M)
  obtain ⟨z, hz⟩ := exists_forall_of_recPred hM (P := fun m (v : Fin 5 → M) ↦
      E m (v 1) < π₂ (v 0) ∧ ∀ i ≤ π₂ (v 0),
        (M ⊧/![⟪v 3, v 2⟫, i] (nthFormula 2 m) ↔ M ⊧/![⟪π₁ (v 0), v 2⟫, i] (nthFormula 2 m)) ∧
        (M ⊧/![⟪v 3, ⟪v 2, π₁ (v 0)⟫⟫, i] (nthFormula 2 m) ↔
          M ⊧/![⟪v 4, ⟪v 2, π₁ (v 0)⟫⟫, i] (nthFormula 2 m)))
    (by show_definable [RecFun.app₂ (h := hE)]) ![d, a, c, c'] fun m ↦ by
      -- the truth table of `⟪c, a⟫` up to `e`
      set e := Exp.exp^[m + 1] d with he
      have heE : e ∈ expSegment d := ⟨m + 1, le_rfl⟩
      obtain ⟨t, ht⟩ := DefPred.exists_code (P := fun v : Fin 2 → M ↦ ∃ m' : Fin (m + 1),
        π₁ (v 0) = ((m' : ℕ) : M) ∧ M ⊧/![v 1, π₂ (v 0)] (nthFormula 2 m')) (by show_definable)
          ![⟪c, a⟫] ⟪((m + 1 : ℕ) : M), e + 1⟫
      have hJ := isExpCut_expSegment d
      have htE : t ∈ expSegment d := hJ.le_mem
        (hJ.exp_mem (hJ.pair_mem (hJ.natCast_mem (m + 1)) (hJ.succ_mem heE)))
          (lt_exp_iff.mpr fun z hz ↦ ((ht z).mp hz).1).le
      have ht' (m' : ℕ) (hm' : m' ≤ m) (i : M) (hi : i ≤ e) :
          M ⊧/![⟪c, a⟫, i] (nthFormula 2 m') ↔ ⟪(m' : M), i⟫ ∈ t := by
        rw [ht]
        constructor
        · exact fun h₁ ↦ ⟨pair_lt_pair (by exact_mod_cast Nat.lt_succ_of_le hm')
            (lt_succ_iff_le.mpr hi), ⟨m', Nat.lt_succ_of_le hm'⟩, by simp, by simpa using h₁⟩
        · rintro ⟨-, m'', h₁, h₂⟩
          have h₃ : m' = m'' := by simpa using h₁
          subst h₃
          simpa using h₂
      -- the least element with this table is fixed by `g`
      obtain ⟨f, hf, hf'⟩ := exists_least (P := fun v : Fin 4 → M ↦ ∀ m' : Fin (m + 1),
        ∀ i ≤ v 2, (⟪((m' : ℕ) : M), i⟫ ∈ v 1 ↔ M ⊧/![⟪v 0, v 3⟫, i] (nthFormula 2 m')))
          (by show_definable)
      set y := f ![t, e, a] with hy
      have hty (m' : ℕ) (hm' : m' ≤ m) (i : M) (hi : i ≤ e) :
          ⟪(m' : M), i⟫ ∈ t ↔ M ⊧/![⟪y, a⟫, i] (nthFormula 2 m') :=
        (hf' ![t, e, a] ⟨c, fun m' i hi ↦ (ht' m' (Nat.le_of_lt_succ m'.2) i hi).symm⟩).1
          ⟨m', Nat.lt_succ_of_le hm'⟩ i hi
      have hgy : (g : Equiv.Perm M) y = y := by
        have h₁ := hf.aut hg ![t, e, a]
        rwa [show (g : Equiv.Perm M) ∘ ![t, e, a] = ![t, e, a] from funext
          (by intro i; fin_cases i; exacts [hLE g.2 _ htE, hLE g.2 _ heE, hLa g.2])] at h₁
      refine ⟨⟪y, e⟫, fun m' hm' ↦ ⟨?_, fun i hi ↦ ⟨?_, ?_⟩⟩⟩
      · change E m' d < π₂ ⟪y, e⟫
        rw [hE', pi₂_pair, he]
        have h₁ : StrictMono fun k ↦ Exp.exp^[k] d := strictMono_nat_of_lt_succ fun k ↦ by
          rw [Function.iterate_succ_apply']
          exact lt_exp _
        exact h₁ (Nat.lt_succ_of_le hm')
      · have hi' : i ≤ e := by simpa using hi
        simpa using (ht' m' hm' i hi').trans (hty m' hm' i hi')
      · have hi' : i ≤ e := by simpa using hi
        have h₁ := eval_aut₂ hg (nthFormula 2 m') ⟪c, ⟪a, y⟫⟫ i
        rw [aut_pair hg, aut_pair hg, hLa g.2, hgy, hLE g.2 _ (hJ.le_mem heE hi')] at h₁
        simpa using h₁.symm
  have he : π₂ z ∉ expSegment d := by
    rintro ⟨n, hn⟩
    have h₁ : E n d < π₂ z := (hz n).1
    rw [hE'] at h₁
    exact hn.not_gt h₁
  have hz' (φ : ArithmeticSemisentence 2) (i : M) (hi : i ≤ π₂ z) :=
    (hz (Encodable.encode φ)).2 i hi
  simp only [nthFormula_encode] at hz'
  -- `V` contains the stabilizer of `y`
  obtain ⟨h, hh, hhc⟩ : ∃ h ∈ L, h c = π₁ z :=
    exists_mem_stab_insert_of_notMem hM he fun φ i hi ↦ (hz' φ i hi).1
  have hy (x : L) (hx : (x : Equiv.Perm M) (π₁ z) = π₁ z) : x ∈ V := by
    have h₁ : (⟨h, hh⟩ : L)⁻¹ * x * ⟨h, hh⟩ ∈ V := hc (⟨h, hh⟩⁻¹ * x * ⟨h, hh⟩) (by
      change h⁻¹ ((x : Equiv.Perm M) (h c)) = c
      rw [hhc, hx, ← hhc]
      simp)
    have h₂ := ‹V.Normal›.conj_mem _ h₁ ⟨h, hh⟩
    simpa [mul_assoc] using h₂
  -- some element of `V` maps `c` to `c'`
  obtain ⟨h', hh', hhc'⟩ := (isExpCut_expSegment d).exists_stab hM he
    fun φ i hi ↦ (hz' φ i hi).2
  rw [aut_pair hh'.1, aut_pair hh'.1] at hhc'
  obtain ⟨h₁, h₂⟩ := pair_ext_iff.mp hhc'
  obtain ⟨h₃, h₄⟩ := pair_ext_iff.mp h₂
  have h₅ : h' ∈ L := mem_stab_iff.mpr ⟨hh'.1, by
    rintro x (rfl | hx)
    exacts [h₃, apply_of_mem_stab hh' (le_mem_expSegment hx)]⟩
  have h₆ : (⟨h', h₅⟩ : L)⁻¹ * g ∈ V := hc (⟨h', h₅⟩⁻¹ * g) (by
    change h'⁻¹ ((g : Equiv.Perm M) c) = c
    rw [← hc', ← show h' c = c' from h₁]
    simp)
  have h₇ := V.mul_mem (hy ⟨h', h₅⟩ h₄) h₆
  rwa [mul_inv_cancel_left] at h₇

end P0032
