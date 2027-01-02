module

public import Formalized.P0025.Tennenbaum.Tree
import Formalized.P0025.Sentences.Bounded
import Mathlib.Data.List.GetD
import PaperLib.NumberTheory.Diophantine.DPRM
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.RecursiveIn

/-!
# P0025: Tennenbaum's argument

Let `M` be a model of `PA⁻` with a nonstandard initial segment that satisfies Peano arithmetic. If
the addition or the multiplication of `M` is computable from a set `B`, then every infinite
computable binary tree has an infinite path that is computable from `B`
(`P0025.exists_path_of_computable`). There is an infinite computable binary tree without computable
infinite paths (`P0025.diagonalTree`). So neither the addition nor the multiplication of `M` is
computable (`P0025.not_computable_of_segment`). Here the universe of `M` is the set `ℕ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Nat.Partrec Nat.Partrec.Code

universe u

namespace P0025

open Question

/-! ### Computable sets and bounded formulas -/

/-- The projection of a recursively enumerable set of tuples: `v ∈ S` if and only if some number `s`
satisfies the bounded formula `δ(s, v)`. -/
theorem exists_fml_of_rePred {n : ℕ} {S : Set (Fin n → ℕ)} (hS : REPred (· ∈ S)) :
    ∃ δ : Fml (Option (Fin n)), δ.sg true ∧ ∀ v, v ∈ S ↔ ∃ s, δ.Holds (push s v) := by
  obtain ⟨r, P, hP⟩ :=
    MvPolynomial.isNatDiophantine_iff.1 (MvPolynomial.isNatDiophantine_of_rePred hS)
  obtain ⟨p, hp⟩ := exists_poly_eval P
  obtain ⟨t, t', ht⟩ := exists_trm p
  refine ⟨.exFin r (.var none) (.eq (t.map (Sum.map some id)) (t'.map (Sum.map some id))),
    by rw [Fml.sg_exFin]; rfl, fun v => ?_⟩
  have key (s : ℕ) (w : Fin r → ℕ) : Sum.elim (push s v) w ∘ Sum.map some id = Sum.elim v w := by
    funext i; rcases i with i | i <;> rfl
  have h₁ (w : Fin r → ℕ) : t.val (Sum.elim v w) = t'.val (Sum.elim v w) ↔
      MvPolynomial.eval (Sum.elim (fun i => (v i : ℤ)) fun j => (w j : ℤ)) P = 0 := by
    have h₂ : (Sum.elim (fun i => (v i : ℤ)) fun j => (w j : ℤ)) =
        fun i => ((Sum.elim v w i : ℕ) : ℤ) := by
      funext i; rcases i with i | i <;> rfl
    rw [h₂, ← hp, ht, sub_eq_zero, Nat.cast_inj]
  simp only [Fml.holds_exFin, Fml.Holds, Trm.val_map, key, h₁]
  refine (hP v).trans ⟨fun ⟨w, hw⟩ => ⟨∑ j, w j, w, fun j => ?_, hw⟩, fun ⟨_, w, _, hw⟩ => ⟨w, hw⟩⟩
  exact Finset.single_le_sum (f := w) (fun j _ => Nat.zero_le _) (Finset.mem_univ j)

/-- The formula `∃ w ≤ K, ε₁(w) ∧ ∀ w' ≤ w, ¬ ε₀(w')`, where `K` is the last variable. -/
def omegaFml (ε₁ ε₀ : Fml (Option (Fin 3))) : Fml (Fin 3) :=
  .bex (.var 2) (.and ε₁ (.ball (.var none)
    (.not (ε₀.map fun o => o.elim none (some ∘ some)))))

/-- If a relation `S` between standard numbers is expressed by `∃ w, E₁ w`, and its negation by
`∃ w, E₀ w`, then it is also expressed by the bounded formula `P0025.omegaFml`. -/
theorem holds_omegaFml {M : Type u} [PAMinus M] {K : M} (hK : ∀ k : ℕ, (k : M) < K)
    {ε₁ ε₀ : Fml (Option (Fin 3))} {n r : M} {E₁ E₀ : ℕ → Prop} {S : Prop}
    (h₁ : ∀ w : ℕ, ε₁.Holds (push (w : M) ![n, r, K]) ↔ E₁ w)
    (h₀ : ∀ w : ℕ, ε₀.Holds (push (w : M) ![n, r, K]) ↔ E₀ w)
    (hS : S ↔ ∃ w, E₁ w) (hS' : ¬ S ↔ ∃ w, E₀ w) :
    (omegaFml ε₁ ε₀).Holds ![n, r, K] ↔ S := by
  have h : (omegaFml ε₁ ε₀).Holds ![n, r, K] ↔ ∃ w ≤ K, ε₁.Holds (push w ![n, r, K]) ∧
      ∀ w' ≤ w, ¬ ε₀.Holds (push w' ![n, r, K]) := by
    refine exists_congr fun w => and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun w' =>
      imp_congr Iff.rfl (not_congr ?_)))
    rw [Fml.holds_map]
    refine iff_of_eq (congrArg ε₀.Holds (funext fun o => ?_))
    cases o <;> rfl
  rw [h]
  constructor
  · rintro ⟨w, _, hw, hw'⟩
    by_contra hn
    obtain ⟨w₀, hw₀⟩ := hS'.1 hn
    have hlt : w < w₀ := by
      by_contra! hle
      exact hw' _ hle ((h₀ w₀).2 hw₀)
    obtain ⟨w, _, rfl⟩ := exists_natCast_of_le hlt.le
    exact hn (hS.2 ⟨w, (h₁ w).1 hw⟩)
  · intro hS₁
    obtain ⟨w, hw⟩ := hS.1 hS₁
    refine ⟨w, (hK w).le, (h₁ w).2 hw, fun w' hw' h' => ?_⟩
    obtain ⟨w', _, rfl⟩ := exists_natCast_of_le hw'
    exact hS'.2 ⟨w', (h₀ w').1 h'⟩ hS₁

theorem primrec_digits : Primrec fun q : ℕ × ℕ => digits q.1 q.2 :=
  Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    (Primrec.nat_testBit.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂

/-- A computable set of sequences of zeros and ones is defined by a bounded formula. -/
theorem exists_fml_of_computable {D : Set (List Bool)}
    (hD : Computable (D.indicator 1 : List Bool → ℕ)) : ∃ ω : Fml (Fin 3),
      ∀ (M : Type u) [PAMinus M] (K : M), (∀ k : ℕ, (k : M) < K) → ∀ n r : ℕ,
        ω.Holds ![(n : M), (r : M), K] ↔ digits n r ∈ D := by
  have hind (s : List Bool) : (D.indicator 1 s : ℕ) = 1 ↔ s ∈ D := by
    by_cases h : s ∈ D <;> simp [h]
  have hcomp : ComputablePred (· ∈ {v : Fin 2 → ℕ | digits (v 0) (v 1) ∈ D}) := by
    refine ComputablePred.computable_iff.2 ⟨fun v => (D.indicator 1 (digits (v 0) (v 1)) : ℕ) == 1,
      (Primrec.beq.comp Primrec.id (Primrec.const 1)).to_comp.comp (hD.comp (primrec_digits.comp
        ((Primrec.fin_app.comp Primrec.id (Primrec.const 0)).pair
          (Primrec.fin_app.comp Primrec.id (Primrec.const 1)))).to_comp), funext fun v => ?_⟩
    simp only [Set.mem_ofPred_eq, beq_iff_eq, hind]
  obtain ⟨δ₁, -, h₁⟩ := exists_fml_of_rePred hcomp.to_re
  obtain ⟨δ₀, -, h₀⟩ := exists_fml_of_rePred (S := {v | digits (v 0) (v 1) ∈ D}ᶜ) hcomp.not.to_re
  let e : Option (Fin 2) → Option (Fin 3) := Option.map ![0, 1]
  refine ⟨omegaFml (δ₁.map e) (δ₀.map e), fun M _ K hK n r => ?_⟩
  have key (δ : Fml (Option (Fin 2))) (w : ℕ) :
      (δ.map e).Holds (push (w : M) ![(n : M), (r : M), K]) ↔ δ.Holds (push w ![n, r]) := by
    rw [Fml.holds_map, ← Fml.holds_comp_iff (isInitial_natCast M)]
    refine iff_of_eq (congrArg δ.Holds (funext fun o => ?_))
    match o with
    | Option.none => rfl
    | Option.some 0 => rfl
    | Option.some 1 => rfl
  exact holds_omegaFml hK (key δ₁) (key δ₀) (h₁ ![n, r]) (h₀ ![n, r])

/-- **Tennenbaum's argument for computable trees.** Suppose that `M` has a nonstandard initial
segment that satisfies Peano arithmetic, and that the addition or the multiplication of `M` is
computable with the oracles `O`. Then every infinite computable binary tree has an infinite path
that is computable with these oracles. -/
theorem exists_path_of_computable {M : Type u} [PAMinus M] [Primcodable M]
    (hM : @HasPASegment M (lstr M)) {D : Set (List Bool)} (hD : IsBinaryTree D)
    (hinf : D.Infinite) (hcomp : Computable (D.indicator 1 : List Bool → ℕ)) {O : Set (ℕ →. ℕ)}
    (h : ComputableIn₂ O (fun x y : M => x + y) ∨ ComputableIn₂ O fun x y : M => x * y) :
    ∃ f : ℕ → Bool, IsPath D f ∧ ComputableIn O f := by
  obtain ⟨J, hJ, ⟨x, hx, hx'⟩, hind⟩ := hasPASegment_iff.1 hM
  obtain ⟨ω, hω⟩ := exists_fml_of_computable.{u} hcomp
  let _ := paMinusSubsemiring J hJ
  have hK : ∀ k : ℕ, (k : J) < ⟨x, hx⟩ := fun k => hx' k
  exact exists_path J hJ hind hD hinf ω hK (fun n r _ => hω J _ hK n r) h

/-- If an operation is computable in terms of a numbering `e` of `M`, then it is computable. -/
theorem computableIn₂_of_equiv {M : Type u} (e : M ≃ ℕ) {f : M → M → M} {O : Set (ℕ →. ℕ)}
    (h : ComputableIn₂ O fun m n : ℕ => e (f (e.symm m) (e.symm n))) :
    let _ := Primcodable.ofEquiv ℕ e
    ComputableIn₂ O f := by
  let _ := Primcodable.ofEquiv ℕ e
  have h₁ := (show ComputableIn O fun p : ℕ × ℕ => e (f (e.symm p.1) (e.symm p.2)) from h).comp
    (((Primrec.of_equiv (e := e)).comp Primrec.fst).pair
      ((Primrec.of_equiv (e := e)).comp Primrec.snd)).computableIn
  have h₂ := (Primrec.of_equiv_symm (e := e)).computableIn.comp h₁
  simp only [e.symm_apply_apply] at h₂
  exact h₂

/-! ### A computable tree without computable paths -/

/-- The set of all finite sequences `s` such that the computation of the function with the number
`e` at the place `e` does not end with the result `s(e)` after at most `n` steps, for all `e < n`,
where `n` is the length of `s`. -/
def diagonalTree : Set (List Bool) :=
  {s | ∀ e < s.length, evaln s.length (Denumerable.ofNat Code e) e ≠
    some (s.getD e false).toNat}

theorem isBinaryTree_diagonalTree : IsBinaryTree diagonalTree := by
  rintro s t ⟨u, rfl⟩ h e he h'
  refine h e (by rw [List.length_append]; omega) ?_
  rw [List.getD_append _ _ _ _ he]
  exact evaln_mono (by rw [List.length_append]; omega) h'

theorem infinite_diagonalTree : diagonalTree.Infinite := by
  classical
  let f : ℕ → Bool := fun e => decide (0 ∈ (Denumerable.ofNat Code e).eval e)
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (List.range n).map f)
    (fun m n h => by simpa using congrArg List.length h) fun n e he h => ?_
  have he' : e < n := by simpa using he
  have h₁ : ((List.range n).map f).getD e false = f e := by simp [List.getD, he']
  rw [h₁] at h
  have h₂ := evaln_sound h
  by_cases h₃ : 0 ∈ (Denumerable.ofNat Code e).eval e
  · have h₄ : f e = true := decide_eq_true h₃
    rw [h₄] at h₂
    exact absurd (Part.mem_unique h₂ h₃) (by decide)
  · have h₄ : f e = false := decide_eq_false h₃
    rw [h₄] at h₂
    exact h₃ h₂

theorem computable_diagonalTree : Computable (diagonalTree.indicator 1 : List Bool → ℕ) := by
  classical
  have h₁ : PrimrecRel fun (e : ℕ) (s : List Bool) =>
      evaln s.length (Denumerable.ofNat Code e) e ≠ some (s.getD e false).toNat := by
    refine PrimrecPred.not (Primrec.eq.comp (primrec_evaln.comp
      (((Primrec.list_length.comp Primrec.snd).pair ((Primrec.ofNat Code).comp Primrec.fst)).pair
        Primrec.fst)) (Primrec.option_some.comp ?_))
    refine ((Primrec.dom_finite Bool.toNat).comp
      ((Primrec.list_getD false).comp Primrec.snd Primrec.fst)).of_eq fun q => rfl
  have h₂ : PrimrecPred fun s : List Bool => s ∈ diagonalTree := by
    refine ((h₁.forall_mem_list.comp (Primrec.list_range.comp Primrec.list_length)
      Primrec.id).of_eq fun s => ?_)
    simp only [List.mem_range, id]
    rfl
  refine ((Primrec.ite h₂ (Primrec.const 1) (Primrec.const 0)).of_eq fun s => ?_).to_comp
  simp only [Set.indicator_apply, Pi.one_apply]

/-- The tree has no computable infinite path. -/
theorem not_computable_of_isPath {f : ℕ → Bool} (h : IsPath diagonalTree f) : ¬ Computable f := by
  intro hf
  have h₁ : Computable fun e => (f e).toNat := (Primrec.dom_finite Bool.toNat).to_comp.comp hf
  obtain ⟨c, hc⟩ := exists_code.1 (Partrec.nat_iff.1 h₁.partrec)
  let e := Encodable.encode c
  have h₂ : (f e).toNat ∈ (Denumerable.ofNat Code e).eval e := by
    rw [Denumerable.ofNat_encode, hc]
    exact Part.mem_some _
  obtain ⟨k, hk⟩ := evaln_complete.1 h₂
  have h₃ := h (max k (e + 1)) e (by simp)
  refine h₃ ?_
  have h₄ : ((List.range (max k (e + 1))).map f).getD e false = f e := by simp [List.getD]
  rw [h₄]
  exact evaln_mono (by simp) hk

/-- **Tennenbaum's argument.** Suppose that `M` has a nonstandard initial segment that satisfies
Peano arithmetic. Then neither the addition nor the multiplication of `M` is computable. -/
theorem not_computable_of_segment {M : Type u} [PAMinus M] [Primcodable M]
    (hM : @HasPASegment M (lstr M)) :
    ¬ (Computable₂ fun x y : M => x + y) ∧ ¬ (Computable₂ fun x y : M => x * y) := by
  have key : ¬ (ComputableIn₂ ∅ (fun x y : M => x + y) ∨
      ComputableIn₂ ∅ fun x y : M => x * y) := fun h => by
    obtain ⟨f, hf, hf'⟩ := exists_path_of_computable hM isBinaryTree_diagonalTree
      infinite_diagonalTree computable_diagonalTree h
    exact not_computable_of_isPath hf (TauCeti.computableIn_empty_iff.1 hf')
  exact ⟨fun h => key (.inl (TauCeti.computableIn_empty_iff.2 h)),
    fun h => key (.inr (TauCeti.computableIn_empty_iff.2 h))⟩

end P0025
