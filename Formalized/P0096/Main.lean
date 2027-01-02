module

public import Formalized.P0096.Tower
public import Formalized.P0096.Theory

/-!
# P0096: strictly `n`-dependent fields

The main theorem of the paper on P0096, *Strictly `n`-dependent fields*, from the facts on fields of
general type that are collected in `P0096.GeneralTypeFacts`: for every `n ≥ 2` there is a countable
field of characteristic zero whose theory in the language of rings is `n`-dependent, but not
`(n - 1)`-dependent.

The formula `∃ w y, w ≠ 0 ∧ y ^ 2 = (x₁ ⋯ xₙ) ^ 5 * w ^ 10 - 1` says in the field that the vertices
`x₁, …, xₙ` form an edge of a random `n`-partite hypergraph. So it has the `(n - 1)`-independence
property.

## Main statements

* `P0096.Ground.not_isNDependent`: Corollary 4.4 of the paper.
* `P0096.main_of_facts`: Theorem 1.3 of the paper from the facts on general type.
-/

@[expose] public section

namespace P0096

open MvPolynomial FirstOrder Language

/-- Every polynomial with integer coefficients is the value of a term. -/
theorem exists_term {β : Type*} (p : MvPolynomial β ℤ) : ∃ t : Language.ring.Term β,
    ∀ (R : Type) [CommRing R] [FirstOrder.Ring.CompatibleRing R] (v : β → R),
      t.realize v = aeval v p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    induction a using Int.induction_on with
    | zero => exact ⟨0, fun R _ _ v ↦ by simp⟩
    | succ i ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨t + 1, fun R _ _ v ↦ by simp [ht R v]⟩
    | pred i ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨t + -1, fun R _ _ v ↦ by simp [ht R v, sub_eq_add_neg]⟩
  | add p q hp hq =>
    obtain ⟨t, ht⟩ := hp
    obtain ⟨t', ht'⟩ := hq
    exact ⟨t + t', fun R _ _ v ↦ by simp [ht R v, ht' R v]⟩
  | mul_X p j hp =>
    obtain ⟨t, ht⟩ := hp
    exact ⟨t * Term.var j, fun R _ _ v ↦ by simp [ht R v]⟩

/-- There is a formula that says that the equation `y ^ 2 = (x * y₁ ⋯ yₘ) ^ 5 * w ^ 10 - 1` has a
solution with `w ≠ 0`. -/
theorem exists_edge_formula (m : ℕ) : ∃ φ : Language.ring.Formula (Fin 1 ⊕ (Fin m × Fin 1)),
    ∀ (R : Type) [CommRing R] [FirstOrder.Ring.CompatibleRing R] (v : Fin 1 ⊕ (Fin m × Fin 1) → R),
      φ.Realize v ↔ ∃ w y : R, w ≠ 0 ∧
        y ^ 2 = (v (Sum.inl 0) * ∏ l, v (Sum.inr (l, 0))) ^ 5 * w ^ 10 - 1 := by
  obtain ⟨t₁, ht₁⟩ := exists_term
    (X (Sum.inr 1) ^ 2 : MvPolynomial ((Fin 1 ⊕ (Fin m × Fin 1)) ⊕ Fin 2) ℤ)
  obtain ⟨t₂, ht₂⟩ := exists_term
    ((X (Sum.inl (Sum.inl 0)) * ∏ l, X (Sum.inl (Sum.inr (l, 0)))) ^ 5 * X (Sum.inr 0) ^ 10 - 1 :
      MvPolynomial ((Fin 1 ⊕ (Fin m × Fin 1)) ⊕ Fin 2) ℤ)
  let ψ : Language.ring.BoundedFormula (Fin 1 ⊕ (Fin m × Fin 1)) 2 :=
    (Term.bdEqual (Term.var (Sum.inr 0)) 0).not ⊓ Term.bdEqual t₁ t₂
  refine ⟨ψ.exs, fun R _ _ v ↦ ?_⟩
  rw [BoundedFormula.realize_exs]
  have key : ∀ xs : Fin 2 → R, ψ.Realize v xs ↔ xs 0 ≠ 0 ∧
      xs 1 ^ 2 = (v (Sum.inl 0) * ∏ l, v (Sum.inr (l, 0))) ^ 5 * xs 0 ^ 10 - 1 := by
    intro xs
    simp only [ψ, BoundedFormula.realize_inf, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
      FirstOrder.Ring.realize_zero, ht₁, ht₂]
    simp
  constructor
  · rintro ⟨xs, hxs⟩
    exact ⟨xs 0, xs 1, (key xs).1 hxs⟩
  · rintro ⟨w, y, h⟩
    exact ⟨![w, y], (key _).2 (by simpa using h)⟩

namespace Ground

variable {n : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]

/-- Corollary 4.4 of the paper: the theory of the field `K` is not `(n - 1)`-dependent. -/
theorem not_isNDependent {G : GeneralTypeFacts} {m : ℕ} (D : Ground (m + 1) Ω) {K : Subfield Ω}
    (hm : 1 ≤ m) (hadm : G.Adm (D.fld K).B K) [FirstOrder.Ring.CompatibleRing K] :
    ¬ (Language.ring.completeTheory K).IsNDependent m := by
  classical
  obtain ⟨φ, hφ⟩ := exists_edge_formula m
  intro h
  refine h 1 1 φ fun N ↦ ⟨K, inferInstance, inferInstance, inferInstance, ?_⟩
  have hxK : ∀ v, D.x v ∈ K := fun v ↦ hadm.1 (Subfield.subset_closure
    (HField.mem_sub.2 (Or.inr (Or.inl ((D.mem_vert K).2 ⟨v, rfl⟩)))))
  let a : Fin m → Fin N → Fin 1 → K := fun l i _ ↦ ⟨D.x (l.succ, i), hxK _⟩
  refine ⟨a, fun R ↦ ?_⟩
  -- the tuples of vertices in the parts `1, …, m`
  let e : (Fin m → Fin N) → Fin (m + 1) → Ω := fun i ↦ Fin.cons 0 fun l ↦ D.x (l.succ, i l)
  have he : ∀ i r, r ≠ 0 → e i r ∈ (D.fld K).V r := by
    intro i r hr
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hr
    exact ⟨i l, by simp [e]⟩
  have hinj : ∀ i j, (∀ r, r ≠ 0 → e i r = e j r) → i = j := by
    intro i j hij
    funext l
    have h1 := hij l.succ (Fin.succ_ne_zero l)
    simp only [e, Fin.cons_succ] at h1
    exact Fin.ext (congrArg Prod.snd (D.x_injective h1))
  obtain ⟨v, hv, -, h1, h2⟩ := D.exists_vertex K 0 ((Finset.univ.filter (· ∈ R)).image e)
    ((Finset.univ.filter (· ∉ R)).image e) ∅ (by
      intro e' he'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he'
      exact he i) (by
      intro e' he'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he'
      exact he i) (by
      intro e₁ he₁ e₂ he₂
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he₁
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 he₂
      by_contra h3
      push Not at h3
      exact (Finset.mem_filter.1 hj).2 (hinj i j h3 ▸ (Finset.mem_filter.1 hi).2))
  obtain ⟨i₀, rfl⟩ := hv
  refine ⟨fun _ ↦ ⟨D.x (0, i₀), hxK _⟩, fun i ↦ ?_⟩
  have hV : ∀ l, Function.update (e i) 0 (D.x (0, i₀)) l ∈ (D.fld K).V l := by
    intro l
    by_cases hl : l = 0
    · subst hl
      rw [Function.update_self]
      exact ⟨i₀, rfl⟩
    · rw [Function.update_of_ne hl]
      exact he i l hl
  have hprod : ∏ l, Function.update (e i) 0 (D.x (0, i₀)) l =
      D.x (0, i₀) * ∏ l, D.x (l.succ, i l) := by
    rw [Fin.prod_univ_succ]
    simp [e]
  have h3 := D.mem_E_iff (by omega) hadm hV
  rw [hprod] at h3
  have h4 : φ.Realize (Sum.elim (fun _ ↦ (⟨D.x (0, i₀), hxK _⟩ : K)) fun p ↦ a p.1 (i p.1) p.2) ↔
      Function.update (e i) 0 (D.x (0, i₀)) ∈ (D.fld K).E := by
    rw [hφ, h3]
    have h5 : ∀ w y : K, (w ≠ 0 ∧ y ^ 2 = ((⟨D.x (0, i₀), hxK _⟩ : K) *
        ∏ l, a l (i l) 0) ^ 5 * w ^ 10 - 1) ↔ ((w : Ω) ≠ 0 ∧ (y : Ω) ^ 2 =
          (D.x (0, i₀) * ∏ l, D.x (l.succ, i l)) ^ 5 * (w : Ω) ^ 10 - 1) := by
      intro w y
      refine and_congr (not_congr Subtype.ext_iff) (Subtype.ext_iff.trans ?_)
      have h6 : ((∏ l, a l (i l) 0 : K) : Ω) = ∏ l, D.x (l.succ, i l) := by
        rw [SubmonoidClass.coe_finsetProd]
      simp only [Subfield.coe_sub, Subfield.coe_mul, SubmonoidClass.coe_pow, Subfield.coe_one, h6]
    constructor
    · rintro ⟨w, y, hwy⟩
      obtain ⟨h6, h7⟩ := (h5 w y).1 hwy
      exact ⟨w, w.2, y, y.2, h6, h7⟩
    · rintro ⟨w, hw, y, hy, h6, h7⟩
      exact ⟨⟨w, hw⟩, ⟨y, hy⟩, (h5 _ _).2 ⟨h6, h7⟩⟩
  rw [h4]
  constructor
  · intro h5
    by_contra hi
    exact h2 _ (Finset.mem_image_of_mem e (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)) h5
  · intro hi
    exact h1 _ (Finset.mem_image_of_mem e (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩))

end Ground

/-- Theorem 1.3 of the paper, from the facts on general type: for every `n ≥ 2` there is a countable
field of characteristic zero whose theory in the language of rings is `n`-dependent, but not
`(n - 1)`-dependent. -/
theorem main_of_facts (G : GeneralTypeFacts) : MainStatement := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨Ω, _, _, _, _, D, ζ, hζ⟩ := exists_ground (m + 1)
  have : Nonempty (Task Ω) := ⟨⟨(0, 0, 0), Fin.elim0, Fin.elim0, Fin.elim0⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (Task Ω)
  let τ : ℕ → Task Ω := fun j ↦ f j.unpair.1
  have hτ : ∀ (t : Task Ω) (m₀ : ℕ), ∃ j, m₀ ≤ j ∧ τ j = t := by
    intro t m₀
    obtain ⟨i, rfl⟩ := hf t
    exact ⟨Nat.pair i m₀, Nat.right_le_pair _ _, by simp [τ]⟩
  have h := D.isModel (G := G) hζ hτ
  have := D.isAlgClosed
  let K := D.union G ζ τ
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  let _ : FirstOrder.Ring.CompatibleRing (D.fld K).K := FirstOrder.Ring.compatibleRingOfRing K
  refine ⟨K, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · exact h.isNDependent hn
  · exact D.not_isNDependent (by omega) (Ground.adm_tower_union (G := G) (τ := τ) hζ 0)

end P0096
