module

public import Formalized.Common.ValuedFieldEmbedding
public import Formalized.P0071.Relation
import Formalized.Common.Interpretation
import Formalized.Common.ValuedFieldBalls

/-!
# The group of Simonetta is C-minimal

Let `V` be a nontrivial valuation ring of an algebraically closed field `K` of characteristic `p`,
and let `t ∈ V`. We show that the group of Simonetta on the set `V / t²V` with its C-relation is
C-minimal (`P0071.SimonettaGroup.isCMinimal`).

*Proof.* The group is interpretable in the valued field `K` with the parameter `t`, so every formula
`φ(x; b)` of the language of groups with a C-relation is given by a formula `θ(x; b, t)` of the
language of valued fields (`P0071.SimonettaGroup.exists_translation`). By quantifier elimination the
truth of `θ(x; b, t)` depends only on the question in which of finitely many balls of `K` the
element `x` lies, and the number of these balls does not depend on `b`
(`ValuationSubring.exists_forall_realize_iff`). We may omit the balls with a centre outside of `V`
or with a radius larger than `1`, because they contain all elements of `V` or none. If the radius of
a ball is larger than `v (t²)`, then the ball is given by an instance of the C-relation. The other
balls lie in one class modulo `t²V`, and we replace them by this class. So for every formula
`φ(x; y)` there is a number of instances of the C-relation that decide, for suitable parameters,
about the truth of `φ(x; b)`, for every `b`. By the criterion
`FirstOrder.Language.isCMinimal_of_forall_exists` the group is C-minimal.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Structure TauCeti

universe u w

namespace P0071.SimonettaGroup

variable {K : Type u} [Field K] {V : ValuationSubring K} {t : V} {p : ℕ} [Fact p.Prime] [CharP K p]

/-! ### The interpretation in the valued field -/

omit [Fact p.Prime] [CharP K p] in
theorem one_eq_of : (1 : SimonettaGroup V t p) = of t p 0 :=
  SimonettaGroup.ext (map_zero _).symm

omit [Fact p.Prime] [CharP K p] in
theorem of_mul_of (x y : V) : of t p x * of t p y = of t p (x + y + t * x ^ p * y) :=
  SimonettaGroup.ext (by simp [of, val_mul])

omit [Fact p.Prime] [CharP K p] in
theorem inv_of (x : V) : (of t p x)⁻¹ = of t p (-x + t * x ^ p * x) :=
  SimonettaGroup.ext (by simp [of, val_inv])

/-- **Translation of formulas.** For every formula `φ` of the language of groups with a C-relation
there is a formula `θ` of the language of valued fields with one more variable such that `θ` is true
for elements `x a` of `V` and for `t` if and only if `φ` is true for the classes of the `x a` in the
group of Simonetta. -/
theorem exists_translation {α : Type} (φ : cGroup.Formula α) : ∃ θ : valLang.Formula (α ⊕ Unit),
    ∀ x : α → V, V.Realize θ (Sum.elim (fun a => (x a : K)) fun _ => (t : K)) ↔
      φ.Realize fun a => of t p (x a) := by
  classical
  let := V.valStructure
  let c : Unit → Unit → K := fun _ _ => t
  -- the definable conditions that we need
  have poly {α : Type} (P Q : MvPolynomial (α ⊕ Unit) ℤ) : valLang.UniformlyDefinableOver c
      fun (_ : Unit) (x : α → K) =>
        V.valuation (MvPolynomial.aeval (Sum.elim x fun _ => (t : K)) P) ≤
          V.valuation (MvPolynomial.aeval (Sum.elim x fun _ => (t : K)) Q) := by
    obtain ⟨θ, -, hθ⟩ := ValuationSubring.exists_isQF_realize_iff_valuation_le P Q
    exact ⟨θ, fun _ x => hθ K V _⟩
  have dom {α : Type} (a : α) : valLang.UniformlyDefinableOver c
      fun (_ : Unit) (x : α → K) => x a ∈ V :=
    (poly (.X (.inl a)) 1).congr fun _ x => by simp
  let proj (x : Unit → K) : SimonettaGroup V t p := if h : x () ∈ V then of t p ⟨x (), h⟩ else 1
  have hproj {x : Unit → K} (h : x () ∈ V) : proj x = of t p ⟨x (), h⟩ := dite_eq_left h
  let D : UniformInterpretation valLang cGroup c (fun _ : Unit => SimonettaGroup V t p) Unit :=
    { domain := fun _ => {x | x () ∈ V}
      proj := fun _ => proj
      surjOn := fun _ y _ => by
        obtain ⟨x, rfl⟩ := of_surjective y
        exact ⟨fun _ => x, x.2, hproj (x := fun _ => (x : K)) x.2⟩
      definable_domain := dom ()
      definable_eq := by
        refine (((dom (.inl ())).and (dom (.inr ()))).and
          (poly (.X (.inl (.inl ())) - .X (.inl (.inr ()))) (.X (.inr ()) ^ 2))).congr
          fun _ x => and_congr_right fun h => ?_
        rw [hproj h.1, hproj h.2, of_eq_of_iff]
        simp
      definable_fun := fun {n} f => by
        cases f with
        | one =>
          refine (((UniformlyDefinableOver.forall_finite fun j => dom (.inl (j, ()))).and
            (dom (.inr ()))).and (poly (0 - .X (.inl (.inr ()))) (.X (.inr ()) ^ 2))).congr
            fun _ x => and_congr_right fun h => ?_
          rw [funMap_one, hproj h.2, one_eq_of, of_eq_of_iff]
          simp
        | inv =>
          refine (((UniformlyDefinableOver.forall_finite fun j => dom (.inl (j, ()))).and
            (dom (.inr ()))).and (poly (-.X (.inl (.inl (0, ()))) +
              .X (.inr ()) * .X (.inl (.inl (0, ()))) ^ p * .X (.inl (.inl (0, ()))) -
                .X (.inl (.inr ()))) (.X (.inr ()) ^ 2))).congr
            fun _ x => and_congr_right fun h => ?_
          rw [funMap_inv, hproj (x := fun k => x (.inl (0, k))) (h.1 0), hproj h.2, inv_of,
            of_eq_of_iff]
          simp
        | mul =>
          refine (((UniformlyDefinableOver.forall_finite fun j => dom (.inl (j, ()))).and
            (dom (.inr ()))).and (poly (.X (.inl (.inl (0, ()))) + .X (.inl (.inl (1, ()))) +
              .X (.inr ()) * .X (.inl (.inl (0, ()))) ^ p * .X (.inl (.inl (1, ()))) -
                .X (.inl (.inr ()))) (.X (.inr ()) ^ 2))).congr
            fun _ x => and_congr_right fun h => ?_
          rw [funMap_mul, hproj (x := fun k => x (.inl (0, k))) (h.1 0),
            hproj (x := fun k => x (.inl (1, k))) (h.1 1), hproj h.2, of_mul_of, of_eq_of_iff]
          simp
      definable_rel := fun {n} R => by
        cases R
        refine ((UniformlyDefinableOver.forall_finite fun j => dom (j, ())).and
          ((poly (.X (.inl (0, ())) - .X (.inl (1, ())))
            (.X (.inl (1, ())) - .X (.inl (2, ())))).not.and
            (poly (.X (.inl (0, ())) - .X (.inl (1, ()))) (.X (.inr ()) ^ 2)).not)).congr
          fun _ x => and_congr_right fun h => ?_
        rw [relMap_rel, hproj (x := fun k => x (0, k)) (h 0),
          hproj (x := fun k => x (1, k)) (h 1), hproj (x := fun k => x (2, k)) (h 2), cRel_of,
          not_le, not_le]
        simp }
  obtain ⟨θ, hθ⟩ := D.exists_formula φ
  refine ⟨θ.relabel (Sum.map Prod.fst id), fun x => ?_⟩
  refine (Formula.realize_relabel.trans (Iff.trans (iff_of_eq (congrArg θ.Realize ?_))
    (hθ () (fun a _ => (x a : K)) fun a => (x a).2))).trans
    (iff_of_eq (congrArg φ.Realize (funext fun a => hproj (x := fun _ => (x a : K)) (x a).2)))
  rw [Sum.elim_comp_map]
  rfl

/-! ### From balls to instances of the C-relation -/

omit [Fact p.Prime] [CharP K p] in
/-- Let `r` and `s` be elements of `V`. The instances of the C-relation with the parameters `r` and
`r + s` compare the value of `x - r` with the value of `s`, if one of them is larger than the value
of `t²`. -/
theorem cRel_of_add {x r s : V} :
    (cRel (of t p x) (of t p r) (of t p (r + s)) ↔
      V.valuation (s : K) < V.valuation ((x : K) - r) ∧
        V.valuation (t : K) ^ 2 < V.valuation ((x : K) - r)) ∧
    (cRel (of t p (r + s)) (of t p x) (of t p r) ↔
      V.valuation ((x : K) - r) < V.valuation (s : K) ∧
        V.valuation (t : K) ^ 2 < V.valuation (s : K)) := by
  constructor
  · rw [cRel_of, V.valuation.map_sub_swap (r : K)]
    simp
  · have h₁ : ((r + s : V) : K) - x = s - (x - r) := by push_cast; ring
    rw [cRel_of, h₁, V.valuation_lt_valuation_sub_iff]
    exact and_congr_right fun h => by rw [V.valuation.map_sub_eq_of_lt_left h]

/-- **The group of Simonetta is C-minimal.** Let `V` be a nontrivial valuation ring of an
algebraically closed field of characteristic `p`, and let `t ∈ V`. -/
theorem isCMinimal [IsAlgClosed K] (hV : V ≠ ⊤) :
    IsCMinimal.{0, 0, u, w} cFormula (SimonettaGroup V t p) := by
  classical
  refine isCMinimal_of_forall_exists fun n φ => ?_
  obtain ⟨θ, hθ⟩ := exists_translation (V := V) (t := t) (p := p) φ
  -- the variables are `x`, and the parameters are `b` and `t`
  let e : (Fin 1 ⊕ Fin n) ⊕ Unit → Fin 1 ⊕ (Fin n ⊕ Unit) :=
    Sum.elim (Sum.elim .inl (.inr ∘ .inl)) (.inr ∘ .inr)
  obtain ⟨J, hJ, h⟩ := ValuationSubring.exists_forall_realize_iff (θ.relabel e)
  refine ⟨J, hJ, fun b => ?_⟩
  choose b' hb' using fun i => of_surjective (b i)
  obtain ⟨r, s, hrs⟩ := h K V hV (Sum.elim (fun i => (b' i : K)) fun _ => (t : K))
  have key (x y : V) (hxy : ∀ j, V.SameBalls (x : K) y (r j) (s j)) :
      of t p x ∈ φ.unarySet b ↔ of t p y ∈ φ.unarySet b := by
    have h₁ (x : V) : of t p x ∈ φ.unarySet b ↔ V.Realize (θ.relabel e)
        (Sum.elim ![(x : K)] (Sum.elim (fun i => (b' i : K)) fun _ => (t : K))) := by
      let := V.valStructure
      have h₂ := hθ (Sum.elim ![x] b')
      have h₃ : (fun a => of t p (Sum.elim ![x] b' a)) = Sum.elim ![of t p x] b := by
        funext a
        rcases a with a | a
        · rw [Subsingleton.elim a 0]
          rfl
        · exact hb' a
      rw [h₃] at h₂
      refine h₂.symm.trans (Iff.trans (iff_of_eq (congrArg (V.Realize θ) ?_))
        Formula.realize_relabel.symm)
      funext a
      rcases a with (a | a) | a
      · rw [Subsingleton.elim a 0]
        rfl
      · rfl
      · rfl
    rw [h₁, h₁]
    exact hrs x y hxy
  let a (j : J) : SimonettaGroup V t p := if h : r j ∈ V then of t p ⟨r j, h⟩ else 1
  let a' (j : J) : SimonettaGroup V t p :=
    if h : r j ∈ V ∧ s j ∈ V then of t p (⟨r j, h.1⟩ + ⟨s j, h.2⟩) else 1
  refine ⟨a, a', fun x y hxy => ?_⟩
  obtain ⟨x, rfl⟩ := of_surjective x
  obtain ⟨y, rfl⟩ := of_surjective y
  by_cases hne : of t p x = of t p y
  · rw [hne]
  refine key x y fun j => ?_
  by_cases hr : r j ∈ V
  swap
  · -- the centre of the ball lies outside of `V`
    have h₁ (x : V) : V.valuation ((x : K) - r j) = V.valuation (r j) :=
      V.valuation.map_sub_eq_of_lt_right ((V.valuation_le_one x).trans_lt
        (not_le.1 fun h => hr ((V.valuation_le_one_iff _).1 h)))
    exact ⟨by rw [h₁, h₁], by rw [h₁, h₁]⟩
  by_cases hs : s j ∈ V
  swap
  · -- the radius of the ball is larger than `1`
    have h₁ (x : V) : V.valuation ((x : K) - r j) < V.valuation (s j) :=
      (V.valuation_le_one (x - ⟨r j, hr⟩)).trans_lt
        (not_le.1 fun h => hs ((V.valuation_le_one_iff _).1 h))
    exact ⟨iff_of_true (h₁ x).le (h₁ y).le, iff_of_true (h₁ x) (h₁ y)⟩
  -- now the ball is given by two elements of `V`
  have ha : a j = of t p ⟨r j, hr⟩ := dite_eq_left hr
  have ha' : a' j = of t p (⟨r j, hr⟩ + ⟨s j, hs⟩) := dite_eq_left ⟨hr, hs⟩
  have hj := hxy j
  rw [ha, ha'] at hj
  have hj₁ := (cRel_of_add (p := p) (t := t)).1.symm.trans (hj.1.trans cRel_of_add.1)
  have hj₂ := (cRel_of_add (p := p) (t := t)).2.symm.trans (hj.2.trans cRel_of_add.2)
  rcases lt_or_ge (V.valuation (t : K) ^ 2) (V.valuation (s j)) with h | h
  · -- a ball with a large radius
    have h₁ : V.valuation (s j) < V.valuation ((x : K) - r j) ↔
        V.valuation (s j) < V.valuation ((y : K) - r j) :=
      ⟨fun h' => (hj₁.1 ⟨h', h.trans h'⟩).1, fun h' => (hj₁.2 ⟨h', h.trans h'⟩).1⟩
    exact ⟨by simpa only [not_lt] using not_congr h₁,
      fun h' => (hj₂.1 ⟨h', h⟩).1, fun h' => (hj₂.2 ⟨h', h⟩).1⟩
  · -- a ball that is contained in one class
    rcases lt_or_ge (V.valuation (t : K) ^ 2) (V.valuation ((x : K) - r j)) with hx | hx
    · have hx' := h.trans_lt hx
      have hy' := h.trans_lt (hj₁.1 ⟨hx', hx⟩).2
      exact ⟨iff_of_false hx'.not_ge hy'.not_ge, iff_of_false hx'.not_gt hy'.not_gt⟩
    · have hy : V.valuation ((y : K) - r j) ≤ V.valuation (t : K) ^ 2 :=
        not_lt.1 fun hy => hx.not_gt (hj₁.2 ⟨h.trans_lt hy, hy⟩).2
      have hx₁ : of t p x = of t p ⟨r j, hr⟩ := of_eq_of_iff.2 hx
      exact (hne (hx₁.trans (of_eq_of_iff.2 hy).symm)).elim

end P0071.SimonettaGroup
