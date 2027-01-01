module

public import Formalized.P0079.Action
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic.LinearCombination

/-!
# P0079: finite patterns in a space with the schemes (D) and (O)

Let `V ⊆ W` be spaces with an alternating form and an action of a group `G`, and assume that `V`
satisfies the schemes (D) and (O). Then every finite pattern with parameters in `V` that is realized
in `W` is realized in `V` (`FormAction.exists_satisfies`). The form of `W` may be degenerate. This
is the main step of the proof that the theory with the axioms (D) and (O) is model complete, and it
is also used in the proof that this theory is simple.

## The proof

* By (D) there is a tuple `x₀` in `V` that satisfies the linear equations that hold for `x`
  (`FormAction.SchemeD.exists_form_eq`). Let `y = x - x₀`.
* By (D) there is a tuple `y₁` in `V` that satisfies the homogeneous equations that hold for `y`,
  and that has the same values as `y` with finitely many given tuples of `V`
  (`FormAction.SchemeD.exists_interpolation`).
* By (O) one can add to a tuple of `V` a tuple that has the pattern of a given tuple of any space
  and that is orthogonal to everything in sight (`FormAction.SchemeO.exists_add`). Add in this way
  the pattern of `y`, and then the pattern of `y₁`, to the tuple `x₀ + y₁`. In the values of the
  form the terms that are quadratic in `y₁` cancel, because the characteristic is `2`, and the terms
  that are quadratic in `y` remain (`FormAction.exists_solution`).
-/

@[expose] public section

open MonoidAlgebra

namespace P0079

namespace FormAction

variable {G₀ : Type} [Group G₀] {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] {F : FormAction G₀ V} {G : FormAction G₀ W} {f : V →ₗ[k] W} {ι κ : Type}
  [Fintype ι] [Fintype κ]

/-- A system of linear equations with constants in `V` that has a solution in `W` has a solution
in `V`. This follows from scheme (D). -/
theorem SchemeD.exists_form_eq (hD : F.SchemeD) (hf : IsEmbedding F G f) (A : ι → κ → k[G₀])
    (a : ι → V) (x : κ → W) (hx : ∀ i, G.form (A i) x = f (a i)) :
    ∃ x₀ : κ → V, ∀ i, F.form (A i) x₀ = a i := by
  refine (hD ι κ A a).resolve_right ?_
  rintro ⟨z, hz, h1⟩
  refine one_ne_zero (α := k) ?_
  calc (1 : k) = ∑ i, G.B (G.form (A i) x) (f (z i)) := by
        rw [← h1]
        exact Finset.sum_congr rfl fun i _ => by rw [hx, hf.map_form]
    _ = ∑ j, G.B (x j) (f (F.form (fun i => bar (A i j)) z)) := by
        rw [sum_B_form]
        simp only [hf.apply_form]
    _ = 0 := by simp only [hz, map_zero, Finset.sum_const_zero]

/-- Interpolation. Let `x` be a solution in `W` of a homogeneous system of linear equations, and
let `z j` be finitely many tuples of `V`. Then there is a solution in `V` for which the form has the
same values with the tuples `z j`. This follows from scheme (D) for the adjoint system. -/
theorem SchemeD.exists_interpolation (hD : F.SchemeD) (hf : IsEmbedding F G f)
    (A : ι → κ → k[G₀]) (x : κ → W) (hx : ∀ i, G.form (A i) x = 0) {J : Type} [Fintype J]
    (z : J → κ → V) :
    ∃ x₁ : κ → V, (∀ i, F.form (A i) x₁ = 0) ∧
      ∀ j, ∑ l, F.B (x₁ l) (z j l) = ∑ l, G.B (x l) (f (z j l)) := by
  classical
  -- the space of all families of values of solutions in `V`
  let P : Submodule k (J → k) :=
    { carrier := {b | ∃ y : κ → V, (∀ i, F.form (A i) y = 0) ∧
        ∀ j, ∑ l, F.B (y l) (z j l) = b j}
      zero_mem' := ⟨0, fun i => F.form_zero _, fun j => by simp⟩
      add_mem' := by
        rintro b c ⟨y, hy, hb⟩ ⟨y', hy', hc⟩
        refine ⟨y + y', fun i => by rw [form_add, hy, hy', add_zero], fun j => ?_⟩
        simp only [Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib, hb, hc]
      smul_mem' := by
        rintro c b ⟨y, hy, hb⟩
        refine ⟨c • y, fun i => by rw [form_smul, hy, smul_zero], fun j => ?_⟩
        simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, ← Finset.smul_sum, hb] }
  by_contra hne
  have hP : (fun j => ∑ l, G.B (x l) (f (z j l))) ∉ P := fun ⟨y, hy, hb⟩ => hne ⟨y, hy, hb⟩
  -- otherwise some functional `φ` vanishes on `P`, but not at the values of `x`; it is given by the
  -- values of the form with a linear combination `w` of the tuples `z j`
  obtain ⟨φ, hφ, hPφ⟩ := Submodule.exists_le_ker_of_notMem hP
  let w : κ → V := fun l => ∑ j, φ (fun i => if j = i then 1 else 0) • z j l
  have hw : ∀ y : κ → W, ∑ l, G.B (y l) (f (w l)) = φ fun j => ∑ l, G.B (y l) (f (z j l)) := by
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ φ]
    simp only [w, map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  rcases hD κ ι (fun l i => bar (A i l)) w with ⟨y, hy⟩ | ⟨y, hy, h1⟩
  · -- `w` is in the image of the adjoint matrix, so it is orthogonal to `x`
    refine hφ ?_
    rw [← hw]
    simp only [← hy, hf.apply_form]
    rw [← sum_B_form]
    simp only [hx, map_zero, LinearMap.zero_apply, Finset.sum_const_zero]
  · -- `y` is a solution in `V` that is not orthogonal to `w`
    have hy' : ∀ i, F.form (A i) y = 0 := fun i => by simpa only [bar_bar] using hy i
    have h2 : φ (fun j => ∑ l, F.B (y l) (z j l)) = 0 := hPφ ⟨y, hy', fun j => rfl⟩
    refine one_ne_zero (α := k) ?_
    rw [← h1, ← h2]
    simp only [← hf.map_form]
    rw [← hw]
    exact Finset.sum_congr rfl fun l _ => G.B_comm _ _

/-- Let `p` be a tuple of `V` and let `y` be a tuple of any space `E` with a form and an action.
By scheme (O) there is a tuple `u` in `V` that has the pattern of `y` and is orthogonal to
everything in sight. For `p' = p + u` the values of the form at finitely many affine expressions are
the sums of the values at `p` and of the values of the linear parts at `y`. -/
theorem SchemeO.exists_add (hO : F.SchemeO) {E : Type} [AddCommGroup E] [Module k E]
    (H : FormAction G₀ E) (y : κ → E) {S : Set (V × (κ → k[G₀]))} (hS : S.Finite) (p : κ → V) :
    ∃ p' : κ → V, (∀ s ∈ S, H.form s.2 y = 0 → F.form s.2 p' = F.form s.2 p) ∧
      ∀ s ∈ S, ∀ t ∈ S, F.B (s.1 + F.form s.2 p') (t.1 + F.form t.2 p') =
        F.B (s.1 + F.form s.2 p) (t.1 + F.form t.2 p) + H.B (H.form s.2 y) (H.form t.2 y) := by
  let π : Pattern G₀ κ :=
    { eqs := (fun s : V × (κ → k[G₀]) => s.2) '' {s ∈ S | H.form s.2 y = 0}
      vals := (fun q : (V × (κ → k[G₀])) × (V × (κ → k[G₀])) =>
        (q.1.2, q.2.2, H.B (H.form q.1.2 y) (H.form q.2.2 y))) '' (S ×ˢ S)
      eqs_finite := (hS.subset (Set.sep_subset _ _)).image _
      vals_finite := (hS.prod hS).image _ }
  have hπ : π.Realizable := by
    refine ⟨E, inferInstance, inferInstance, H, y, ?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact hs.2
    · rintro _ ⟨q, -, rfl⟩
      rfl
  let C : Set V := (fun q : ((V × (κ → k[G₀])) × (V × (κ → k[G₀]))) × κ =>
    F.op (bar (q.1.1.2 q.2)) (q.1.2.1 + F.form q.1.2.2 p)) '' ((S ×ˢ S) ×ˢ Set.univ)
  obtain ⟨u, ⟨hu0, huv⟩, hu⟩ := hO κ π hπ C (((hS.prod hS).prod Set.finite_univ).image _)
  have key : ∀ s ∈ S, ∀ t ∈ S, F.B (F.form s.2 u) (t.1 + F.form t.2 p) = 0 := by
    intro s hs t ht
    rw [B_form_left]
    exact Finset.sum_eq_zero fun j _ =>
      hu _ ⟨((s, t), j), ⟨⟨hs, ht⟩, Set.mem_univ j⟩, rfl⟩ j
  refine ⟨p + u, fun s hs hy => ?_, fun s hs t ht => ?_⟩
  · rw [form_add, hu0 _ ⟨s, ⟨hs, hy⟩, rfl⟩, add_zero]
  · have h := huv _ ⟨(s, t), ⟨hs, ht⟩, rfl⟩
    dsimp only at h
    rw [form_add, form_add, ← add_assoc, ← add_assoc, B_add_add, h, key s hs t ht,
      F.B_comm _ (F.form t.2 u), key t ht s hs, add_zero, zero_add]

/-- Let `V ⊆ W`, where `V` satisfies the schemes (D) and (O). Let `x` be a finite tuple of `W`, and
let `S` be a finite set of affine expressions `c + ℓ(X)` with constants `c` in `V`; the pair
`(c, ℓ)` stands for this expression. Then there is a tuple `x'` in `V` such that the expressions of
`S` that vanish at `x` vanish at `x'`, and the values of the form at any two expressions of `S` are
the same at `x'` as at `x`. -/
theorem exists_solution (hf : IsEmbedding F G f) (hD : F.SchemeD) (hO : F.SchemeO)
    (x : κ → W) {S : Set (V × (κ → k[G₀]))} (hS : S.Finite) :
    ∃ x' : κ → V, (∀ s ∈ S, f s.1 + G.form s.2 x = 0 → s.1 + F.form s.2 x' = 0) ∧
      ∀ s ∈ S, ∀ t ∈ S, F.B (s.1 + F.form s.2 x') (t.1 + F.form t.2 x') =
        G.B (f s.1 + G.form s.2 x) (f t.1 + G.form t.2 x) := by
  have : Finite S := hS
  have := Fintype.ofFinite S
  have : Finite {s : V × (κ → k[G₀]) // s ∈ S ∧ f s.1 + G.form s.2 x = 0} :=
    (hS.subset fun s hs => hs.1 : {s | s ∈ S ∧ f s.1 + G.form s.2 x = 0}.Finite)
  have := Fintype.ofFinite {s : V × (κ → k[G₀]) // s ∈ S ∧ f s.1 + G.form s.2 x = 0}
  -- a solution `x₀` in `V` of the equations that hold for `x`
  obtain ⟨x₀, hx₀⟩ := hD.exists_form_eq hf
    (fun i : {s : V × (κ → k[G₀]) // s ∈ S ∧ f s.1 + G.form s.2 x = 0} => i.1.2) (fun i => i.1.1) x
    fun i => by rw [← sub_eq_zero, ZModModule.sub_eq_add, add_comm, i.2.2]
  -- the values `e` of the expressions at `x₀`, and the difference `y` of `x` and `x₀`
  obtain ⟨e, he⟩ : ∃ e : V × (κ → k[G₀]) → V, ∀ s, e s = s.1 + F.form s.2 x₀ := ⟨_, fun _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : κ → W, ∀ s, f s.1 + G.form s.2 x = f (e s) + G.form s.2 y := by
    refine ⟨x - fun j => f (x₀ j), fun s => ?_⟩
    rw [he, form_sub, map_add, hf.apply_form]
    abel
  have he0 : ∀ s ∈ S, f s.1 + G.form s.2 x = 0 → e s = 0 := fun s hs h => by
    rw [he, hx₀ ⟨s, hs, h⟩, ZModModule.add_self]
  have hy0 : ∀ s ∈ S, f s.1 + G.form s.2 x = 0 → G.form s.2 y = 0 := fun s hs h => by
    rw [← h, hy, he0 s hs h, map_zero, zero_add]
  -- a solution `y₁` in `V` of the homogeneous equations that hold for `y`; its linear expressions
  -- have the same values as those of `y` with the vectors `e t`
  obtain ⟨y₁, hy₁, hz⟩ := hD.exists_interpolation hf
    (fun i : {s : V × (κ → k[G₀]) // s ∈ S ∧ f s.1 + G.form s.2 x = 0} => i.1.2) y
    (fun i => hy0 _ i.2.1 i.2.2) (fun (q : S × S) l => F.op (bar (q.1.1.2 l)) (e q.2.1))
  have hz' : ∀ s ∈ S, ∀ t ∈ S, F.B (F.form s.2 y₁) (e t) = G.B (G.form s.2 y) (f (e t)) := by
    intro s hs t ht
    rw [B_form_left, B_form_left]
    simpa only [hf.apply_op] using hz (⟨s, hs⟩, ⟨t, ht⟩)
  -- add the pattern of `y` and the pattern of `y₁` to `x₀ + y₁`
  obtain ⟨p, hp, hpB⟩ := hO.exists_add G y hS (x₀ + y₁)
  obtain ⟨x', hx', hxB⟩ := hO.exists_add F y₁ hS p
  refine ⟨x', fun s hs h => ?_, fun s hs t ht => ?_⟩
  · have h1 : F.form s.2 y₁ = 0 := hy₁ ⟨s, hs, h⟩
    rw [hx' s hs h1, hp s hs (hy0 s hs h), form_add, h1, add_zero, ← he, he0 s hs h]
  · rw [hxB s hs t ht, hpB s hs t ht, hy, hy, form_add, form_add, ← add_assoc, ← add_assoc,
      ← he, ← he, B_add_add, B_add_add, hz' s hs t ht, F.B_comm _ (F.form t.2 y₁),
      hz' t ht s hs, G.B_comm (f (e s)) (G.form t.2 y), hf.map_form]
    linear_combination CharTwo.add_self_eq_zero (F.B (F.form s.2 y₁) (F.form t.2 y₁))

/-- Let `V ⊆ W`, where `V` satisfies the schemes (D) and (O). A finite pattern with parameters `b`
in `V` that is realized in `W` is realized in `V`. The form of `W` may be degenerate. -/
theorem exists_satisfies (hf : IsEmbedding F G f) (hD : F.SchemeD) (hO : F.SchemeO)
    (π : Pattern G₀ (ι ⊕ κ)) (b : ι → V) (x : κ → W)
    (h : G.Satisfies π (Sum.elim (fun i => f (b i)) x)) :
    ∃ x' : κ → V, F.Satisfies π (Sum.elim b x') := by
  -- a linear expression in all unknowns as an affine expression with constants in `V`
  let aff : (ι ⊕ κ → k[G₀]) → V × (κ → k[G₀]) := fun ℓ =>
    (F.form (fun i => ℓ (Sum.inl i)) b, fun j => ℓ (Sum.inr j))
  obtain ⟨x', h0, hB⟩ := exists_solution hf hD hO x (S := aff '' π.eqs ∪
    ((fun c => aff c.1) '' π.vals ∪ (fun c => aff c.2.1) '' π.vals))
    ((π.eqs_finite.image _).union ((π.vals_finite.image _).union (π.vals_finite.image _)))
  have hF : ∀ ℓ, (aff ℓ).1 + F.form (aff ℓ).2 x' = F.form ℓ (Sum.elim b x') := fun ℓ =>
    (F.form_sum ℓ (Sum.elim b x')).symm
  have hG : ∀ ℓ, f (aff ℓ).1 + G.form (aff ℓ).2 x = G.form ℓ (Sum.elim (fun i => f (b i)) x) :=
    fun ℓ => by
      rw [form_sum, hf.apply_form]
      rfl
  refine ⟨x', fun ℓ hℓ => ?_, fun c hc => ?_⟩
  · rw [← hF]
    exact h0 _ (Or.inl ⟨ℓ, hℓ, rfl⟩) (by rw [hG, h.1 ℓ hℓ])
  · rw [← hF, ← hF, hB _ (Or.inr (Or.inl ⟨c, hc, rfl⟩)) _ (Or.inr (Or.inr ⟨c, hc, rfl⟩)), hG, hG,
      h.2 c hc]

end FormAction

end P0079
