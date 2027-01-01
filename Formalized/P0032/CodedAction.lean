module

public import Formalized.P0032.Stage
public import Formalized.Common.MarkedModels

/-!
# P0032: actions that are coded by one predicate

A predicate `T` on a model of Peano arithmetic codes a sequence of functions: the pair
`⟪⟪m, t⟫, t'⟫` belongs to `T` if the function with the number `m` maps `t` to `t'` (`P0032.app`). We
use this for the generators of the groups `Γᵢ` and their inverses, that is, for the letters of
`Formalized.P0032.Stage`.

In Step 3 of the proof of Proposition 5.3 the paper describes each of the two new actions by a
recursive set of sentences. Here we write these sentences for one of the actions as one property
`P0032.IsCodedExtension` of the predicate `T` and of some elements, one of which is a number `ν`.
The infinitely many sentences for all words `w` become a statement about all `w < ν`.

* `P0032.expressible_isCodedExtension`: one formula expresses this property in all models of Peano
  arithmetic.
* `P0032.IsCodedAction.exists_action`: if `ν` is nonstandard, then `T` codes an action of the group
  `Dₙ₊₁` by automorphisms.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0032

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Classical in
/-- The value at `t` of the function with the number `m` that is coded by `T`, and `0` if there is
no value or more than one. -/
noncomputable def app (T : M → Prop) (m t : M) : M :=
  if h : ∃! t', T ⟪⟪m, t⟫, t'⟫ then h.choose else 0

theorem app_eq {T : M → Prop} {m t y : M} (h : ∀ t', T ⟪⟪m, t⟫, t'⟫ ↔ t' = y) :
    app T m t = y := by
  have h₁ : ∃! t', T ⟪⟪m, t⟫, t'⟫ := ⟨y, (h y).mpr rfl, fun t' ht' ↦ (h t').mp ht'⟩
  rw [app, dite_eq_left h₁]
  exact (h _).mp h₁.choose_spec.1

theorem eq_app_iff {T : M → Prop} {m t y : M} : y = app T m t ↔
    (T ⟪⟪m, t⟫, y⟫ ∧ ∀ t', T ⟪⟪m, t⟫, t'⟫ → t' = y) ∨
      (¬∃ y, T ⟪⟪m, t⟫, y⟫ ∧ ∀ t', T ⟪⟪m, t⟫, t'⟫ → t' = y) ∧ y = 0 := by
  by_cases h : ∃! t', T ⟪⟪m, t⟫, t'⟫
  · rw [app, dite_eq_left h]
    obtain ⟨h₁, h₂⟩ := h.choose_spec
    constructor
    · rintro rfl
      exact .inl ⟨h₁, h₂⟩
    · rintro (⟨h₃, -⟩ | ⟨h₃, -⟩)
      · exact h₂ _ h₃
      · exact absurd h h₃
  · rw [app, dite_eq_right h]
    constructor
    · exact fun h₁ ↦ .inr ⟨h, h₁⟩
    · rintro (h₁ | h₁)
      · exact absurd ⟨y, h₁⟩ h
      · exact h₁.2

@[definable_rule]
protected theorem ExpressibleFun.app {n : ℕ} (i : Fin 3)
    {f g : ∀ K : MarkedModel, (Fin n → K) → K} (hf : ExpressibleFun f) (hg : ExpressibleFun g) :
    ExpressibleFun fun K v ↦ app (K.mark i) (f K v) (g K v) := by
  refine .app₂ (s := fun K x y ↦ P0032.app (K.mark i) x y) hf hg (.congr (R := fun K w ↦
    (K.mark i ⟪⟪w 1, w 2⟫, w 0⟫ ∧ ∀ t', K.mark i ⟪⟪w 1, w 2⟫, t'⟫ → t' = w 0) ∨
      (¬∃ y, K.mark i ⟪⟪w 1, w 2⟫, y⟫ ∧ ∀ t', K.mark i ⟪⟪w 1, w 2⟫, t'⟫ → t' = y) ∧ w 0 = 0) ?_
        fun K w ↦ eq_app_iff.symm)
  show_definable

/-! ### Actions that are coded up to a number -/

/-- The number of a generator, for `b = true`, or of its inverse. -/
def num (i : ℕ) (g : Gen i) (b : Bool) : ℕ := Encodable.encode ((⟨i, g⟩, b) : Letter)

/-- The function that belongs to the element `Zₖ = z₀ z₁ ⋯ zₖ₋₁`. -/
noncomputable def appCentre (T : M → Prop) : ℕ → M → M
  | 0, t => t
  | k + 1, t => appCentre T k (app T (num k .z true : ℕ) t)

/-- The predicate `T` codes, for all numbers of letters below `ν`, an action of the group `Dₙ₊₁` by
automorphisms. These are the sentences (S1) in the proof of Proposition 5.3 of the paper. -/
structure IsCodedAction (T : M → Prop) (n : ℕ) (ν : M) : Prop where
  inv (i : Fin (n + 1)) (g : Gen i) (b : Bool) (t : M) :
    app T (num i g b : ℕ) (app T (num i g !b : ℕ) t) = t
  add (i : Fin (n + 1)) (g : Gen i) (s t : M) : app T (num i g true : ℕ) (s + t) =
    app T (num i g true : ℕ) s + app T (num i g true : ℕ) t
  mul (i : Fin (n + 1)) (g : Gen i) (s t : M) : app T (num i g true : ℕ) (s * t) =
    app T (num i g true : ℕ) s * app T (num i g true : ℕ) t
  p_mul_q (i : Fin (n + 1)) (s : Fin i → Bool) (t : M) :
    app T (num i (.p s) true : ℕ) (app T (num i (.q s) true : ℕ) t) =
      app T (num i (.q s) true : ℕ) (app T (num i (.p s) true : ℕ) (app T (num i .z true : ℕ) t))
  commute_p_q (i : Fin (n + 1)) (s : {s : (Fin i → Bool) × (Fin i → Bool) // s.1 ≠ s.2}) (t : M) :
    app T (num i (.p s.1.1) true : ℕ) (app T (num i (.q s.1.2) true : ℕ) t) =
      app T (num i (.q s.1.2) true : ℕ) (app T (num i (.p s.1.1) true : ℕ) t)
  commute_z (i : Fin (n + 1)) (g : Gen i) (t : M) :
    app T (num i .z true : ℕ) (app T (num i g true : ℕ) t) =
      app T (num i g true : ℕ) (app T (num i .z true : ℕ) t)
  commute (i : {i : Fin (n + 1) × Fin (n + 1) // i.1 ≠ i.2}) (g : Gen i.1.1) (h : Gen i.1.2)
    (t : M) : app T (num i.1.1 g true : ℕ) (app T (num i.1.2 h true : ℕ) t) =
      app T (num i.1.2 h true : ℕ) (app T (num i.1.1 g true : ℕ) t)
  trivial (m : M) : m < ν → (∀ (i : Fin (n + 1)) (g : Gen i) (b : Bool), m ≠ (num i g b : ℕ)) →
    ∀ t, app T m t = t

/-- The sentences for one of the two actions in the proof of Proposition 5.3 of the paper: the
predicate `T` codes an action of `Dₙ₊₁` (S1). On the entries `(c)_w` for `w < ν` it is the action
`A` or `B` of the old stage, whose orbit is coded by `c` (S2). The group `Γᵢ` fixes all elements up
to `dᵢ` for `i < n` (S3), and the new group `Γₙ` fixes all elements up to `ν` (S5). Finally, `Zₙ₊₁`
maps `x` to `v` (S4). -/
structure IsCodedExtension (A : Bool) (T : M → Prop) (n : ℕ) (v ν c x : M) (d : Fin n → M) : Prop
    extends IsCodedAction T n ν where
  old (m w : M) : m < ν → w < ν → ⟪⟪(A.toNat : M), m⟫, w⟫ + 1 < ν →
    app T m (znth c w) = znth c (⟪⟪(A.toNat : M), m⟫, w⟫ + 1)
  fixes (i : Fin n) (g : Gen i) (t : M) : t ≤ d i → app T (num i g true : ℕ) t = t
  fixes_new (g : Gen n) (t : M) : t ≤ ν → app T (num n g true : ℕ) t = t
  meet : appCentre T (n + 1) x = v

@[definable_rule]
protected theorem ExpressibleFun.appCentre {n : ℕ} (i : Fin 3) (k : ℕ)
    {f : ∀ K : MarkedModel, (Fin n → K) → K} (hf : ExpressibleFun f) :
    ExpressibleFun fun K v ↦ appCentre (K.mark i) k (f K v) := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih =>
    exact ih (f := fun K v ↦ app (K.mark i) (num k .z true : ℕ) (f K v))
      (by show_definable [hf])

/-- **The formula for one action.** The property `IsCodedExtension` is expressed by one formula in
all models of Peano arithmetic. -/
theorem expressible_isCodedExtension (A : Bool) (i : Fin 3) (n : ℕ) :
    Expressible fun K (w : Fin (n + 4) → K) ↦ IsCodedExtension A (K.mark i) n (w 0) (w 1) (w 2)
      (w 3) fun j ↦ w j.succ.succ.succ.succ := by
  have h : Expressible fun K (w : Fin (n + 4) → K) ↦ IsCodedAction (K.mark i) n (w 1) := by
    refine .congr (R := fun K w ↦
      (∀ (i' : Fin (n + 1)) (g : Gen i') (b : Bool) (t : K),
        app (K.mark i) (num i' g b : ℕ) (app (K.mark i) (num i' g !b : ℕ) t) = t) ∧
      (∀ (i' : Fin (n + 1)) (g : Gen i') (s t : K),
        app (K.mark i) (num i' g true : ℕ) (s + t) =
          app (K.mark i) (num i' g true : ℕ) s + app (K.mark i) (num i' g true : ℕ) t) ∧
      (∀ (i' : Fin (n + 1)) (g : Gen i') (s t : K),
        app (K.mark i) (num i' g true : ℕ) (s * t) =
          app (K.mark i) (num i' g true : ℕ) s * app (K.mark i) (num i' g true : ℕ) t) ∧
      (∀ (i' : Fin (n + 1)) (s : Fin i' → Bool) (t : K),
        app (K.mark i) (num i' (.p s) true : ℕ) (app (K.mark i) (num i' (.q s) true : ℕ) t) =
          app (K.mark i) (num i' (.q s) true : ℕ) (app (K.mark i) (num i' (.p s) true : ℕ)
            (app (K.mark i) (num i' .z true : ℕ) t))) ∧
      (∀ (i' : Fin (n + 1)) (s : {s : (Fin i' → Bool) × (Fin i' → Bool) // s.1 ≠ s.2}) (t : K),
        app (K.mark i) (num i' (.p s.1.1) true : ℕ)
            (app (K.mark i) (num i' (.q s.1.2) true : ℕ) t) =
          app (K.mark i) (num i' (.q s.1.2) true : ℕ)
            (app (K.mark i) (num i' (.p s.1.1) true : ℕ) t)) ∧
      (∀ (i' : Fin (n + 1)) (g : Gen i') (t : K),
        app (K.mark i) (num i' .z true : ℕ) (app (K.mark i) (num i' g true : ℕ) t) =
          app (K.mark i) (num i' g true : ℕ) (app (K.mark i) (num i' .z true : ℕ) t)) ∧
      (∀ (i' : {i : Fin (n + 1) × Fin (n + 1) // i.1 ≠ i.2}) (g : Gen i'.1.1) (h : Gen i'.1.2)
        (t : K), app (K.mark i) (num i'.1.1 g true : ℕ)
            (app (K.mark i) (num i'.1.2 h true : ℕ) t) =
          app (K.mark i) (num i'.1.2 h true : ℕ) (app (K.mark i) (num i'.1.1 g true : ℕ) t)) ∧
      ∀ m : K, m < w 1 →
        (∀ (i' : Fin (n + 1)) (g : Gen i') (b : Bool), m ≠ (num i' g b : ℕ)) →
          ∀ t, app (K.mark i) m t = t) ?_ fun K w ↦
        ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩,
          fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩⟩
    show_definable [Expressible.forall_finite]
  refine .congr (R := fun K w ↦ IsCodedAction (K.mark i) n (w 1) ∧
    (∀ m a : K, m < w 1 → a < w 1 → ⟪⟪(A.toNat : K), m⟫, a⟫ + 1 < w 1 →
      app (K.mark i) m (znth (w 2) a) = znth (w 2) (⟪⟪(A.toNat : K), m⟫, a⟫ + 1)) ∧
    (∀ (i' : Fin n) (g : Gen i') (t : K), t ≤ w i'.succ.succ.succ.succ →
      app (K.mark i) (num i' g true : ℕ) t = t) ∧
    (∀ (g : Gen n) (t : K), t ≤ w 1 → app (K.mark i) (num n g true : ℕ) t = t) ∧
    appCentre (K.mark i) (n + 1) (w 3) = w 0) ?_ fun K w ↦
      ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩,
        fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩
  show_definable [h, Expressible.forall_finite]

/-! ### From the predicate to the automorphisms -/

theorem letterVal_true {G : Type*} [Group G] (f : ∀ i, Gen i → G) (i : ℕ) (g : Gen i) :
    letterNum f (num i g true) = f i g := letterNum_encode f _

theorem letterVal_false {G : Type*} [Group G] (f : ∀ i, Gen i → G) (i : ℕ) (g : Gen i) :
    letterNum f (num i g false) = (f i g)⁻¹ := letterNum_encode f _

theorem num_eq_num_iff {i i' : ℕ} {g : Gen i} {g' : Gen i'} {b b' : Bool} :
    num i g b = num i' g' b' → i = i' := fun h ↦ by
  have h₁ : ((⟨i, g⟩, b) : Letter) = (⟨i', g'⟩, b') := Encodable.encode_injective h
  exact congrArg (fun l : Letter ↦ l.1.1) h₁

/-- A predicate that codes an action up to a nonstandard number gives automorphisms that satisfy the
relations. -/
theorem IsCodedAction.exists_action {T : M → Prop} {n : ℕ} {ν : M} (h : IsCodedAction T n ν)
    (hν : IsNonstandardElement ν) : ∃ f : ∀ i, Gen i → aut M, IsHeisenberg f ∧
      (∀ i, n < i → ∀ g, f i g = 1) ∧
      ∀ (m : ℕ) (t : M), ((letterNum f m : aut M) : Equiv.Perm M) t = app T m t := by
  let f (i : ℕ) (g : Gen i) : aut M := if hi : i < n + 1 then
    ⟨⟨app T (num i g true : ℕ), app T (num i g false : ℕ), h.inv ⟨i, hi⟩ g false,
      h.inv ⟨i, hi⟩ g true⟩, h.add ⟨i, hi⟩ g, h.mul ⟨i, hi⟩ g⟩ else 1
  have hf₁ {i : ℕ} (hi : i < n + 1) (g : Gen i) (t : M) :
      (f i g : Equiv.Perm M) t = app T (num i g true : ℕ) t := by
    simp only [f, hi, dite_true]
    rfl
  have hf₂ {i : ℕ} (hi : i < n + 1) (g : Gen i) (t : M) :
      (((f i g)⁻¹ : aut M) : Equiv.Perm M) t = app T (num i g false : ℕ) t := by
    simp only [f, hi, dite_true]
    rfl
  have hf₃ {i : ℕ} (hi : ¬i < n + 1) (g : Gen i) : f i g = 1 := by
    simp only [f, hi, dite_false]
  refine ⟨f, ⟨fun i s ↦ ?_, fun i s t hst ↦ ?_, fun i g ↦ ?_, fun {i j} hij g k ↦ ?_⟩,
    fun i hi g ↦ hf₃ (by omega) g, fun m t ↦ ?_⟩
  · by_cases hi : i < n + 1
    · refine Subtype.ext (Equiv.ext fun x ↦ ?_)
      have := h.p_mul_q ⟨i, hi⟩ s x
      simp only [← hf₁ hi] at this
      exact this
    · simp only [hf₃ hi, mul_one]
  · by_cases hi : i < n + 1
    · refine Subtype.ext (Equiv.ext fun x ↦ ?_)
      have := h.commute_p_q ⟨i, hi⟩ ⟨(s, t), hst⟩ x
      simp only [← hf₁ hi] at this
      exact this
    · rw [hf₃ hi]
      exact Commute.one_left _
  · by_cases hi : i < n + 1
    · refine Subtype.ext (Equiv.ext fun x ↦ ?_)
      have := h.commute_z ⟨i, hi⟩ g x
      simp only [← hf₁ hi] at this
      exact this
    · rw [hf₃ hi]
      exact Commute.one_left _
  · by_cases hi : i < n + 1
    · by_cases hj : j < n + 1
      · refine Subtype.ext (Equiv.ext fun x ↦ ?_)
        have := h.commute ⟨(⟨i, hi⟩, ⟨j, hj⟩), fun h ↦ hij (Fin.mk.inj_iff.mp h)⟩ g k x
        simp only [← hf₁ hi, ← hf₁ hj] at this
        exact this
      · rw [hf₃ hj]
        exact Commute.one_right _
    · rw [hf₃ hi]
      exact Commute.one_left _
  · rcases letterNum_cases f m with ⟨⟨⟨i, g⟩, b⟩, rfl, hl⟩ | ⟨hl, h₁⟩
    · by_cases hi : i < n + 1
      · rw [hl]
        cases b with
        | true => exact hf₁ hi g t
        | false => exact hf₂ hi g t
      · rw [h.trivial _ (hν _) (fun i' g' b' h' ↦ hi ?_)]
        · rw [hl]
          cases b <;> simp [letterVal, hf₃ hi]
        · have h₂ : num i g b = num i' g' b' := by exact_mod_cast h'
          exact num_eq_num_iff h₂ ▸ i'.2
    · rw [h₁, h.trivial _ (hν _) fun i' g' b' h' ↦ hl (⟨i', g'⟩, b') (by exact_mod_cast h')]
      rfl

theorem appCentre_eq {T : M → Prop} {f : ∀ i, Gen i → aut M}
    (h : ∀ (m : ℕ) (t : M), ((letterNum f m : aut M) : Equiv.Perm M) t = app T m t) (k : ℕ)
    (t : M) : appCentre T k t = ((centre f k : aut M) : Equiv.Perm M) t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [centre_succ, appCentre, ih, ← h, letterVal_true]
    rfl

/-! ### From the automorphisms to the predicate -/

/-- The predicate that codes the automorphisms of all letters. -/
def graphMark (f : ∀ i, Gen i → aut M) (z : M) : Prop :=
  ∃ (m : ℕ) (t : M), z = ⟪⟪(m : M), t⟫, ((letterNum f m : aut M) : Equiv.Perm M) t⟫

theorem app_graphMark (f : ∀ i, Gen i → aut M) (m : ℕ) (t : M) :
    ((letterNum f m : aut M) : Equiv.Perm M) t = app (graphMark f) m t := by
  refine (app_eq fun t' ↦ ⟨?_, ?_⟩).symm
  · rintro ⟨m', t₁, h⟩
    obtain ⟨h₁, h₂⟩ := pair_ext_iff.mp h
    obtain ⟨h₃, rfl⟩ := pair_ext_iff.mp h₁
    have h₄ : m = m' := by exact_mod_cast h₃
    rw [h₂, h₄]
  · rintro rfl
    exact ⟨m, t, rfl⟩

/-- The automorphisms of an action of `Dₙ₊₁` are coded, up to every standard number. -/
theorem isCodedAction_graphMark {n : ℕ} {f : ∀ i, Gen i → aut M} (hf : IsHeisenberg f)
    (hfn : ∀ i, n < i → ∀ g, f i g = 1) (ν : ℕ) : IsCodedAction (graphMark f) n (ν : M) := by
  have h₁ {a b : aut M} (h : a = b) (t : M) : (a : Equiv.Perm M) t = (b : Equiv.Perm M) t := by
    rw [h]
  constructor
  case trivial =>
    intro m hm h t
    obtain ⟨m, rfl⟩ := eq_nat_of_lt_nat hm
    rw [← app_graphMark]
    rcases letterNum_cases f m with ⟨⟨⟨i, g⟩, b⟩, rfl, hl⟩ | ⟨-, hl⟩
    · have hi : n < i := by
        by_contra hi
        exact h ⟨i, by omega⟩ g b rfl
      rw [hl]
      cases b <;> simp [letterVal, hfn i hi]
    · rw [hl]
      rfl
  case inv =>
    intro i g b t
    cases b
    · simp only [Bool.not_false, ← app_graphMark, letterVal_true, letterVal_false]
      exact h₁ (inv_mul_cancel (f i g)) t
    · simp only [Bool.not_true, ← app_graphMark, letterVal_true, letterVal_false]
      exact h₁ (mul_inv_cancel (f i g)) t
  case commute_p_q =>
    rintro i ⟨⟨s, s'⟩, hs⟩ t
    simp only [← app_graphMark, letterVal_true]
    exact h₁ (hf.commute_p_q i hs).eq t
  case commute =>
    rintro ⟨⟨i, j⟩, hij⟩ g k t
    simp only [← app_graphMark, letterVal_true]
    exact h₁ (hf.commute (fun h ↦ hij (Fin.ext h)) g k).eq t
  all_goals intros; simp only [← app_graphMark, letterVal_true]
  · exact (f _ _).2.1 _ _
  · exact (f _ _).2.2 _ _
  · exact h₁ (hf.p_mul_q _ _) _
  · exact h₁ (hf.commute_z _ _).eq _

end P0032
