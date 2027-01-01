module

public import Formalized.Common.ContinuousLogic.Saturated

/-!
# Global types and Morley sequences in continuous logic

Let `N` be a structure of continuous logic. A *global type* in the variables `x` is a complete type
over `N`. It is described by its values at the formulas with parameters from `N`, and these values
have to be approximated by the values at a tuple from `N`, for finitely many formulas at a time.

* `ContinuousLogic.GlobalType.eval p φ c`: the value of `φ(x, c)` at the global type `p`.
* `ContinuousLogic.GlobalType.Realizes p B b`: the tuple `b` realizes the restriction of `p` to `B`.
* `ContinuousLogic.GlobalType.IsInvariant p A`: for every formula `φ(x, y)` over `A`, the value of
  `φ(x, c)` at `p` depends only on the type of `c` over `A`.
* `ContinuousLogic.GlobalType.IsMorley p A a`: the sequence `a` is a Morley sequence in `p` over
  `A`, that is, `a i` realizes the restriction of `p` to `A ∪ {a l : l < i}` for all `i`.
* `ContinuousLogic.GlobalType.IsGenericallyStable p A`: the type `p` is invariant over `A`, and for
  every Morley sequence `(a i)` in `p` over `A` the types of the elements `a i` over `N` converge to
  `p`.

If `N` is a monster model and `A` is small, then invariance in this sense is invariance under the
automorphisms of `N` that fix `A` pointwise.

Some authors define Morley sequences in the reverse order, so that `a i` realizes the restriction of
`p` to `A ∪ {a l : l > i}`. For small sets `A` in a monster model this leads to the same generically
stable types.
-/

@[expose] public section

open FirstOrder Set Filter Topology Cardinal

universe u v w w'

namespace ContinuousLogic

/-- A global type in the variables `x`: a complete type over the structure `N`. -/
structure GlobalType (L : Language.{u, v}) (N : Type w) [Structure L N] (x : Type) where
  /-- The value of a formula with parameters from `N`. -/
  val : Formula L (x ⊕ N) → ℝ
  /-- The values are approximated by the values at tuples from `N`. -/
  finSat : ∀ (s : Finset (Formula L (x ⊕ N))) (ε : ℝ), 0 < ε →
    ∃ a : x → N, ∀ φ ∈ s, |φ.realize (Sum.elim a id) - val φ| < ε

namespace GlobalType

variable {L : Language.{u, v}} {N : Type w} [Structure L N] {x : Type}

/-- The value of the formula `φ(x, c)` at a global type. -/
def eval (p : GlobalType L N x) {η : Type w'} (φ : Formula L (x ⊕ η)) (c : η → N) : ℝ :=
  p.val (φ.relabel (Sum.map id c))

theorem eval_relabel (p : GlobalType L N x) {η : Type w'} {θ : Type*} (φ : Formula L (x ⊕ η))
    (g : η → θ) (c : θ → N) : p.eval (φ.relabel (Sum.map id g)) c = p.eval φ (c ∘ g) := by
  rw [eval, eval, Formula.relabel_relabel, Sum.map_comp_map, Function.id_comp]

/-- Finitely many formulas have almost the same values at `p` and at a tuple from `N`. -/
theorem exists_approx (p : GlobalType L N x) {ι : Type*} [Finite ι] {η : ι → Type w'}
    (φ : ∀ i, Formula L (x ⊕ η i)) (c : ∀ i, η i → N) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : x → N, ∀ i, |(φ i).realize (Sum.elim a (c i)) - p.eval (φ i) (c i)| < ε := by
  classical
  obtain ⟨a, ha⟩ := p.finSat
    (finite_range fun i => (φ i).relabel (Sum.map id (c i))).toFinset ε hε
  refine ⟨a, fun i => ?_⟩
  simpa [eval, Sum.elim_comp_map] using ha _ (by simp : (φ i).relabel (Sum.map id (c i)) ∈ _)

/-- The values at a type are compatible with the connectives. -/
theorem eval_conn (p : GlobalType L N x) {η : Type w'} {ι : Type} [Fintype ι] (u : C(ι → ℝ, ℝ))
    (φ : ι → Formula L (x ⊕ η)) (c : η → N) :
    p.eval (.conn u φ) c = u fun i => p.eval (φ i) c := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 u.continuous (fun i => p.eval (φ i) c) (ε / 2)
    (half_pos hε)
  obtain ⟨a, ha⟩ := p.exists_approx (ι := Option ι) (η := fun _ => η)
    (fun i => i.elim (.conn u φ) φ) (fun _ => c) (lt_min (half_pos hε) hδ)
  have h1 := h (fun i => (φ i).realize (Sum.elim a c)) ((dist_pi_lt_iff hδ).2 fun i =>
    (ha (some i)).trans_le (min_le_right _ _))
  have h2 : |(u fun i => (φ i).realize (Sum.elim a c)) - p.eval (.conn u φ) c| < ε / 2 :=
    (ha none).trans_le (min_le_left _ _)
  rw [← Real.dist_eq, dist_comm] at h2
  exact (dist_triangle _ (u fun i => (φ i).realize (Sum.elim a c)) _).trans (by linarith)

@[simp]
theorem eval_const (p : GlobalType L N x) {η : Type w'} (r : ℝ) (c : η → N) :
    p.eval (.const r) c = r := p.eval_conn _ _ _

@[simp]
theorem eval_sub (p : GlobalType L N x) {η : Type w'} (φ ψ : Formula L (x ⊕ η)) (c : η → N) :
    p.eval (φ - ψ) c = p.eval φ c - p.eval ψ c := p.eval_conn _ _ _

theorem abs_eval_le (p : GlobalType L N x) {η : Type w'} {φ : Formula L (x ⊕ η)} {c : η → N}
    {C : ℝ} (h : ∀ a, |φ.realize (Sum.elim a c)| ≤ C) : |p.eval φ c| ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a, ha⟩ := p.exists_approx (ι := Unit) (fun _ => φ) (fun _ => c) hε
  have := abs_sub_abs_le_abs_sub (p.eval φ c) (φ.realize (Sum.elim a c))
  rw [abs_sub_comm] at this
  linarith [ha (), h a]

/-- The tuple `b` realizes the restriction of `p` to the set `B`. -/
def Realizes (p : GlobalType L N x) (B : Set N) (b : x → N) : Prop :=
  ∀ φ : Formula L (x ⊕ B), φ.realize (Sum.elim b (↑)) = p.eval φ (↑)

/-- The type `p` is invariant over `A`: for formulas `φ(x, y)` over `A`, the value of `φ(x, c)` at
`p` depends only on the type of `c` over `A`. -/
def IsInvariant (p : GlobalType L N x) (A : Set N) : Prop :=
  ∀ (n : ℕ) (φ : Formula L (x ⊕ (Fin n ⊕ A))) (c c' : Fin n → N), SameType L A c c' →
    p.eval φ (Sum.elim c (↑)) = p.eval φ (Sum.elim c' (↑))

/-- The first `n` terms of `a` form a Morley sequence in `p` over `A`. -/
def IsMorleyUpTo (p : GlobalType L N x) (A : Set N) (n : ℕ) (a : ℕ → x → N) : Prop :=
  ∀ i < n, p.Realizes (A ∪ ⋃ l < i, range (a l)) (a i)

/-- The sequence `a` is a Morley sequence in `p` over `A`: every `a i` realizes the restriction of
`p` to the set `A ∪ {a l : l < i}`. -/
def IsMorley (p : GlobalType L N x) (A : Set N) (a : ℕ → x → N) : Prop :=
  ∀ i, p.Realizes (A ∪ ⋃ l < i, range (a l)) (a i)

/-- The type `p` is generically stable over `A`: it is invariant over `A`, and the types of the
elements of every Morley sequence in `p` over `A` converge to `p`. -/
def IsGenericallyStable (p : GlobalType L N x) (A : Set N) : Prop :=
  p.IsInvariant A ∧ ∀ a, p.IsMorley A a → ∀ φ : Formula L (x ⊕ N),
    Tendsto (fun i => φ.realize (Sum.elim (a i) id)) atTop (𝓝 (p.val φ))

variable {p : GlobalType L N x} {A B : Set N}

theorem Realizes.eval_eq {b : x → N} (h : p.Realizes B b) {η : Type w'} (φ : Formula L (x ⊕ η))
    {c : η → N} (hc : ∀ i, c i ∈ B) : φ.realize (Sum.elim b c) = p.eval φ c := by
  have := h (φ.relabel (Sum.map id fun i => ⟨c i, hc i⟩))
  rwa [Formula.realize_relabel, Sum.elim_comp_map, eval_relabel] at this

theorem Realizes.mono {b : x → N} (h : p.Realizes B b) (hAB : A ⊆ B) : p.Realizes A b :=
  fun φ => h.eval_eq φ fun i => hAB i.2

theorem IsMorleyUpTo.mono {n m : ℕ} {a : ℕ → x → N} (h : p.IsMorleyUpTo A n a) (hmn : m ≤ n) :
    p.IsMorleyUpTo A m a := fun i hi => h i (hi.trans_le hmn)

theorem IsMorley.upTo {a : ℕ → x → N} (h : p.IsMorley A a) (n : ℕ) : p.IsMorleyUpTo A n a :=
  fun i _ => h i

theorem IsInvariant.eval_eq (hp : p.IsInvariant A) {η : Type} [Finite η]
    (φ : Formula L (x ⊕ (η ⊕ A))) {c c' : η → N} (h : SameType L A c c') :
    p.eval φ (Sum.elim c (↑)) = p.eval φ (Sum.elim c' (↑)) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin η
  have := hp n (φ.relabel (Sum.map id (Sum.map e id))) (c ∘ e.symm) (c' ∘ e.symm) fun ψ => by
    simpa [Sum.elim_comp_map] using h (ψ.relabel (Sum.map e.symm id))
  simpa [eval_relabel, Sum.elim_comp_map, Function.comp_assoc] using this

/-- Two finite Morley sequences of the same length have the same type. -/
theorem IsMorleyUpTo.sameType [Finite x] (hp : p.IsInvariant A) {a a' : ℕ → x → N} {n : ℕ}
    (h : p.IsMorleyUpTo A n a) (h' : p.IsMorleyUpTo A n a') :
    SameType L A (fun z : Fin n × x => a z.1 z.2) (fun z => a' z.1 z.2) := by
  induction n with
  | zero => exact fun φ => congrArg _ (congrArg (Sum.elim · _) (funext fun z => z.1.elim0))
  | succ n ih =>
    intro φ
    let g : (Fin (n + 1) × x) ⊕ A → x ⊕ ((Fin n × x) ⊕ A) :=
      Sum.elim (fun z => Fin.lastCases (.inl z.2) (fun i => .inr (.inl (i, z.2))) z.1)
        fun y => .inr (.inr y)
    have hg : ∀ b : ℕ → x → N, Sum.elim (b n) (Sum.elim (fun z : Fin n × x => b z.1 z.2) (↑)) ∘ g =
        Sum.elim (fun z : Fin (n + 1) × x => b z.1 z.2) (↑) := by
      intro b
      funext y
      rcases y with ⟨i, k⟩ | y
      · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [g]
      · rfl
    have key : ∀ b : ℕ → x → N, p.IsMorleyUpTo A (n + 1) b →
        φ.realize (Sum.elim (fun z : Fin (n + 1) × x => b z.1 z.2) (↑)) =
          p.eval (φ.relabel g) (Sum.elim (fun z : Fin n × x => b z.1 z.2) (↑)) := by
      intro b hb
      rw [← (hb n n.lt_succ_self).eval_eq, Formula.realize_relabel, hg]
      rintro (⟨i, k⟩ | y)
      · exact .inr (mem_iUnion₂.2 ⟨i, i.2, k, rfl⟩)
      · exact .inl y.2
    rw [key a h, key a' h']
    exact hp.eval_eq _ (ih (h.mono n.le_succ) (h'.mono n.le_succ))

/-- A sequence with the type of a Morley sequence is a Morley sequence. -/
theorem IsMorleyUpTo.of_sameType [Finite x] (hp : p.IsInvariant A) {a a' : ℕ → x → N} {n : ℕ}
    (h : p.IsMorleyUpTo A n a)
    (h' : SameType L A (fun z : Fin n × x => a z.1 z.2) (fun z => a' z.1 z.2)) :
    p.IsMorleyUpTo A n a' := by
  intro i hi φ
  -- replace the parameters by variables
  have ht : ∀ y : (A ∪ ⋃ l < i, range (a' l) : Set N), ∃ t : (Fin i × x) ⊕ A,
      Sum.elim (fun z : Fin i × x => a' z.1 z.2) (↑) t = (y : N) := by
    rintro ⟨y, hy | hy⟩
    · exact ⟨.inr ⟨y, hy⟩, rfl⟩
    · obtain ⟨l, hl, k, hk⟩ := mem_iUnion₂.1 hy
      exact ⟨.inl (⟨l, hl⟩, k), hk⟩
  choose t ht using ht
  let g : x ⊕ ((Fin i × x) ⊕ A) → (Fin n × x) ⊕ A :=
    Sum.elim (fun k => .inl (⟨i, hi⟩, k)) (Sum.map (Prod.map (Fin.castLE hi.le) id) id)
  have hg : ∀ b : ℕ → x → N, Sum.elim (fun z : Fin n × x => b z.1 z.2) (↑) ∘ g =
      Sum.elim (b i) (Sum.elim (fun z : Fin i × x => b z.1 z.2) (↑) : _ → N) := by
    intro b
    funext y
    rcases y with k | (z | y) <;> rfl
  have ht' : ∀ b : x → N, Sum.elim b
      (Sum.elim (fun z : Fin i × x => a' z.1 z.2) (↑) : _ → N) ∘ Sum.map id t =
        Sum.elim b (↑) := by
    intro b
    rw [Sum.elim_comp_map]
    exact congrArg _ (funext ht)
  let ψ := φ.relabel (Sum.map id t)
  calc φ.realize (Sum.elim (a' i) (↑))
      = (ψ.relabel g).realize (Sum.elim (fun z : Fin n × x => a' z.1 z.2) (↑)) := by
        rw [Formula.realize_relabel, hg, Formula.realize_relabel, ht']
    _ = ψ.realize (Sum.elim (a i) (Sum.elim (fun z : Fin i × x => a z.1 z.2) (↑) : _ → N)) := by
        rw [← h', Formula.realize_relabel, hg]
    _ = p.eval ψ (Sum.elim (fun z : Fin i × x => a z.1 z.2) (↑)) := by
        refine (h i hi).eval_eq ψ ?_
        rintro (⟨l, k⟩ | y)
        · exact .inr (mem_iUnion₂.2 ⟨l, l.2, k, rfl⟩)
        · exact .inl y.2
    _ = p.eval ψ (Sum.elim (fun z : Fin i × x => a' z.1 z.2) (↑)) := by
        refine hp.eval_eq ψ fun χ => ?_
        have := h' (χ.relabel (Sum.map (Prod.map (Fin.castLE hi.le) id) id))
        rw [Formula.realize_relabel, Formula.realize_relabel, Sum.elim_comp_map,
          Sum.elim_comp_map] at this
        exact this
    _ = p.eval φ (↑) := by
        rw [eval_relabel]
        exact congrArg _ (funext ht)

variable {κ : Cardinal.{w}}

/-- In a saturated structure, the restriction of a type to a small set is realized. -/
theorem exists_realizes [Finite x] (p : GlobalType L N x) (hN : IsSaturated L κ N) (hB : #B < κ) :
    ∃ b, p.Realizes B b := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin x
  obtain ⟨b, hb⟩ := hN B hB n (fun φ => p.eval (φ.relabel (Sum.map e.symm id)) (↑))
    fun s ε hε => by
      obtain ⟨a, ha⟩ := p.exists_approx (ι := s) (η := fun _ => B)
        (fun φ => φ.1.relabel (Sum.map e.symm id)) (fun _ => (↑)) hε
      refine ⟨a ∘ e.symm, fun φ hφ => ?_⟩
      simpa [Sum.elim_comp_map] using ha ⟨φ, hφ⟩
  refine ⟨b ∘ e, fun φ => ?_⟩
  have := hb (φ.relabel (Sum.map e id))
  simpa [Formula.relabel_relabel, Sum.map_comp_map, Sum.elim_comp_map,
    show e.symm ∘ e = id from funext e.symm_apply_apply] using this

/-- In a saturated structure there are Morley sequences over small sets. -/
theorem exists_isMorley [Nonempty N] [Finite x] (p : GlobalType L N x) (hN : IsSaturated L κ N)
    (hκ : ℵ₀ ≤ κ) (hA : #A < κ) : ∃ a, p.IsMorley A a := by
  choose! b hb using fun (B : Set N) (hB : #B < κ) => p.exists_realizes hN hB
  let S : ℕ → Set N := fun n => Nat.rec A (fun _ S => S ∪ range (b S)) n
  have hS : ∀ n, S (n + 1) = S n ∪ range (b (S n)) := fun n => rfl
  have h1 : ∀ n, #↥(S n) < κ := by
    intro n
    induction n with
    | zero => exact hA
    | succ n ih =>
      rw [hS]
      exact (mk_union_le _ _).trans_lt
        (add_lt_of_lt hκ ih ((finite_range _).mk_lt_aleph0.trans_le hκ))
  have h2 : ∀ n, A ∪ ⋃ l < n, range (b (S l)) ⊆ S n := by
    intro n
    induction n with
    | zero => simp [S]
    | succ n ih =>
      rw [hS, biUnion_lt_succ, ← union_assoc]
      exact union_subset_union_left _ ih
  exact ⟨fun n => b (S n), fun n => (hb _ (h1 n)).mono (h2 n)⟩

end GlobalType

end ContinuousLogic
