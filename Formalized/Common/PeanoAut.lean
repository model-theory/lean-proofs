module

public import Formalized.Common.PeanoCoding
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.Topology.Algebra.Group.Perm

/-!
# Automorphisms of models of Peano arithmetic

Let `M` be a structure for the language of arithmetic.

* `aut M` is the group of all automorphisms of `M`, as a subgroup of the group of all permutations.
  It is enough that a permutation preserves `+` and `·`; in a model of Peano arithmetic it then
  preserves `0`, `1`, the order, and all formulas (`eval_aut`).
* `stab I` is the pointwise stabilizer of a set `I`.
* `scl X` is the set of all elements that are definable from elements of `X`.
* `SameOver I u u'`: the elements `u` and `u'` satisfy the same formulas with one parameter from
  `I`. If `I` is closed under pairs, then this is true for finitely many parameters, too.
* `exists_aut_of_backAndForth`: a relation with the back-and-forth property gives an automorphism.
* The set `M` is discrete, and the groups have the topology of pointwise convergence. The groups
  `aut M` and `stab I` are closed, and so they are Polish groups if `M` is countable. In a group of
  automorphisms the stabilizers of single elements form a basis of the neighbourhoods of `1`,
  because one element can code a tuple (`exists_stabilizer_subset`).
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

variable {M : Type*} [ORingStructure M] {n : ℕ}

/-- The automorphism group of `M` as a subgroup of the group of all permutations. -/
def aut (M : Type*) [ORingStructure M] : Subgroup (Equiv.Perm M) where
  carrier := {g | (∀ x y, g (x + y) = g x + g y) ∧ ∀ x y, g (x * y) = g x * g y}
  one_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  mul_mem' {g h} hg hh := ⟨fun x y ↦ by simp [hg.1, hh.1], fun x y ↦ by simp [hg.2, hh.2]⟩
  inv_mem' {g} hg := ⟨fun x y ↦ by rw [Equiv.Perm.inv_eq_iff_eq, hg.1]; simp,
    fun x y ↦ by rw [Equiv.Perm.inv_eq_iff_eq, hg.2]; simp⟩

/-- The pointwise stabilizer: the automorphisms that fix every element of `I`. -/
def stab (I : Set M) : Subgroup (Equiv.Perm M) := aut M ⊓ fixingSubgroup (Equiv.Perm M) I

theorem mem_stab_iff {I : Set M} {g : Equiv.Perm M} : g ∈ stab I ↔ g ∈ aut M ∧ ∀ i ∈ I, g i = i :=
  and_congr_right fun _ ↦ mem_fixingSubgroup_iff _

theorem apply_of_mem_stab {I : Set M} {g : Equiv.Perm M} (hg : g ∈ stab I) {i : M} (hi : i ∈ I) :
    g i = i :=
  (mem_stab_iff.mp hg).2 i hi

theorem stab_le_aut (I : Set M) : stab I ≤ aut M := inf_le_left

theorem stab_anti {I J : Set M} (h : I ⊆ J) : stab J ≤ stab I := fun _ hg ↦
  mem_stab_iff.mpr ⟨hg.1, fun _ hi ↦ apply_of_mem_stab hg (h hi)⟩

/-- The elements `u` and `u'` satisfy the same formulas with one parameter from `I`. -/
def SameOver (I : Set M) (u u' : M) : Prop :=
  ∀ φ : ArithmeticSemisentence 2, ∀ i ∈ I, M ⊧/![u, i] φ ↔ M ⊧/![u', i] φ

theorem SameOver.symm {I : Set M} {u u' : M} (h : SameOver I u u') : SameOver I u' u :=
  fun φ i hi ↦ (h φ i hi).symm

theorem SameOver.pred {I : Set M} {u u' : M} (h : SameOver I u u') {P : (Fin 2 → M) → Prop}
    (hP : DefPred P) {i : M} (hi : i ∈ I) : P ![u, i] ↔ P ![u', i] := by
  obtain ⟨φ, hφ⟩ := hP
  rw [← hφ, ← hφ]
  exact h φ i hi

theorem SameOver.map {I : Set M} {u u' : M} (h : SameOver I u u') {f : M → M}
    (hf : DefFun fun v : Fin 1 → M ↦ f (v 0)) : SameOver I (f u) (f u') := fun φ i hi ↦
  h.pred (P := fun v ↦ M ⊧/![f (v 0), v 1] φ) (by show_definable [hf.app₁]) hi

/-- The elements that are definable from finitely many elements of `X`. In a model of Peano
arithmetic this is the smallest elementary submodel that contains `X`. -/
def scl (X : Set M) : Set M :=
  {y | ∃ (k : ℕ) (a : Fin k → M) (f : (Fin k → M) → M), (∀ i, a i ∈ X) ∧ DefFun f ∧ f a = y}

theorem subset_scl (X : Set M) : X ⊆ scl X := fun x hx ↦
  ⟨1, ![x], fun v ↦ v 0, by simpa using hx, .proj 0, rfl⟩

section PA

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-! ### Automorphisms preserve formulas -/

theorem aut_zero {g : Equiv.Perm M} (hg : g ∈ aut M) : g 0 = 0 := by
  have h := hg.1 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem aut_one {g : Equiv.Perm M} (hg : g ∈ aut M) : g 1 = 1 := by
  have h := hg.2 1 1
  rw [mul_one] at h
  have h₀ : g 1 ≠ 0 := fun h' ↦
    one_ne_zero (M := M) (g.injective (h'.trans (aut_zero hg).symm))
  exact (left_eq_mul₀ h₀).mp h

theorem aut_lt {g : Equiv.Perm M} (hg : g ∈ aut M) (x y : M) : g x < g y ↔ x < y := by
  have key {g : Equiv.Perm M} (hg : g ∈ aut M) {x y : M} (h : x < y) : g x < g y := by
    obtain ⟨z, rfl⟩ := exists_add_of_le h.le
    rw [hg.1]
    have hz : z ≠ 0 := by rintro rfl; simp at h
    have hz' : g z ≠ 0 := fun h' ↦ hz (g.injective (h'.trans (aut_zero hg).symm))
    exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr hz')
  exact ⟨fun h ↦ by simpa using key ((aut M).inv_mem hg) h, key hg⟩

theorem aut_le {g : Equiv.Perm M} (hg : g ∈ aut M) (x y : M) : g x ≤ g y ↔ x ≤ y := by
  rw [← not_lt, ← not_lt, aut_lt hg]

/-- Automorphisms preserve all formulas. -/
theorem eval_aut {g : Equiv.Perm M} (hg : g ∈ aut M) (φ : ArithmeticSemisentence n)
    (v : Fin n → M) : M ⊧/(g ∘ v) φ ↔ M ⊧/v φ := by
  let f : M ≃ₛ[ℒₒᵣ] M :=
    { toFun := g
      func' := fun {k} f v ↦ by
        cases f
        · exact aut_zero hg
        · exact aut_one hg
        · exact hg.1 (v 0) (v 1)
        · exact hg.2 (v 0) (v 1)
      rel' := fun {k} r v ↦ by
        cases r
        · exact fun h ↦ congrArg g h
        · exact (aut_lt hg (v 0) (v 1)).mpr
      toFun_inj := g.injective
      rel_inv' := fun {k} r v ↦ by
        cases r
        · exact fun h ↦ g.injective h
        · exact (aut_lt hg (v 0) (v 1)).mp
      toFun_bij := g.bijective }
  have h := f.toElementarySubstructure.isElementary (φ := Rewriting.emb φ) trivial v (fun _ ↦ 0)
  rw [Semiformula.eval_emb, Semiformula.eval_emb] at h
  exact h

theorem eval_aut₂ {g : Equiv.Perm M} (hg : g ∈ aut M) (φ : ArithmeticSemisentence 2) (x y : M) :
    M ⊧/![g x, g y] φ ↔ M ⊧/![x, y] φ := by
  have h := eval_aut hg φ ![x, y]
  rwa [show g ∘ ![x, y] = ![g x, g y] from funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)] at h

protected theorem DefPred.aut {P : (Fin n → M) → Prop} (h : DefPred P) {g : Equiv.Perm M}
    (hg : g ∈ aut M) (v : Fin n → M) : P (g ∘ v) ↔ P v := by
  obtain ⟨φ, hφ⟩ := h
  rw [← hφ, ← hφ, eval_aut hg]

protected theorem DefFun.aut {f : (Fin n → M) → M} (h : DefFun f) {g : Equiv.Perm M}
    (hg : g ∈ aut M) (v : Fin n → M) : g (f v) = f (g ∘ v) := by
  have h₁ := h.toPred.aut hg (f v :> v)
  exact h₁.mpr rfl

protected theorem DefFun.aut₁ {f : M → M} (h : DefFun fun v : Fin 1 → M ↦ f (v 0))
    {g : Equiv.Perm M} (hg : g ∈ aut M) (x : M) : g (f x) = f (g x) := h.aut hg ![x]

protected theorem DefFun.aut₂ {f : M → M → M} (h : DefFun fun v : Fin 2 → M ↦ f (v 0) (v 1))
    {g : Equiv.Perm M} (hg : g ∈ aut M) (x y : M) : g (f x y) = f (g x) (g y) := h.aut hg ![x, y]

theorem aut_natCast {g : Equiv.Perm M} (hg : g ∈ aut M) (k : ℕ) : g (k : M) = k :=
  (DefFun.natCast (M := M) (n := 0) k).aut hg ![]

theorem aut_pair {g : Equiv.Perm M} (hg : g ∈ aut M) (x y : M) : g ⟪x, y⟫ = ⟪g x, g y⟫ :=
  DefFun.aut₂ (f := fun x y ↦ ⟪x, y⟫) (by show_definable) hg x y

theorem aut_znth {g : Equiv.Perm M} (hg : g ∈ aut M) (x y : M) :
    g (znth x y) = znth (g x) (g y) :=
  DefFun.aut₂ (f := fun x y ↦ znth x y) (by show_definable) hg x y

theorem aut_lh {g : Equiv.Perm M} (hg : g ∈ aut M) (x : M) : g (lh x) = lh (g x) :=
  DefFun.aut₁ (f := fun x ↦ lh x) (by show_definable) hg x

theorem aut_seq {g : Equiv.Perm M} (hg : g ∈ aut M) (s : M) : Seq (g s) ↔ Seq s :=
  DefPred.aut (P := fun v : Fin 1 → M ↦ Seq (v 0)) (by show_definable) hg ![s]

/-- An automorphism that fixes all elements up to `e` fixes all elements up to `2 ^ e`. -/
theorem aut_apply_of_lt_exp {g : Equiv.Perm M} (hg : g ∈ aut M) {e : M} (h : ∀ x < e, g x = x)
    {y : M} (hy : y < Exp.exp e) : g y = y := by
  have hmem (x : M) : g x ∈ g y ↔ x ∈ y :=
    DefPred.aut (P := fun v : Fin 2 → M ↦ v 0 ∈ v 1) (by show_definable) hg ![x, y]
  have hlt (x : M) (hx : x ∈ y) : x < e := lt_exp_iff.mp hy x hx
  refine mem_ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := g.surjective x
    rw [hmem] at hx
    rwa [h x (hlt x hx)]
  · have h₁ := h x (hlt x hx)
    rwa [← hmem, h₁] at hx

/-! ### Definable elements -/

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
/-- The set `scl X` is closed under definable functions. -/
theorem DefFun.mem_scl {X : Set M} {l : ℕ} {f : (Fin l → M) → M} (hf : DefFun f) {b : Fin l → M}
    (hb : ∀ j, b j ∈ scl X) : f b ∈ scl X := by
  choose k a F ha hF hFb using hb
  let e : (Σ j, Fin (k j)) ≃ Fin (Fintype.card (Σ j, Fin (k j))) := Fintype.equivFin _
  refine ⟨_, fun i ↦ a (e.symm i).1 (e.symm i).2, fun v ↦ f fun j ↦ F j fun i ↦ v (e ⟨j, i⟩),
    fun i ↦ ha _ _, hf.comp fun j ↦ (hF j).comp fun i ↦ .proj _, ?_⟩
  refine congrArg f (funext fun j ↦ (congrArg (F j) (funext fun i ↦ ?_)).trans (hFb j))
  exact congrArg (fun q : Σ j, Fin (k j) ↦ a q.1 q.2) (e.symm_apply_apply ⟨j, i⟩)

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem scl_mono {X Y : Set M} (h : X ⊆ scl Y) : scl X ⊆ scl Y := by
  rintro _ ⟨k, a, f, ha, hf, rfl⟩
  exact hf.mem_scl fun i ↦ h (ha i)

theorem natCast_mem_scl (X : Set M) (k : ℕ) : (k : M) ∈ scl X :=
  ⟨0, ![], fun _ ↦ (k : M), fun i ↦ i.elim0, .natCast k, rfl⟩

/-- Automorphisms that agree on `X` agree on `scl X`. -/
theorem aut_eqOn_scl {X : Set M} {g h : Equiv.Perm M} (hg : g ∈ aut M) (hh : h ∈ aut M)
    (hX : ∀ x ∈ X, g x = h x) : ∀ y ∈ scl X, g y = h y := by
  rintro _ ⟨k, a, f, ha, hf, rfl⟩
  rw [hf.aut hg, hf.aut hh]
  exact congrArg f (funext fun i ↦ hX _ (ha i))

theorem aut_mem_scl {X : Set M} {g : Equiv.Perm M} (hg : g ∈ aut M) (hX : ∀ x ∈ X, g x ∈ scl X) :
    ∀ y ∈ scl X, g y ∈ scl X := by
  rintro _ ⟨k, a, f, ha, hf, rfl⟩
  rw [hf.aut hg]
  exact hf.mem_scl fun i ↦ hX _ (ha i)

/-- An element is definable from `X` if and only if it is the only solution of a formula with
parameters from `X`. -/
theorem mem_scl_iff {X : Set M} {y : M} : y ∈ scl X ↔ ∃ (k : ℕ) (a : Fin k → M)
    (φ : ArithmeticSemisentence (k + 1)), (∀ i, a i ∈ X) ∧ ∀ z, M ⊧/(z :> a) φ ↔ z = y := by
  constructor
  · rintro ⟨k, a, f, ha, ⟨φ, hφ⟩, rfl⟩
    exact ⟨k, a, φ, ha, fun z ↦ hφ z a⟩
  · rintro ⟨k, a, φ, ha, hφ⟩
    obtain ⟨f, hf, hf'⟩ := exists_least (P := fun v : Fin (k + 1) → M ↦ M ⊧/v φ) ⟨φ, fun _ ↦ .rfl⟩
    exact ⟨k, a, f, ha, hf, (hφ _).mp (hf' a ⟨y, (hφ y).mpr rfl⟩).1⟩

/-- The set `scl X` is an elementary submodel: if a formula with parameters from `scl X` has a
solution, then it has one in `scl X`. -/
theorem exists_mem_scl {X : Set M} {l : ℕ} {P : (Fin (l + 1) → M) → Prop} (hP : DefPred P)
    {b : Fin l → M} (hb : ∀ j, b j ∈ scl X) (h : ∃ x, P (x :> b)) : ∃ x ∈ scl X, P (x :> b) := by
  obtain ⟨f, hf, hf'⟩ := exists_least hP
  exact ⟨f b, hf.mem_scl hb, (hf' b h).1⟩

/-! ### Back and forth -/

/-- **Back and forth.** Let `E` be a relation between elements of a countable model. Suppose that
related elements satisfy the same formulas, that `E` is preserved by definable functions, and that
related elements can be extended by any element on either side. Then every two related elements are
conjugate under an automorphism `g`, and `x` is related to `g x` for all `x`. -/
theorem exists_aut_of_backAndForth [Countable M] {E : M → M → Prop}
    (eval : ∀ {u u'}, E u u' → ∀ {P : (Fin 1 → M) → Prop}, DefPred P → (P ![u] ↔ P ![u']))
    (map : ∀ {u u'}, E u u' → ∀ {f : M → M}, (DefFun fun v : Fin 1 → M ↦ f (v 0)) →
      E (f u) (f u'))
    (forth : ∀ {u u'}, E u u' → ∀ x, ∃ x', E ⟪u, x⟫ ⟪u', x'⟫)
    (back : ∀ {u u'}, E u u' → ∀ x', ∃ x, E ⟪u, x⟫ ⟪u', x'⟫) {u u' : M} (h : E u u') :
    ∃ g ∈ aut M, g u = u' ∧ ∀ x, E x (g x) := by
  have : Nonempty M := ⟨0⟩
  obtain ⟨en, hen⟩ := exists_surjective_nat M
  -- the pairs of the back-and-forth argument
  have step (n : ℕ) (p : {p : M × M // E p.1 p.2}) : ∃ q : {p : M × M // E p.1 p.2},
      π₁ (π₁ q.1.1) = p.1.1 ∧ π₁ (π₁ q.1.2) = p.1.2 ∧ π₂ (π₁ q.1.1) = en n ∧ π₂ q.1.2 = en n := by
    obtain ⟨y, hy⟩ := forth p.2 (en n)
    obtain ⟨x, hx⟩ := back hy (en n)
    exact ⟨⟨(⟪⟪p.1.1, en n⟫, x⟫, ⟪⟪p.1.2, y⟫, en n⟫), hx⟩, by simp, by simp, by simp, by simp⟩
  choose next hn₁ hn₂ hn₃ hn₄ using step
  let p : ℕ → {p : M × M // E p.1 p.2} := fun n ↦ Nat.rec ⟨(u, u'), h⟩ next n
  have hp (n : ℕ) : p (n + 1) = next n (p n) := rfl
  -- `x` is related to `y` if they are the values of one definable function at one of the pairs
  let R (n : ℕ) (x y : M) : Prop := ∃ f : M → M, (DefFun fun v : Fin 1 → M ↦ f (v 0)) ∧
    f (p n).1.1 = x ∧ f (p n).1.2 = y
  have hRsucc {n : ℕ} {x y : M} (hR : R n x y) : R (n + 1) x y := by
    obtain ⟨f, hf, rfl, rfl⟩ := hR
    refine ⟨fun z ↦ f (π₁ (π₁ z)), by show_definable [hf.app₁], ?_, ?_⟩
    · simp only [hp, hn₁]
    · simp only [hp, hn₂]
  have hRmono {n n' : ℕ} (hn : n ≤ n') {x y : M} (hR : R n x y) : R n' x y := by
    induction hn with
    | refl => exact hR
    | step _ ih => exact hRsucc ih
  have hforth (x : M) : ∃ y n, R n x y := by
    obtain ⟨n, rfl⟩ := hen x
    exact ⟨_, n + 1, fun z ↦ π₂ (π₁ z), by show_definable, by simp only [hp, hn₃], rfl⟩
  have hback (y : M) : ∃ x n, R n x y := by
    obtain ⟨n, rfl⟩ := hen y
    exact ⟨_, n + 1, fun z ↦ π₂ z, by show_definable, rfl, by simp only [hp, hn₄]⟩
  -- related tuples satisfy the same formulas
  have key {l : ℕ} (x y : Fin l → M) (hR : ∀ i, ∃ n, R n (x i) (y i)) {P : (Fin l → M) → Prop}
      (hP : DefPred P) : P x ↔ P y := by
    choose n hn using hR
    let m := Finset.univ.sup n
    have hm (i) : R m (x i) (y i) := hRmono (Finset.le_sup (Finset.mem_univ i)) (hn i)
    choose f hf hfx hfy using hm
    have h₁ := eval (p m).2 (P := fun v ↦ P fun i ↦ f i (v 0))
      (hP.comp fun i ↦ (hf i).app₁ (.proj 0))
    simpa [hfx, hfy] using h₁
  choose g hg using hforth
  have hgR (x) : ∃ n, R n x (g x) := hg x
  have hinj : Function.Injective g := fun x y hxy ↦ by
    have := key ![x, y] ![g x, g y] (Fin.forall_fin_two.mpr ⟨hgR x, hgR y⟩)
      (P := fun v ↦ v 0 = v 1) (by show_definable)
    simpa [hxy] using this
  have hsurj : Function.Surjective g := fun y ↦ by
    obtain ⟨x, hx⟩ := hback y
    have := key ![x, x] ![g x, y] (Fin.forall_fin_two.mpr ⟨hgR x, hx⟩)
      (P := fun v ↦ v 0 = v 1) (by show_definable)
    exact ⟨x, by simpa using this⟩
  refine ⟨Equiv.ofBijective g ⟨hinj, hsurj⟩, ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩, ?_, fun x ↦ ?_⟩
  · have := key ![x + y, x, y] ![g (x + y), g x, g y]
      (by intro i; fin_cases i; exacts [hgR _, hgR _, hgR _]) (P := fun v ↦ v 0 = v 1 + v 2)
        (by show_definable)
    exact (by simpa using this : g (x + y) = g x + g y)
  · have := key ![x * y, x, y] ![g (x * y), g x, g y]
      (by intro i; fin_cases i; exacts [hgR _, hgR _, hgR _]) (P := fun v ↦ v 0 = v 1 * v 2)
        (by show_definable)
    exact (by simpa using this : g (x * y) = g x * g y)
  · have h₁ : ∃ n, R n u u' := ⟨0, fun z ↦ z, .proj 0, rfl, rfl⟩
    have := key ![u, u] ![g u, u'] (Fin.forall_fin_two.mpr ⟨hgR u, h₁⟩)
      (P := fun v ↦ v 0 = v 1) (by show_definable)
    exact (by simpa using this : g u = u')
  · obtain ⟨n, f, hf, hfx, hfy⟩ := hgR x
    have h₁ := map (p n).2 hf
    rw [hfx, hfy] at h₁
    exact h₁

/-- Back and forth for the relation `SameOver I`: it is enough that one can extend related elements
by one element. -/
theorem exists_stab_of_sameOver [Countable M] {I : Set M} (hI : 0 ∈ I)
    (step : ∀ {u u'}, SameOver I u u' → ∀ x, ∃ x', SameOver I ⟪u, x⟫ ⟪u', x'⟫) {u u' : M}
    (h : SameOver I u u') : ∃ g ∈ stab I, g u = u' := by
  obtain ⟨g, hg, hgu, hgE⟩ := exists_aut_of_backAndForth (E := SameOver I)
    (fun h P hP ↦ h.pred (P := fun v ↦ P ![v 0]) (hP.comp (.vecCons (.proj 0) .vecEmpty)) hI)
    SameOver.map step (fun h x ↦ (step h.symm x).imp fun _ ↦ SameOver.symm) h
  refine ⟨g, mem_stab_iff.mpr ⟨hg, fun i hi ↦ ?_⟩, hgu⟩
  exact ((hgE i).pred (P := fun v ↦ v 0 = v 1) (by show_definable) hi).mp rfl

end PA

/-! ### The topology of pointwise convergence -/

section Topology

open Topology

variable [TopologicalSpace M] [DiscreteTopology M]

theorem isClosed_aut : IsClosed (aut M : Set (Equiv.Perm M)) := by
  have h : (aut M : Set (Equiv.Perm M)) = (⋂ (x) (y), {g | g (x + y) = g x + g y}) ∩
      ⋂ (x) (y), {g | g (x * y) = g x * g y} := by
    ext g
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    rfl
  have h' (z x y : M) (f : M → M → M) : IsClosed {g : Equiv.Perm M | g z = f (g x) (g y)} :=
    isClosed_eq (Equiv.Perm.continuous_apply z)
      ((continuous_of_discreteTopology (f := fun p : M × M ↦ f p.1 p.2)).comp
        ((Equiv.Perm.continuous_apply x).prodMk (Equiv.Perm.continuous_apply y)))
  rw [h]
  exact (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ h' _ x y (· + ·)).inter
    (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ h' _ x y (· * ·))

theorem isClosed_stab (I : Set M) : IsClosed (stab I : Set (Equiv.Perm M)) :=
  isClosed_aut.inter (Equiv.Perm.isClosed_fixingSubgroup I)

instance [Countable M] : PolishSpace (aut M) := isClosed_aut.polishSpace

instance [Countable M] (I : Set M) : PolishSpace (stab I) := (isClosed_stab I).polishSpace

omit [ORingStructure M] in
theorem isOpen_setOf_apply_eq (Γ : Subgroup (Equiv.Perm M)) (a b : M) :
    IsOpen {g : Γ | (g : Equiv.Perm M) a = b} :=
  (isOpen_discrete {b}).preimage ((Equiv.Perm.continuous_apply a).comp continuous_subtypeVal)

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

omit [TopologicalSpace M] [DiscreteTopology M] in
/-- One element codes a tuple: automorphisms that agree at `a` agree at all entries of the tuple. -/
theorem exists_code_tuple {l : ℕ} (v : Fin l → M) :
    ∃ a : M, ∀ g ∈ aut M, ∀ g' ∈ aut M, g a = g' a → ∀ i, g (v i) = g' (v i) := by
  refine ⟨matrixToVec v, fun g hg g' hg' h i ↦ ?_⟩
  have h₁ {g : Equiv.Perm M} (hg : g ∈ aut M) : g (v i) = nth (g (matrixToVec v)) (i : ℕ) := by
    have := DefFun.aut₁ (f := fun x : M ↦ nth x ((i : ℕ) : M)) (by show_definable) hg
      (matrixToVec v)
    rwa [matrixToVec_nth] at this
  rw [h₁ hg, h₁ hg', h]

/-- In a group of automorphisms every neighbourhood of `1` contains the stabilizer of an element. -/
theorem exists_stabilizer_subset {Γ : Subgroup (Equiv.Perm M)} (hΓ : Γ ≤ aut M) {V : Set Γ}
    (hV : V ∈ 𝓝 1) : ∃ a : M, ∀ g : Γ, (g : Equiv.Perm M) a = a → g ∈ V := by
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hV
  obtain ⟨W, hW, hWV⟩ := hV
  obtain ⟨s, hs, hsW⟩ := Equiv.Perm.hasBasis_nhds_one_fixingSubgroup.mem_iff.mp hW
  obtain ⟨l, v, rfl⟩ : ∃ (l : ℕ) (v : Fin l → M), s = Set.range v :=
    ⟨_, fun i ↦ hs.toFinset.equivFin.symm i, by
      ext x
      simp [← hs.toFinset.equivFin.symm.surjective.exists (p := fun y ↦ (y : M) = x)]⟩
  obtain ⟨a, ha⟩ := exists_code_tuple v
  refine ⟨a, fun g hg ↦ hWV (hsW ((mem_fixingSubgroup_iff _).mpr ?_))⟩
  rintro _ ⟨i, rfl⟩
  exact ha g (hΓ g.2) 1 (aut M).one_mem hg i

/-- A subgroup of a group of automorphisms is open if and only if it contains the stabilizer of an
element. -/
theorem isOpen_iff_exists_stabilizer {Γ : Subgroup (Equiv.Perm M)} (hΓ : Γ ≤ aut M)
    {H : Subgroup Γ} :
    IsOpen (H : Set Γ) ↔ ∃ a : M, ∀ g : Γ, (g : Equiv.Perm M) a = a → g ∈ H := by
  refine ⟨fun h ↦ exists_stabilizer_subset hΓ (h.mem_nhds H.one_mem), fun ⟨a, ha⟩ ↦ ?_⟩
  exact Subgroup.isOpen_of_mem_nhds H (g := 1) (Filter.mem_of_superset
    ((isOpen_setOf_apply_eq Γ a a).mem_nhds (by simp)) fun g hg ↦ ha g hg)

end Topology

end FFL.FirstOrder.Arithmetic
