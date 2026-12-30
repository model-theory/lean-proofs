module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.List.TFAE
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.TFAE

/-!
# P0128: vector spaces with several alternating forms

Let `K` be a finite field and let `I` be a finite set with at least two elements. We consider vector
spaces `V` over `K` with a family of alternating bilinear forms `Bᵢ`, for `i ∈ I`. The axiom (S) of
the paper says: for every family `(aᵢ)` of vectors that are not all zero there is a vector `x` such
that `∑ᵢ Bᵢ(x, aᵢ) ≠ 0` (`P0128.Forms.Separates`). This file contains the linear algebra for
Section 2 of the paper, in the case without linear functionals.

* `P0128.Forms.separates_tfae`: the axiom (S) is equivalent to infinitely many extension axioms, one
  for each dimension of a subspace (Lemma 2.1).
* `P0128.Forms.Separates.infinite`: a space with (S) is infinite, unless it is zero (Corollary 2.2
  (a)).
* `P0128.Forms.Separates.infinite_values`: the extension property. In an infinite space with (S) the
  values of all forms at given linearly independent vectors can be prescribed, and there are
  infinitely many vectors with these values (Corollary 2.2 (b)).
* `P0128.Isometric.exists_extend`, `P0128.Isometric.exists_extend_tuple`: if two finite tuples in
  two spaces are isometric, that is, if they satisfy the same linear equations and have the same
  values of the forms, and if the second space is infinite and satisfies (S), then every extension
  of the first tuple is isometric to an extension of the second one.
-/

@[expose] public section

namespace P0128

open Module

/-- A family of alternating bilinear forms `Bᵢ`, for `i ∈ I`, on a vector space `V` over `K`. -/
structure Forms (K : Type*) [Field K] (I : Type*) (V : Type*) [AddCommGroup V] [Module K V] where
  /-- The forms. -/
  B : I → V →ₗ[K] V →ₗ[K] K
  /-- The forms are alternating. -/
  alt : ∀ i x, B i x x = 0

variable {K : Type*} [Field K] {I : Type*} {V W X : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X]

theorem Forms.swap (F : Forms K I V) (i : I) (x y : V) : F.B i y x = -F.B i x y :=
  (LinearMap.IsAlt.neg (B := F.B i) (F.alt i) x y).symm

/-- The axiom (S) of the paper: for every family `(aᵢ)` of vectors that are not all zero there is a
vector `x` with `∑ᵢ Bᵢ(x, aᵢ) ≠ 0`. -/
def Forms.Separates [Fintype I] (F : Forms K I V) : Prop :=
  ∀ a : I → V, a ≠ 0 → ∃ x, ∑ i, F.B i x (a i) ≠ 0

/-! ### Consequences of (S) -/

section Separates

variable [Fintype I] {F : Forms K I V}

/-- **There are no finite spaces.** If there are at least two forms, then a nonzero space with (S)
is infinite: the map `(aᵢ) ↦ ∑ᵢ Bᵢ(·, aᵢ)` from the space of all families to the dual space is
injective. (Corollary 2.2 (a) of the paper) -/
theorem Forms.Separates.infinite [Nontrivial I] [Nontrivial V] (h : F.Separates) : Infinite V := by
  by_contra hV
  rw [not_infinite_iff_finite] at hV
  let J : (I → V) →ₗ[K] Dual K V := ∑ i, (F.B i).flip ∘ₗ LinearMap.proj i
  have hJ : Function.Injective J := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun a ha => ?_)
    by_contra hne
    obtain ⟨x, hx⟩ := h a hne
    exact hx (by simpa [J, LinearMap.sum_apply] using LinearMap.congr_fun ha x)
  have h₁ := LinearMap.finrank_le_finrank_of_injective hJ
  rw [Subspace.dual_finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at h₁
  have h₂ : 0 < finrank K V := Module.finrank_pos
  have h₃ : 1 < Fintype.card I := Fintype.one_lt_card
  nlinarith

/-- **Duality.** Let `v` be a finite tuple in a space with (S), and let `e i` be tuples of scalars
that satisfy all linear equations that hold for `v`; if the entries of `v` are linearly independent,
then this is no condition. Then there is a vector `x` with `Bᵢ(x, vⱼ) = e i j` for all `i` and `j`.
Otherwise some linear map vanishes at all families of the form `(Bᵢ(x, vⱼ))`, but not at `e`, and
its coefficients give vectors `aᵢ` that contradict (S). (the main step of Lemma 2.1 of the paper) -/
theorem Forms.Separates.exists_values (h : F.Separates) {ι : Type*} [Fintype ι] (v : ι → V)
    (e : I → ι → K) (he : ∀ i (c : ι → K), ∑ j, c j • v j = 0 → ∑ j, c j * e i j = 0) :
    ∃ x : V, ∀ i j, F.B i x (v j) = e i j := by
  classical
  let Φ : V →ₗ[K] (I × ι → K) := LinearMap.pi fun p => (F.B p.1).flip (v p.2)
  suffices hmem : (fun p => e p.1 p.2) ∈ LinearMap.range Φ by
    obtain ⟨x, hx⟩ := hmem
    exact ⟨x, fun i j => congrFun hx (i, j)⟩
  by_contra hne
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_le_ker_of_notMem hne
  let c : I → ι → K := fun i j => f (Pi.single (i, j) 1)
  have hfc : ∀ y : I × ι → K, f y = ∑ i, ∑ j, c i j * y (i, j) := fun y => by
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show Pi.single (i, j) (y (i, j)) = y (i, j) • (Pi.single (i, j) 1 : I × ι → K) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  have ha : (fun i => ∑ j, c i j • v j) = 0 := by
    by_contra hne'
    obtain ⟨x, hx⟩ := h _ hne'
    have h0 : f (Φ x) = 0 := hf' ⟨x, rfl⟩
    rw [hfc] at h0
    exact hx (by simpa [Φ, map_sum] using h0)
  exact hf ((hfc _).trans (Finset.sum_eq_zero fun i _ => he i (c i) (congrFun ha i)))

/-- **The extension property.** In an infinite space with (S) there are infinitely many vectors `x`
as in `P0128.Forms.Separates.exists_values`, because the set of all these vectors is a coset of a
subspace of finite index. (Corollary 2.2 (b) of the paper) -/
theorem Forms.Separates.infinite_values [Finite K] [Infinite V] (h : F.Separates) {ι : Type*}
    [Fintype ι] (v : ι → V) (e : I → ι → K)
    (he : ∀ i (c : ι → K), ∑ j, c j • v j = 0 → ∑ j, c j * e i j = 0) :
    {x : V | ∀ i j, F.B i x (v j) = e i j}.Infinite := by
  obtain ⟨x₀, hx₀⟩ := h.exists_values v e he
  -- there are infinitely many vectors `x` for which the values `Bᵢ(x, vⱼ)` are the same
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber fun (x : V) i j => F.B i x (v j)
  have hy' := Set.infinite_coe_iff.1 hy
  obtain ⟨x₁, hx₁⟩ := hy'.nonempty
  refine (hy'.image (f := fun x => x - x₁ + x₀) fun x _ x' _ hxx' => by simpa using hxx').mono ?_
  rintro _ ⟨x, hx, rfl⟩ i j
  have h₁ : F.B i x (v j) = F.B i x₁ (v j) := congrFun (congrFun (hx.trans hx₁.symm) i) j
  simp [h₁, hx₀]

variable (F) in
/-- The map `ev_A` of the paper for a subspace `A`: it maps a vector `x` to the family of the linear
maps `Bᵢ(x, ·)` on `A`. -/
def Forms.ev (A : Submodule K V) : V →ₗ[K] I → Dual K A :=
  LinearMap.pi fun i => A.subtype.dualMap ∘ₗ F.B i

variable (F) in
/-- **One axiom in place of infinitely many.** The axiom (S) is equivalent to the statement that for
every finite-dimensional subspace `A` and all linear maps `fᵢ` on `A` there is a vector `x` such
that `Bᵢ(x, a) = fᵢ(a)` for all `a ∈ A` and all `i`. It is enough to have this for all subspaces `A`
whose dimension is at most the number of forms. (Lemma 2.1 of the paper) -/
theorem Forms.separates_tfae : List.TFAE [F.Separates,
    ∀ A : Submodule K V, FiniteDimensional K A → Function.Surjective (F.ev A),
    ∀ A : Submodule K V, FiniteDimensional K A → finrank K A ≤ Fintype.card I →
      Function.Surjective (F.ev A)] := by
  classical
  tfae_have 1 → 2 := fun h A _ f => by
    let b := finBasis K A
    obtain ⟨x, hx⟩ := h.exists_values (fun j => (b j : V)) (fun i j => f i (b j)) fun i c hc => by
      have h0 : ∑ j, c j • b j = 0 := Subtype.ext (by simpa using hc)
      simpa using congrArg (f i) h0
    exact ⟨x, funext fun i => b.ext fun j => hx i j⟩
  tfae_have 2 → 3 := fun h A hA _ => h A hA
  tfae_have 3 → 1 := fun h a ha => by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ha
    let A := Submodule.span K (Set.range a)
    have hA : ∀ i, a i ∈ A := fun i => Submodule.subset_span ⟨i, rfl⟩
    -- a linear map on `A` that is not zero at `a j`
    obtain ⟨f, hf⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff K (⟨a j, hA j⟩ : A)).1
      fun h0 => hj (congrArg Subtype.val h0))
    obtain ⟨x, hx⟩ := h A (FiniteDimensional.span_of_finite K (Set.finite_range a))
      (finrank_range_le_card a) (Pi.single j f)
    refine ⟨x, ?_⟩
    have hx' : ∀ i, F.B i x (a i) = (Pi.single j f : I → Dual K A) i ⟨a i, hA i⟩ := fun i =>
      LinearMap.congr_fun (congrFun hx i) ⟨a i, hA i⟩
    rw [Finset.sum_congr rfl fun i _ => hx' i, Finset.sum_eq_single j (fun i _ hij => by
      rw [Pi.single_eq_of_ne hij, LinearMap.zero_apply]) (by simp), Pi.single_eq_same]
    exact hf
  tfae_finish

end Separates

/-! ### Isometric tuples -/

/-- The tuples `v` and `w` are isometric: they satisfy the same linear equations, and the forms have
the same values at their entries. In other words, there is an isomorphism between the subspaces that
they generate that maps `v` to `w` and preserves the forms. -/
structure Isometric (F : Forms K I V) (H : Forms K I W) {ι : Type*} [Fintype ι] (v : ι → V)
    (w : ι → W) : Prop where
  lin : ∀ c : ι → K, ∑ j, c j • v j = 0 ↔ ∑ j, c j • w j = 0
  form : ∀ i j k, F.B i (v j) (v k) = H.B i (w j) (w k)

namespace Isometric

variable {F : Forms K I V} {H : Forms K I W} {E : Forms K I X} {ι κ : Type*} [Fintype ι]
  [Fintype κ] {v : ι → V} {w : ι → W} {x : ι → X}

theorem refl (F : Forms K I V) (v : ι → V) : Isometric F F v v := ⟨fun _ => .rfl, fun _ _ _ => rfl⟩

theorem symm (h : Isometric F H v w) : Isometric H F w v :=
  ⟨fun c => (h.lin c).symm, fun i j k => (h.form i j k).symm⟩

theorem trans (h : Isometric F H v w) (h' : Isometric H E w x) : Isometric F E v x :=
  ⟨fun c => (h.lin c).trans (h'.lin c), fun i j k => (h.form i j k).trans (h'.form i j k)⟩

/-- The two tuples satisfy the same linear equations. -/
theorem sum_eq_sum_iff (h : Isometric F H v w) (c d : ι → K) :
    ∑ j, c j • v j = ∑ j, d j • v j ↔ ∑ j, c j • w j = ∑ j, d j • w j := by
  simpa [sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using h.lin (c - d)

/-- The forms have the same values at linear combinations. -/
theorem form_sum (h : Isometric F H v w) (i : I) (c d : ι → K) :
    F.B i (∑ j, c j • v j) (∑ j, d j • v j) = H.B i (∑ j, c j • w j) (∑ j, d j • w j) := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h.form]

omit [AddCommGroup W] [Module K W] in
private theorem sum_comp [DecidableEq ι] (f : κ → ι) (c : κ → K) (v : ι → V) :
    ∑ k, c k • v (f k) = ∑ j, (∑ k with f k = j, c k) • v j := by
  simp_rw [Finset.sum_smul]
  rw [← Finset.sum_fiberwise (g := f)]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k hk => ?_
  rw [(Finset.mem_filter.1 hk).2]

/-- Both tuples can be reindexed, and entries can be left out or repeated. -/
theorem comp (h : Isometric F H v w) (f : κ → ι) : Isometric F H (v ∘ f) (w ∘ f) where
  lin c := by
    classical
    simp only [Function.comp_apply, sum_comp f c]
    exact h.lin _
  form i j k := h.form i (f j) (f k)

/-- An injective linear map that preserves the forms maps every tuple to an isometric tuple. -/
theorem of_linearMap {G : V →ₗ[K] W} (hG : Function.Injective G)
    (hG' : ∀ i x y, H.B i (G x) (G y) = F.B i x y) (v : ι → V) : Isometric F H v (G ∘ v) where
  lin c := by
    simp only [Function.comp_apply, ← map_smul, ← map_sum]
    exact (map_eq_zero_iff G hG).symm
  form i j k := (hG' i _ _).symm

omit [AddCommGroup W] [Module K W] in
/-- A linear combination of a tuple and one more vector. -/
private theorem sum_elim_unit (c : ι ⊕ Unit → K) (v : ι → V) (b : V) :
    ∑ j, c j • (Sum.elim v fun _ : Unit => b) j =
      ∑ j, c (Sum.inl j) • v j + c (Sum.inr ()) • b := by
  simp

/-- An equation for `b` can be solved for `b`. -/
private theorem sum_add_smul_eq_zero_iff (c : ι → K) {d : K} (hd : d ≠ 0) (v : ι → V) (b : V) :
    ∑ j, c j • v j + d • b = 0 ↔ b = ∑ j, (-d⁻¹ * c j) • v j := by
  simp_rw [mul_smul, ← Finset.smul_sum]
  rw [neg_smul, eq_neg_iff_add_eq_zero, ← smul_eq_zero_iff_right (inv_ne_zero hd), smul_add,
    inv_smul_smul₀ hd, add_comm]

/-- Suppose that the tuples `v` and `w` are isometric, and that `b` and `c` satisfy the same linear
equations together with `v` and `w`, respectively, and have the same values of the forms with their
entries. Then the longer tuples `(v, b)` and `(w, c)` are isometric. -/
theorem elim_unit (h : Isometric F H v w) {b : V} {c : W}
    (h₁ : ∀ i j, H.B i c (w j) = F.B i b (v j))
    (h₂ : ∀ d : ι → K, b = ∑ j, d j • v j ↔ c = ∑ j, d j • w j) :
    Isometric F H (Sum.elim v fun _ : Unit => b) (Sum.elim w fun _ : Unit => c) := by
  refine ⟨fun d => ?_, ?_⟩
  · rw [sum_elim_unit, sum_elim_unit]
    by_cases h0 : d (Sum.inr ()) = 0
    · simpa [h0] using h.lin fun j => d (Sum.inl j)
    · rw [sum_add_smul_eq_zero_iff _ h0, sum_add_smul_eq_zero_iff _ h0]
      exact h₂ _
  · rintro i (j | j) (k | k)
    · exact h.form i j k
    · simp only [Sum.elim_inl, Sum.elim_inr]
      rw [F.swap, H.swap, h₁]
    · exact (h₁ i k).symm
    · exact (F.alt i b).trans (H.alt i c).symm

/-- Suppose that the tuples `v` and `w` are isometric and that the second space is infinite and
satisfies (S). If `b` is a vector of the first space that is no linear combination of `v`, then
there are infinitely many vectors `c` of the second space such that the longer tuples `(v, b)` and
`(w, c)` are isometric. -/
theorem infinite_extend [Finite K] [Fintype I] [Infinite W] (hH : H.Separates)
    (h : Isometric F H v w) {b : V} (hb : ¬ ∃ d : ι → K, b = ∑ j, d j • v j) :
    {c : W | Isometric F H (Sum.elim v fun _ : Unit => b)
      (Sum.elim w fun _ : Unit => c)}.Infinite := by
  -- take a vector with the right values that is no linear combination of `w`
  have hinf := hH.infinite_values w (fun i j => F.B i b (v j)) fun i c hc => by
    have h0 : F.B i b (∑ j, c j • v j) = 0 := by rw [(h.lin c).2 hc, map_zero]
    simpa [map_sum] using h0
  have hfin : (Set.range fun d : ι → K => ∑ j, d j • w j).Finite := Set.finite_range _
  refine (hinf.sdiff hfin).mono ?_
  rintro c ⟨hc, hc'⟩
  exact h.elim_unit hc fun d =>
    ⟨fun hd => (hb ⟨d, hd⟩).elim, fun hd => (hc' ⟨d, hd.symm⟩).elim⟩

/-- **The one-step extension.** Suppose that the tuples `v` and `w` are isometric and that the
second space is infinite and satisfies (S). Then for every vector `b` of the first space there is a
vector `c` of the second one such that the longer tuples `(v, b)` and `(w, c)` are isometric. (the
proof of Proposition 3.2 of the paper) -/
theorem exists_extend [Finite K] [Fintype I] [Infinite W] (hH : H.Separates)
    (h : Isometric F H v w) (b : V) :
    ∃ c : W, Isometric F H (Sum.elim v fun _ : Unit => b) (Sum.elim w fun _ : Unit => c) := by
  by_cases hb : ∃ d : ι → K, b = ∑ j, d j • v j
  · -- if `b` is a linear combination of `v`, take the same linear combination of `w`
    obtain ⟨d, rfl⟩ := hb
    refine ⟨∑ j, d j • w j, h.elim_unit (fun i j => ?_) fun c => h.sum_eq_sum_iff d c⟩
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h.form]
  · exact (h.infinite_extend hH hb).nonempty

/-- **Extension by a finite tuple.** Suppose that the tuples `v` and `w` are isometric and that the
second space is infinite and satisfies (S). Then for every finite tuple `y` of the first space there
is a tuple `z` of the second one such that `(v, y)` and `(w, z)` are isometric. -/
theorem exists_extend_tuple [Finite K] [Fintype I] [Infinite W] (hH : H.Separates)
    (h : Isometric F H v w) (y : κ → V) :
    ∃ z : κ → W, Isometric F H (Sum.elim v y) (Sum.elim w z) := by
  suffices key : ∀ (n : ℕ) (y : Fin n → V),
      ∃ z : Fin n → W, Isometric F H (Sum.elim v y) (Sum.elim w z) by
    let e := Fintype.equivFin κ
    obtain ⟨z, hz⟩ := key _ (y ∘ e.symm)
    refine ⟨z ∘ e, ?_⟩
    have := hz.comp (Sum.map id e)
    rwa [Sum.elim_comp_map, Sum.elim_comp_map, Function.comp_assoc, e.symm_comp_self] at this
  intro n
  induction n with
  | zero =>
    intro y
    refine ⟨Fin.elim0, ?_⟩
    have := h.comp (Sum.elim id Fin.elim0)
    rwa [show v ∘ Sum.elim id Fin.elim0 = Sum.elim v y by ext (j | j); exacts [rfl, j.elim0],
      show w ∘ Sum.elim id Fin.elim0 = Sum.elim w Fin.elim0 by
        ext (j | j); exacts [rfl, j.elim0]] at this
  | succ n ih =>
    intro y
    obtain ⟨z, hz⟩ := ih (y ∘ Fin.castSucc)
    obtain ⟨c, hc⟩ := hz.exists_extend hH (y (Fin.last n))
    let r : ι ⊕ Fin (n + 1) → (ι ⊕ Fin n) ⊕ Unit :=
      Sum.elim (Sum.inl ∘ Sum.inl) (Fin.snoc (Sum.inl ∘ Sum.inr) (Sum.inr ()))
    refine ⟨Fin.snoc z c, ?_⟩
    convert hc.comp r using 1
    · ext (j | j)
      · rfl
      · induction j using Fin.lastCases <;> simp [r]
    · ext (j | j)
      · rfl
      · induction j using Fin.lastCases <;> simp [r]

/-- If two tuples are isometric, then some linear map maps the first one to the second one. -/
theorem exists_linearMap (h : Isometric F H v w) : ∃ T : V →ₗ[K] W, ∀ j, T (v j) = w j := by
  classical
  let A := Fintype.linearCombination K v
  let C := Fintype.linearCombination K w
  -- define the map on the span of `v` with a linear section `s` of `A`, and extend it
  obtain ⟨s, hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨T, hT⟩ := (C ∘ₗ s).exists_extend
  refine ⟨T, fun j => ?_⟩
  let e : ι → K := Pi.single j 1
  have hA : A (s (A.rangeRestrict e) - e) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val (LinearMap.congr_fun hs (A.rangeRestrict e))
  calc T (v j) = T (A e) := by simp [A, e]
    _ = C (s (A.rangeRestrict e)) := LinearMap.congr_fun hT (A.rangeRestrict e)
    _ = C e := by rw [← sub_eq_zero, ← map_sub]; exact (h.lin _).1 hA
    _ = w j := by simp [C, e]

end Isometric

end P0128
