module

public import Formalized.P0021.Field.Purity
public import Formalized.P0021.Subsets.Sorts
import Formalized.P0021.OneVariable
import Formalized.P0021.Vanishing

/-!
# A definable copy of the field is strongly minimal

Let `M` be a strongly minimal structure whose elements are points of a power of the algebraically
closed valued field `K`, and whose relations are definable in `K`. Let `F` be a field that is a sort
of `M`, and let `e` be an isomorphism from `F` onto `K` that is definable in `K`. We prove that `F`
is a strongly minimal sort of `M` (`P0021.isMinimalSort`), and that the algebraic closure in `M` of
elements of `F` is contained in the algebraic closure in the field (`P0021.algebraicFibres`). So `M`
induces only the structure of a field on `F`, by `P0021.definable_ring_of_isDefinableSetOver`.

*Proof.* A definable subset of `K ^ 2` with finite fibres over the first coordinate lies on a curve
(`P0021.exists_vanishing_of_finite`). This gives the second statement. For the first one we choose
for every element of `F` a finite nonempty set of representatives, which are tuples of elements of
`M`. Almost all elements of `M` occur as a given coordinate of the representatives of only finitely
many elements of `F` (`P0021.finite_infinite_fibres`), because a curve contains only finitely many
lines. An infinite subset of `F` that is definable in `M` and bounded in `K` would have infinitely
many disjoint translates. Almost all elements of `M` occur as the same coordinate of representatives
for infinitely many of these translates, and this is a contradiction (`P0021.finite_of_bounded`).
But of two complementary definable subsets of `K` one is bounded.
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language TauCeti

universe u u' v' w' w

namespace P0021

/-! ### Curves of bounded degree -/

/-- A polynomial that is given by the family of its coefficients, as an element of the ring of
polynomials. -/
theorem exists_mvPolynomial_eval_eq {F : Type*} [Field F] [Infinite F] {D : ℕ}
    {p : (Fin 2 → Fin (D + 1)) → F} (hp : p ≠ 0) : ∃ P : MvPolynomial (Fin 2) F,
      P ≠ 0 ∧ P.totalDegree ≤ 2 * D ∧ ∀ z, MvPolynomial.eval z P = pol p z := by
  have h (z : Fin 2 → F) : MvPolynomial.eval z (∑ ν, MvPolynomial.C (p ν) *
      ∏ i, MvPolynomial.X i ^ (ν i : ℕ)) = pol p z := by simp [pol]
  refine ⟨_, fun h₀ => ?_, ?_, h⟩
  · obtain ⟨z, -, hz⟩ := exists_forall_pol_ne_zero (fun _ : Unit => p) fun _ => hp
    exact hz () (by rw [← h, h₀, map_zero])
  · refine MvPolynomial.totalDegree_finsetSum_le fun ν _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ D fun i _ => ?_).trans (by simp)
    rw [MvPolynomial.totalDegree_X_pow]
    exact Fin.is_le _

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K]

/-- A definable family of subsets of `K ^ 2` with finite fibres over the first coordinate lies on
curves of bounded degree. -/
theorem exists_vanishing_of_finite {X : Type*} [PlotSpace valLang K X] [IsSort valLang K X]
    {T : X → Set (Fin 2 → K)} (hT : Def[K] T) (hfin : ∀ c a, {z | z ∈ T c ∧ z 0 = a}.Finite) :
    ∃ D : ℕ, ∀ c, ∃ p : (Fin 2 → Fin (D + 1)) → K, p ≠ 0 ∧ ∀ z ∈ T c, pol p z = 0 := by
  obtain ⟨n, π, hπ, hπ'⟩ := IsSort.exists_param valLang K X
  obtain ⟨D, hD⟩ := exists_vanishing_all (hT.comp hπ')
  refine ⟨D, hπ.forall.2 fun c => ?_⟩
  have h₀ : ¬ BoxOn Finset.univ (T (π c)) := by
    rintro ⟨a, ρ, hρ, h⟩
    refine (infinite_ball (a 1) hρ) (((hfin (π c) (a 0)).image fun z => z 1).subset
      fun y hy => ?_)
    obtain ⟨x, hx, h'⟩ := h ![a 0, y] fun i _ => by
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using pos_iff_ne_zero.2 hρ
      · rw [Subsingleton.elim i 0]
        exact hy
    exact ⟨x, ⟨hx, h' 0 (Finset.mem_univ _)⟩, h' 1 (Finset.mem_univ _)⟩
  obtain ⟨p, hp, -, h⟩ := hD Finset.univ c h₀
  exact ⟨p, hp, h⟩

/-! ### The copy of the field -/

variable {L' : Language.{u', v'}} {M : Type w'} [L'.Structure M] [PlotSpace valLang K M]
  [IsSort valLang K M] [IsInduced K L' M] {F : Type w} [Field F] [PlotSpace L' M F]
  [DefinableFieldSort L' M F] [PlotSpace valLang K F] [IsSort valLang K F] [CommonSort K L' M F]
  {e : F ≃+* K}

omit [IsAlgClosed K] [IsSort valLang K M] [IsInduced K L' M] [Field F] [PlotSpace L' M F]
  [DefinableFieldSort L' M F] [CommonSort K L' M F] in
theorem def_symm {F : Type w} [PlotSpace valLang K F] [IsSort valLang K F] {e : F ≃ K}
    (he : Def[K] e) : Def[K] e.symm := by
  refine .of_graph_sort ((congrArg Def[K] (funext fun p => propext ?_)).mp
    (DefinableOver.eq_sort (f := fun p : K × F => e p.2) (g := fun p => p.1) (he.comp .snd) .fst))
  rw [e.symm_apply_eq, eq_comm]

omit [DefinableFieldSort L' M F] in
/-- The algebraic closure in `M` of elements of `F` is the algebraic closure in the field. -/
theorem algebraicFibres (he : Def[K] e) : AlgebraicFibres L' M F := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  have _ : Infinite F := .of_injective e.symm e.symm.injective
  intro n W hW hfin
  have he' : Def[K] e.symm := def_symm (e := e.toEquiv) he
  have h₁ : Def[K] fun q : (Fin n → M) × (Fin 2 → F) => q.2 ∈ W q.1 :=
    def_of_definable (L' := L') (.mem (hW.comp .fst) .snd)
  obtain ⟨D, hD⟩ := exists_vanishing_of_finite
    (T := fun c => {z : Fin 2 → K | (fun i => e.symm (z i)) ∈ W c})
    (.ofPred (h₁.comp (g := fun q : (Fin n → M) × (Fin 2 → K) => (q.1, fun i => e.symm (q.2 i)))
      (.prodMk .fst (.pi fun i => he'.comp (.comp (.apply i) .snd))))) fun c a => by
        refine ((hfin c (e.symm a)).image fun z i => e (z i)).subset ?_
        rintro z ⟨hz, rfl⟩
        exact ⟨_, ⟨hz, rfl⟩, by simp⟩
  refine ⟨2 * D, fun c => ?_⟩
  obtain ⟨p, hp, h⟩ := hD c
  obtain ⟨P, hP, hPD, hP'⟩ := exists_mvPolynomial_eval_eq (p := fun ν => e.symm (p ν)) fun h₀ =>
    hp (funext fun ν => by simpa using congrFun h₀ ν)
  refine ⟨P, hP, hPD, fun z hz => ?_⟩
  have h₂ := h (fun i => e (z i)) (by simpa using hz)
  have h₃ := map_pol (e.symm : K →+* F) p fun i => e (z i)
  rw [h₂, map_zero] at h₃
  rw [hP', h₃]
  simp

omit [DefinableFieldSort L' M F] in
/-- Let `A x`, for `x` in `F`, be finite sets of tuples of elements of `M` that are definable in
`M`. Then the points `(e x, y)` lie on a curve, where `y` is a given coordinate of a given element
of a tuple in `A x`. -/
theorem exists_curve {n : ℕ} {emb : M → Fin n → K} (hemb : Def[K] emb) (he : Def[K] e) {m : ℕ}
    {A : F → Set (Fin m → M)} (hA : L'.DefinableOver (univ : Set M) A) (hfin : ∀ x, (A x).Finite)
    (i : Fin m) (l : Fin n) : ∃ (D : ℕ) (p : (Fin 2 → Fin (D + 1)) → K), p ≠ 0 ∧
      ∀ x, ∀ u ∈ A x, pol p ![e x, emb (u i) l] = 0 := by
  have he' : Def[K] e.symm := def_symm (e := e.toEquiv) he
  have h₁ : Def[K] fun q : F × (Fin m → M) => q.2 ∈ A q.1 :=
    def_of_definable (L' := L') (.mem (hA.comp .fst) .snd)
  obtain ⟨D, hD⟩ := exists_vanishing_of_finite (X := Fin 0 → K)
    (T := fun _ => {z : Fin 2 → K | ∃ u, u ∈ A (e.symm (z 0)) ∧ emb (u i) l = z 1})
    (.ofPred (.exists_sort (.and (h₁.comp (g := fun q : ((Fin 0 → K) × (Fin 2 → K)) × (Fin m → M)
      => (e.symm (q.1.2 0), q.2)) (by fun_prop)) (by fun_prop)))) fun c a => by
        refine ((hfin (e.symm a)).image fun u => ![a, emb (u i) l]).subset ?_
        rintro z ⟨⟨u, hu, hz⟩, rfl⟩
        exact ⟨u, hu, by ext j; fin_cases j <;> simp [hz]⟩
  obtain ⟨p, hp, h⟩ := hD default
  exact ⟨D, p, hp, fun x u hu => h _ ⟨u, by simpa using hu, rfl⟩⟩

omit [Field K] [ValuedField K] [IsAlgClosed K] in
theorem update_zero_eq (x y t : K) : Function.update ![x, y] 0 t = ![t, y] := by
  ext j
  fin_cases j <;> simp

omit [ValuedField K] in
/-- A curve contains only finitely many lines that are parallel to the first axis. -/
theorem finite_lines {D : ℕ} {p : (Fin 2 → Fin (D + 1)) → K} (hp : p ≠ 0) :
    {y | {x | pol p ![x, y] = 0}.Infinite}.Finite := by
  have _ : Infinite K := IsAlgClosed.instInfinite
  obtain ⟨z, -, hz⟩ := exists_forall_pol_ne_zero (fun _ : Unit => p) fun _ => hp
  refine (finite_update_eq_zero p z 1 ⟨z 1, by simpa using hz ()⟩).subset fun y hy => ?_
  by_contra h
  refine hy ((finite_update_eq_zero p ![z 0, y] 0 ⟨z 0, fun h' => h ?_⟩).subset fun x hx => ?_)
  · refine (congrArg (fun w => pol p w = 0) ?_).mp h'
    ext j
    fin_cases j <;> simp
  · rw [mem_ofPred_eq, update_zero_eq]
    exact hx

omit [DefinableFieldSort L' M F] in
/-- Let `A x`, for `x` in `F`, be finite sets of tuples of elements of `M` that are definable in
`M`, and let `i` be a coordinate. For almost all `a` in `M` there are only finitely many `x` such
that `a` is the `i`-th coordinate of a tuple in `A x`. -/
theorem finite_infinite_fibres {n : ℕ} {emb : M → Fin n → K} (hemb : Def[K] emb)
    (hinj : Function.Injective emb) (he : Def[K] e) {m : ℕ} {A : F → Set (Fin m → M)}
    (hA : L'.DefinableOver (univ : Set M) A) (hfin : ∀ x, (A x).Finite) (i : Fin m) :
    {a : M | {x | ∃ u ∈ A x, u i = a}.Infinite}.Finite := by
  choose D p hp h using fun l => exists_curve hemb he hA hfin i l
  refine ((Finite.pi' fun l => finite_lines (hp l)).preimage hinj.injOn).subset fun a ha l => ?_
  refine (ha.image e.injective.injOn).mono ?_
  rintro _ ⟨x, ⟨u, hu, rfl⟩, rfl⟩
  exact h l x u hu

omit [DefinableFieldSort L' M F] in
/-- In a family of subsets of `F` that is definable in `M` the number of elements of the finite
members is bounded. -/
theorem exists_forall_encard_le (he : Def[K] e) {X : Type*} [PlotSpace L' M X]
    [PlotSpace valLang K X] [CommonSort K L' M X] [IsSort valLang K X] {S : X → Set F}
    (hS : L'.DefinableOver (univ : Set M) S) :
    ∃ N : ℕ, ∀ c, (S c).Finite → (S c).encard ≤ N := by
  have he' : Def[K] e.symm := def_symm (e := e.toEquiv) he
  have h₁ : Def[K] fun q : X × F => q.2 ∈ S q.1 :=
    def_of_definable (L' := L') (.mem (hS.comp .fst) .snd)
  obtain ⟨N, hN⟩ := exists_ball_K (S := fun c => {y : K | e.symm y ∈ S c})
    (.ofPred (h₁.comp (g := fun q : X × K => (q.1, e.symm q.2)) (by fun_prop)))
  refine ⟨N, fun c hc => ?_⟩
  rcases hN c with h | ⟨x, -, ρ, hρ, h⟩
  · refine (encard_le_encard (t := e.symm '' {y : K | e.symm y ∈ S c}) fun x hx => ?_).trans
      ((encard_image_le _ _).trans h)
    exact ⟨e x, by simpa using hx, by simp⟩
  · exact absurd ((hc.preimage e.symm.injective.injOn).subset fun y hy => h y hy)
      (infinite_ball x hρ)

/-- A subset of `F` that is definable in `M` and bounded as a subset of `K` is finite. Otherwise it
has infinitely many disjoint translates. Infinitely many of them contain almost all elements of `M`
as values of the same coordinate of their representatives, which contradicts
`P0021.finite_infinite_fibres`. -/
theorem finite_of_bounded [IsMinimalSort L' M M] {n : ℕ} {emb : M → Fin n → K} (hemb : Def[K] emb)
    (hinj : Function.Injective emb) (he : Def[K] e) {S : Set F}
    (hS : L'.IsDefinableSetOver (univ : Set M) S) {ρ : Γ K} (hρ : ∀ x ∈ S, v (e x) ≤ ρ) :
    S.Finite := by
  by_contra hinf
  have _ : Infinite M := IsMinimalSort.infinite L' M
  -- finitely many representatives for every element
  obtain ⟨m, π, hπ, hπ'⟩ := IsSort.exists_param L' M F
  obtain ⟨A, N₀, hA, hA'⟩ := exists_finite_choice_sort (L := L') (M := M)
    (S := fun x : F => {u : Fin m → M | π u = x}) (.ofPred (.eq_sort (hπ'.comp .snd) .fst))
  have hAfin (x : F) : (A x).Finite := finite_of_encard_le_coe (hA' x).2.1
  let B (i : Fin m) (a : M) : Set F := {x | ∃ u ∈ A x, u i = a}
  have hB (i : Fin m) : L'.DefinableOver (univ : Set M) (B i) :=
    .ofPred (.exists_sort (.and (by fun_prop) (by fun_prop)))
  choose N hN using fun i => exists_forall_encard_le he (hB i)
  -- disjoint translates
  obtain ⟨t, ht, htρ⟩ : ∃ t : K, 1 < v t ∧ ρ < v t := by
    obtain ⟨γ, hγ⟩ := exists_one_lt (K := K)
    obtain ⟨t, ht⟩ := v_surjective (max ρ 1 * γ)
    have h₁ : max ρ 1 < v t := by
      rw [ht]
      exact lt_mul_of_one_lt_right (zero_lt_one.trans_le (le_max_right _ _)) hγ
    exact ⟨t, (le_max_right _ _).trans_lt h₁, (le_max_left _ _).trans_lt h₁⟩
  let T (j : ℕ) : Set F := {x | x - e.symm (t ^ (j + 1)) ∈ S}
  have hTd (j : ℕ) : L'.IsDefinableSetOver (univ : Set M) (T j) :=
    DefinableOver.comp hS (g := fun x => x - e.symm (t ^ (j + 1)))
      (.field_sub .id (.const_sort _))
  have hTinf (j : ℕ) : (T j).Infinite := by
    refine ((show S.Infinite from hinf).image
      (add_left_injective (e.symm (t ^ (j + 1)))).injOn).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    simpa [T] using hx
  have hTdisj {j j' : ℕ} (h : j < j') {x : F} (hx : x ∈ T j) : x ∉ T j' := by
    intro hx'
    have h₁ : v (e x - t ^ (j + 1)) ≤ ρ := by simpa using hρ _ hx
    have h₂ : v (e x - t ^ (j' + 1)) ≤ ρ := by simpa using hρ _ hx'
    have h₃ : v (t ^ (j + 1)) < v (t ^ (j' + 1)) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_right₀ ht (Nat.succ_lt_succ h)
    have h₄ : v (t ^ (j' + 1) - t ^ (j + 1)) ≤ ρ := by
      have h₅ := (v (K := K)).map_sub_le h₁ h₂
      rwa [sub_sub_sub_cancel_left] at h₅
    rw [(v (K := K)).map_sub_eq_of_lt_left h₃, map_pow] at h₄
    exact (h₄.trans_lt htρ).not_ge (le_self_pow₀ ht.le (Nat.succ_ne_zero _))
  have key (j : ℕ) : ∃ i, ∀ᶠ a in cofinite, ∃ x ∈ T j, x ∈ B i a := by
    by_contra h
    rw [not_exists] at h
    -- otherwise all coordinates have only finitely many values
    have h' (i : Fin m) : {a | ∃ x ∈ T j, x ∈ B i a}.Finite := by
      have h₁ := (IsMinimalSort.eventually_or (L := L') (M := M)
        (P := fun a => ∃ x ∈ T j, x ∈ B i a) (.exists_sort (.and ((hTd j).comp .snd)
          (.mem ((hB i).comp .fst) .snd)))).resolve_left (h i)
      simpa using h₁
    refine hTinf j (((Finite.pi' h').image π).subset fun x hx => ?_)
    obtain ⟨u, hu⟩ := (hA' x).2.2 (hπ x)
    exact ⟨u, fun i => ⟨x, hx, u, hu, rfl⟩, (hA' x).1 hu⟩
  choose i hi using key
  -- the same coordinate for infinitely many translates
  obtain ⟨i₀, hi₀⟩ := Finite.exists_infinite_fiber i
  obtain ⟨J, hJ, hcard⟩ := (infinite_coe_iff.1 hi₀).exists_subset_card_eq (N i₀ + 1)
  have h₂ : ∀ᶠ a in cofinite, (B i₀ a).Finite :=
    finite_infinite_fibres hemb hinj he hA hAfin i₀
  obtain ⟨a, ha, ha'⟩ := (h₂.and ((eventually_all_finset J).2 fun j hj =>
    (show i j = i₀ from hJ hj) ▸ hi j)).exists
  choose! x hx hx' using ha'
  have hxJ : InjOn x J := by
    intro j hj j' hj' h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h₃ | h₃
    · exact hTdisj h₃ (hx j hj) (h ▸ hx j' hj')
    · exact hTdisj h₃ (hx j' hj') (h ▸ hx j hj)
  have h₄ : (x '' J).encard ≤ N i₀ := by
    refine (encard_le_encard ?_).trans (hN i₀ a ha)
    rintro _ ⟨j, hj, rfl⟩
    exact hx' j hj
  rw [hxJ.encard_image, encard_coe_eq_coe_finsetCard, hcard] at h₄
  exact absurd h₄ (by exact_mod_cast Nat.not_succ_le_self _)

/-- Every subset of `F` that is definable in `M` is finite, or its complement is. -/
theorem finite_or_finite_compl [IsMinimalSort L' M M] {n : ℕ} {emb : M → Fin n → K}
    (hemb : Def[K] emb) (hinj : Function.Injective emb) (he : Def[K] e) {S : Set F}
    (hS : L'.IsDefinableSetOver (univ : Set M) S) : S.Finite ∨ Sᶜ.Finite := by
  have he' : Def[K] e.symm := def_symm (e := e.toEquiv) he
  have h₁ : DefSet[K] {y : K | e.symm y ∈ S} :=
    (def_of_definable (L' := L') hS).comp he'
  obtain ⟨ρ, h | h⟩ := exists_annulus_top h₁
  · refine .inr (finite_of_bounded hemb hinj he (ρ := ρ) (.not hS) fun x hx => ?_)
    exact not_lt.1 fun h' => hx (by simpa using h _ h')
  · refine .inl (finite_of_bounded hemb hinj he (ρ := ρ) hS fun x hx => ?_)
    exact not_lt.1 fun h' => h _ h' (by simpa using hx)

/-- **The copy of the field is strongly minimal.** -/
theorem isMinimalSort [IsMinimalSort L' M M] {n : ℕ} {emb : M → Fin n → K} (hemb : Def[K] emb)
    (hinj : Function.Injective emb) (he : Def[K] e) :
    IsMinimalSort L' M F where
  infinite :=
    have _ : Infinite K := IsAlgClosed.instInfinite
    .of_injective e.symm e.symm.injective
  exists_encard_le_or_pi {m S} hS := by
    have hSc : L'.DefinableOver (univ : Set M) fun c => (S c)ᶜ :=
      .set_iff.2 (DefinableOver.set_iff.1 hS).not
    obtain ⟨N₁, h₁⟩ := exists_forall_encard_le he hS
    obtain ⟨N₂, h₂⟩ := exists_forall_encard_le he hSc
    refine ⟨max N₁ N₂, fun c => ?_⟩
    refine (finite_or_finite_compl hemb hinj he (hS.isDefinableSetOver (.const_univ c))).imp
      (fun h => (h₁ c h).trans ?_) fun h => (h₂ c h).trans ?_
    · exact_mod_cast le_max_left _ _
    · exact_mod_cast le_max_right _ _

end P0021
