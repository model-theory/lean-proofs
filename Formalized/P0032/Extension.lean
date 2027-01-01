module

public import Formalized.P0032.CodedAction
public import Formalized.P0032.LimitType
public import Formalized.P0032.OneAction
public import Formalized.Common.PeanoElementary
public import Formalized.Common.Resplendent

/-!
# P0032: the extension step

This file contains the proof of Proposition 5.3 of the paper (`P0032.exists_extends`). Let `S` be a
stage of level `n`, let `g` be an automorphism that agrees with the automorphism `B(Zₙ)⁻¹ A(Zₙ)` of
`S` on the submodel of `S`, and let `x ∈ M`. Then there is a stage of level `n + 1` that extends
`S`, contains `x`, and whose automorphism maps `x` to `g x`.

The main step is Step 3 of the proof in the paper. The sentences for the action `A` and for the
action `B` have consequences without new symbols, and for finitely many of them a common element `v`
can be found in `M` itself: we take `v = A(Zₙ) b` for almost any `b` in the sense of the
ultrafilter. By recursive saturation there is a `v` for all consequences, and by resplendence the
two actions exist on `M` (`FFL.FirstOrder.Arithmetic.exists_common_marks`). The paper finds the
nonstandard element `dₙ` together with `v`. Here we do this step for every standard number `ν` in
the place of `dₙ` (`P0032.exists_marks_of_natCast`), and then we go over to a nonstandard number
(`P0032.exists_nonstandard_codes`).
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0032

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Only the entries of `c` with numbers below `ν` are important. -/
theorem IsCodedExtension.congr_code {A : Bool} {T : M → Prop} {n : ℕ} {v ν c c' x : M}
    {d : Fin n → M} (h : IsCodedExtension A T n v ν c x d)
    (hc : ∀ w < ν, znth c' w = znth c w) : IsCodedExtension A T n v ν c' x d where
  toIsCodedAction := h.toIsCodedAction
  old m w hm hw hmw := by rw [hc w hw, hc _ hmw, h.old m w hm hw hmw]
  fixes := h.fixes
  fixes_new := h.fixes_new
  meet := h.meet

/-! ### One action -/

/-- The extension of one of the two actions on a suitable model, as a property of one subset and of
some elements. The type of these elements is the limit of the types of elements of `M`. -/
theorem exists_isCodedExtension {S : StageData M} {n : ℕ} (hS : IsStage S n) (A : Bool)
    {U : Ultrafilter M} {x : M} (hU : IsLimitType U S.carrier x) (ν : ℕ) {c : M}
    (hcC : c ∈ S.carrier) (hc : ∀ w < ν, znth c (w : M) = S.word w) :
    ∃ (N : MarkedModel) (w : Fin (n + 4) → N), (∀ i, IsCodedExtension A (N.mark i) n (w 0) (w 1)
      (w 2) (w 3) fun j ↦ w j.succ.succ.succ.succ) ∧
      ∀ φ : ArithmeticSemisentence (n + 4), N ⊧/w φ →
        ∀ᶠ v in U.map ((centre (S.act A) n : aut M) : Equiv.Perm M),
          M ⊧/(v :> (ν : M) :> c :> x :> fun i : Fin n ↦ S.depth i) φ := by
  obtain ⟨N, _, _, j, f, u, hj, hf, hfn, hold, hfix, htype⟩ :=
    exists_extension_of_action (hS.isHeisenberg A) (fun i hi g ↦ hS.act_of_le A hi g) U
  refine ⟨⟨N, fun _ ↦ graphMark f⟩, (((centre f (n + 1) : aut N) : Equiv.Perm N) u :> (ν : N) :>
    j c :> u :> fun i : Fin n ↦ j (S.depth i)), fun _ ↦ ⟨isCodedAction_graphMark hf hfn ν,
      fun m w hm hw hmw ↦ ?_, fun i g t ht ↦ ?_, fun g t ht ↦ ?_, ?_⟩, fun φ hφ ↦ ?_⟩
  · -- the old action on the orbit
    obtain ⟨m, rfl⟩ := eq_nat_of_lt_nat hm
    obtain ⟨w, rfl⟩ := eq_nat_of_lt_nat hw
    change ⟪⟪(A.toNat : N), (m : N)⟫, (w : N)⟫ + 1 < (ν : N) at hmw
    change app (graphMark f) (m : N) (znth (j c) (w : N)) =
      znth (j c) (⟪⟪(A.toNat : N), (m : N)⟫, (w : N)⟫ + 1)
    have h₁ : ⟪⟪(A.toNat : N), (m : N)⟫, (w : N)⟫ + 1 =
        ((Nat.pair (Nat.pair A.toNat m) w + 1 : ℕ) : N) := by
      push_cast
      rw [coe_pair_eq_pair_coe, coe_pair_eq_pair_coe]
    rw [h₁] at hmw ⊢
    have hw' : w < ν := Nat.cast_lt.mp hw
    have hcode {w : ℕ} (hw : w < ν) : znth (j c) (w : N) = j (S.word w) := by
      rw [← hj.map_natCast, ← hj.map_znth, hc w hw]
    have hnum (m : ℕ) (t : M) : ((letterNum f m : aut N) : Equiv.Perm N) (j t) =
        j (((letterNum (S.act A) m : aut M) : Equiv.Perm M) t) := by
      unfold letterNum
      rcases Encodable.decode₂ Letter m with _ | ⟨⟨i, g⟩, b⟩
      · rfl
      · cases b with
        | true => exact hold i g t
        | false =>
          change ((f i g : aut N) : Equiv.Perm N)⁻¹ (j t) =
            j (((S.act A i g : aut M) : Equiv.Perm M)⁻¹ t)
          rw [Equiv.Perm.inv_eq_iff_eq, hold]
          simp
    rw [hcode hw', hcode (by exact_mod_cast hmw), ← app_graphMark, hnum, S.word_succ,
      Nat.unpair_pair, S.letter_pair]
  · exact ((app_graphMark f _ _).symm.trans (by rw [letterVal_true])).trans
      (apply_of_mem_stab (hfix i i.2 g _ (hS.fixes A i.2 g)) ht)
  · obtain ⟨t, rfl⟩ := eq_nat_of_le_nat ht
    exact (app_graphMark f _ _).symm.trans (aut_natCast (letterNum f _).2 t)
  · exact appCentre_eq (app_graphMark f) (n + 1) u
  · -- the type of the elements
    let t : Fin (n + 2) → M := (ν : M) :> c :> fun i : Fin n ↦ S.depth i
    have ht (i) : t i ∈ S.carrier := by
      cases i using Fin.cases with
      | zero => exact natCast_mem_scl _ ν
      | succ i =>
        cases i using Fin.cases with
        | zero => exact hcC
        | succ i => exact hS.depth_mem i.2
    let ψ : ArithmeticSemisentence (n + 2 + 2) :=
      φ ⇜ (#1 :> #2 :> #3 :> #0 :> fun i : Fin n ↦ #i.succ.succ.succ.succ)
    have hψ {K : Type} [ORingStructure K] (a b p q : K) (s : Fin n → K) :
        K ⊧/(a :> b :> p :> q :> s) ψ ↔ K ⊧/(b :> p :> q :> a :> s) φ := by
      rw [Semiformula.eval_substs]
      refine iff_of_eq (congrArg (fun e ↦ K ⊧/e φ) (funext fun i ↦ ?_))
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i => cases i using Fin.cases <;> rfl
    have hjt : (j ∘ t : Fin (n + 2) → N) = (ν : N) :> j c :> fun i : Fin n ↦ j (S.depth i) := by
      funext i
      cases i using Fin.cases with
      | zero => exact hj.map_natCast ν
      | succ i => cases i using Fin.cases <;> rfl
    have h₁ := (htype t ψ).mp (by
      rw [hjt]
      exact (hψ _ _ _ _ _).mpr hφ)
    refine (h₁.and hU.eventually_mem).mono fun b ⟨hb, hbC⟩ ↦ (hψ x _ _ _ _).mp ?_
    refine (hU.eval_iff _ (fun i ↦ ?_) ψ).mpr hb
    cases i using Fin.cases with
    | zero => exact (S.preserves_centre A n b).mpr hbC
    | succ i => exact ht i

/-! ### Both actions -/

variable [Countable M]

/-- For every standard number `ν` there are predicates on `M` that code the two actions up to `ν`,
with a common element `v`. -/
theorem exists_marks_of_natCast (hM : RecursivelySaturated ℒₒᵣ M) {S : StageData M} {n : ℕ}
    (hS : IsStage S n) {g : aut M}
    (hg : ∀ t ∈ S.carrier, (g : Equiv.Perm M) t = (S.value n : Equiv.Perm M) t) (x : M) (ν : ℕ) :
    ∃ (v : M) (T₁ T₂ : M → Prop),
      IsCodedExtension true T₁ n v ν S.code x (fun i ↦ S.depth i) ∧
      IsCodedExtension false T₂ n v ν S.code ((g : Equiv.Perm M) x) fun i ↦ S.depth i := by
  obtain ⟨U, hU⟩ := exists_isLimitType (Set.range S.word) x
  have hU' := hU.map hg (S.preserves_value n)
  -- an element of the submodel that codes the first words
  obtain ⟨c, hcC, hc⟩ := exists_mem_scl (X := Set.range S.word) (P := fun v : Fin (ν + 1) → M ↦
    ∀ i : Fin ν, znth (v 0) ((i : ℕ) : M) = v i.succ) (by show_definable) (b := fun i ↦ S.word i)
      (fun i ↦ S.word_mem_carrier i) ⟨S.code, fun i ↦ hS.code_word i⟩
  replace hc : ∀ w < ν, znth c (w : M) = S.word w := fun w hw ↦ hc ⟨w, hw⟩
  obtain ⟨N₁, w₁, h₁, t₁⟩ := exists_isCodedExtension hS true hU ν hcC hc
  obtain ⟨N₂, w₂, h₂, t₂⟩ := exists_isCodedExtension hS false hU' ν hcC hc
  -- the two filters are the same
  have hmap : (U.map (S.value n : Equiv.Perm M)).map
      ((centre (S.act false) n : aut M) : Equiv.Perm M) =
        U.map ((centre (S.act true) n : aut M) : Equiv.Perm M) := by
    rw [Ultrafilter.map_map]
    refine congrArg (fun f : M → M ↦ U.map f) (funext fun t ↦ ?_)
    exact congrArg (fun h : aut M ↦ (h : Equiv.Perm M) t)
      (mul_inv_cancel_left (centre (S.act false) n) (centre (S.act true) n))
  rw [hmap] at t₂
  obtain ⟨v, Q₁, Q₂, hQ₁, hQ₂⟩ := exists_common_marks hM (expressible_isCodedExtension true 0 n)
    (expressible_isCodedExtension false 0 n) _ _ (h₁ 0) (h₂ 0) t₁ t₂
  have hcode : ∀ w < (ν : M), znth S.code w = znth c w := fun w hw ↦ by
    obtain ⟨w, rfl⟩ := eq_nat_of_lt_nat hw
    rw [hS.code_word, hc w (by exact_mod_cast hw)]
  exact ⟨v, Q₁ 0, Q₂ 0, hQ₁.congr_code hcode, hQ₂.congr_code hcode⟩

omit [Countable M] in
/-- The element `c'` codes the orbit of `e` for all words below `ν` (5.5). The letters whose number
has the first component `0` belong to the predicate `T₀`, the others belong to `T₁`. -/
def IsOrbitCode (T₀ T₁ : M → Prop) (e ν c' : M) : Prop :=
  znth c' 0 = e ∧ ∀ w < ν,
    (π₁ (π₁ w) = 0 → znth c' (w + 1) = app T₀ (π₂ (π₁ w)) (znth c' (π₂ w))) ∧
    (π₁ (π₁ w) ≠ 0 → znth c' (w + 1) = app T₁ (π₂ (π₁ w)) (znth c' (π₂ w)))

omit [Countable M] in
theorem pi₁_natCast (w : ℕ) : π₁ (w : M) = (w.unpair.1 : M) := by
  conv_lhs => rw [← Nat.pair_unpair w, coe_pair_eq_pair_coe, pi₁_pair]

omit [Countable M] in
theorem pi₂_natCast (w : ℕ) : π₂ (w : M) = (w.unpair.2 : M) := by
  conv_lhs => rw [← Nat.pair_unpair w, coe_pair_eq_pair_coe, pi₂_pair]

omit [Countable M] in
/-- The first words are coded. -/
theorem exists_isOrbitCode (T₀ T₁ : M → Prop) (e : M) (ν : ℕ) :
    ∃ c', IsOrbitCode T₀ T₁ e ν c' := by
  classical
  let F (l : ℕ) (t : M) : M :=
    if l.unpair.1 = 0 then app T₀ (l.unpair.2 : ℕ) t else app T₁ (l.unpair.2 : ℕ) t
  obtain ⟨c', -, -, hc'⟩ := exists_code_nat (ν + 1) (wordVal F e)
  refine ⟨c', by simpa [wordVal_zero] using hc' 0 (by omega), fun w hw ↦ ?_⟩
  obtain ⟨w, rfl⟩ := eq_nat_of_lt_nat hw
  have hw' : w < ν := by exact_mod_cast hw
  have h₁ := hc' (w + 1) (by omega)
  rw [wordVal_succ, ← hc' w.unpair.2 (by have := Nat.unpair_right_le w; omega)] at h₁
  push_cast at h₁
  rw [h₁, pi₁_natCast, pi₁_natCast, pi₂_natCast, pi₂_natCast]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h₂ : w.unpair.1.unpair.1 = 0 := by exact_mod_cast h
    simp only [F, h₂, ite_true]
  · have h₂ : w.unpair.1.unpair.1 ≠ 0 := fun h' ↦ h (by exact_mod_cast h')
    simp only [F, h₂, ite_false]

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable M] in
@[definable_rule]
protected theorem Expressible.isCodedExtension {m n : ℕ} (A : Bool) (i : Fin 3)
    {v ν c x : ∀ K : MarkedModel, (Fin m → K) → K} {d : ∀ K : MarkedModel, (Fin m → K) → Fin n → K}
    (hv : ExpressibleFun v) (hν : ExpressibleFun ν) (hc : ExpressibleFun c)
    (hx : ExpressibleFun x) (hd : ∀ j, ExpressibleFun fun K w ↦ d K w j) :
    Expressible fun K w ↦
      IsCodedExtension A (K.mark i) n (v K w) (ν K w) (c K w) (x K w) (d K w) :=
  (expressible_isCodedExtension A i n).comp
    (F := fun K w ↦ v K w :> ν K w :> c K w :> x K w :> d K w)
      (.vecCons hv (.vecCons hν (.vecCons hc (.vecCons hx hd))))

/-- There are predicates on `M` that code both actions up to a nonstandard number `ν`, and the orbit
of the element `e' = ⟪⟪c, x⟫, ν⟫` is coded. -/
theorem exists_nonstandard_codes (hM : RecursivelySaturated ℒₒᵣ M) {S : StageData M} {n : ℕ}
    (hS : IsStage S n) {g : aut M}
    (hg : ∀ t ∈ S.carrier, (g : Equiv.Perm M) t = (S.value n : Equiv.Perm M) t) (x : M) :
    ∃ (ν v c' : M) (T₁ T₀ : M → Prop), IsNonstandardElement ν ∧
      IsCodedExtension true T₁ n v ν S.code x (fun i ↦ S.depth i) ∧
      IsCodedExtension false T₀ n v ν S.code ((g : Equiv.Perm M) x) (fun i ↦ S.depth i) ∧
      IsOrbitCode T₀ T₁ ⟪⟪S.code, x⟫, ν⟫ ν c' := by
  obtain ⟨ν, Q, hν, v, h₁, h₂, c', h₃⟩ := exists_nonstandard_marks hM
    (R := fun K ν (b : Fin (n + 3) → K) ↦ ∃ v,
      IsCodedExtension true (K.mark 0) n v ν (b 0) (b 1) (fun i ↦ b i.succ.succ.succ) ∧
      IsCodedExtension false (K.mark 1) n v ν (b 0) (b 2) (fun i ↦ b i.succ.succ.succ) ∧
      ∃ c', IsOrbitCode (K.mark 1) (K.mark 0) ⟪⟪b 0, b 1⟫, ν⟫ ν c')
    (by show_definable [IsOrbitCode])
    (S.code :> x :> (g : Equiv.Perm M) x :> fun i ↦ S.depth i) fun n₀ ↦ by
      obtain ⟨v, T₁, T₂, h₁, h₂⟩ := exists_marks_of_natCast hM hS hg x n₀
      exact ⟨n₀, le_rfl, M, _, inferInstance, id, ![T₁, T₂, T₂], fun _ _ _ ↦ Iff.rfl, v, h₁, h₂,
        exists_isOrbitCode _ _ _ n₀⟩
  exact ⟨ν, v, c', Q 0, Q 1, hν, h₁, h₂, h₃⟩

omit [Countable M] in
/-- On the submodel of the old stage the new action is the old one. -/
theorem IsCodedExtension.act_apply {S : StageData M} {n : ℕ} (hS : IsStage S n) {A : Bool}
    {T : M → Prop} {v ν x : M} {d : Fin n → M} (h : IsCodedExtension A T n v ν S.code x d)
    (hν : IsNonstandardElement ν) {f : ∀ i, Gen i → aut M}
    (hf : ∀ (m : ℕ) (t : M), ((letterNum f m : aut M) : Equiv.Perm M) t = app T m t) (i : ℕ)
    (g : Gen i) {t : M} (ht : t ∈ S.carrier) :
    (f i g : Equiv.Perm M) t = (S.act A i g : Equiv.Perm M) t := by
  refine aut_eqOn_scl (f i g).2 (S.act A i g).2 ?_ t ht
  rintro _ ⟨w, rfl⟩
  have h₁ : ⟪⟪(A.toNat : M), (num i g true : ℕ)⟫, (w : M)⟫ + 1 =
      ((Nat.pair (Nat.pair A.toNat (num i g true)) w + 1 : ℕ) : M) := by
    push_cast
    rw [coe_pair_eq_pair_coe, coe_pair_eq_pair_coe]
  have h₂ := h.old (num i g true : ℕ) w (hν _) (hν _) (by rw [h₁]; exact hν _)
  rw [h₁, hS.code_word, hS.code_word, S.word_succ, Nat.unpair_pair, S.letter_pair, ← hf,
    letterVal_true, letterVal_true] at h₂
  exact h₂

/-- **Proposition 5.3 of the paper.** Let `S` be a stage of level `n`, and let `g` be an
automorphism that agrees with the automorphism of `S` on the submodel of `S`. Then for every `x`
there is a stage of level `n + 1` that extends `S`, contains `x`, and maps `x` to `g x`. -/
theorem exists_extends (hM : RecursivelySaturated ℒₒᵣ M) {S : StageData M} {n : ℕ}
    (hS : IsStage S n) {g : aut M}
    (hg : ∀ t ∈ S.carrier, (g : Equiv.Perm M) t = (S.value n : Equiv.Perm M) t) (x : M) :
    ∃ S' : StageData M, IsStage S' (n + 1) ∧ Extends S S' n ∧ x ∈ S'.carrier ∧
      (S'.value (n + 1) : Equiv.Perm M) x = (g : Equiv.Perm M) x := by
  obtain ⟨ν, v, c', T₁, T₀, hν, h₁, h₂, h₃⟩ := exists_nonstandard_codes hM hS hg x
  obtain ⟨f₁, hf₁, hf₁n, hf₁a⟩ := h₁.toIsCodedAction.exists_action hν
  obtain ⟨f₂, hf₂, hf₂n, hf₂a⟩ := h₂.toIsCodedAction.exists_action hν
  let e' : M := ⟪⟪S.code, x⟫, ν⟫
  let S' : StageData M :=
    ⟨fun A ↦ cond A f₁ f₂, e', c', fun i ↦ if i < n then S.depth i else ν⟩
  -- the elements that are definable from `e'`
  have he' : e' ∈ S'.carrier := by
    have := S'.word_mem_carrier 0
    rwa [S'.word_zero] at this
  have hmem {f : M → M} (hf : DefFun fun v : Fin 1 → M ↦ f (v 0)) : f e' ∈ S'.carrier :=
    hf.mem_scl (b := ![e']) fun j ↦ by
      rw [Subsingleton.elim j 0]
      exact he'
  have hcode : S.code ∈ S'.carrier := by
    have := hmem (f := fun z ↦ π₁ (π₁ z)) (by show_definable)
    simpa [e'] using this
  have hx : x ∈ S'.carrier := by
    have := hmem (f := fun z ↦ π₂ (π₁ z)) (by show_definable)
    simpa [e'] using this
  have hν' : ν ∈ S'.carrier := by
    have := hmem (f := fun z ↦ π₂ z) (by show_definable)
    simpa [e'] using this
  have hsub : S.carrier ⊆ S'.carrier :=
    hS.carrier_subset_scl.trans (scl_mono (Set.singleton_subset_iff.mpr hcode))
  have hd₁ {i : ℕ} (hi : i < n) : S'.depth i = S.depth i := ite_eq_left hi
  have hd₂ {i : ℕ} (hi : ¬i < n) : S'.depth i = ν := ite_eq_right hi
  refine ⟨S', ⟨fun A ↦ ?_, fun A i hi g ↦ ?_, fun w ↦ ?_, fun {i} hi ↦ ?_, fun {i} hi ↦ ?_,
    fun A i hi g ↦ mem_stab_iff.mpr ⟨(S'.act A i g).2, fun t ht ↦ ?_⟩⟩,
    ⟨hsub, hd₁, fun A i g t ht ↦ ?_⟩, hx, ?_⟩
  · cases A
    exacts [hf₂, hf₁]
  · cases A
    exacts [hf₂n i hi g, hf₁n i hi g]
  · -- the code of the orbit
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      cases w with
      | zero => simpa [S'.word_zero] using h₃.1
      | succ w =>
        have h₄ := h₃.2 w (hν w)
        rw [pi₁_natCast, pi₁_natCast, pi₂_natCast, pi₂_natCast,
          ih _ (Nat.lt_succ_of_le (Nat.unpair_right_le w))] at h₄
        rw [S'.word_succ]
        push_cast
        by_cases h : w.unpair.1.unpair.1 = 0
        · rw [h₄.1 (by exact_mod_cast h), ← hf₂a, StageData.letter]
          simp [S', h]
        · rw [h₄.2 (by exact_mod_cast h), ← hf₁a, StageData.letter]
          simp [S', h]
  · by_cases hi' : i < n
    · exact hd₁ hi' ▸ hS.depth_nonstandard hi'
    · exact hd₂ hi' ▸ hν
  · by_cases hi' : i < n
    · exact hd₁ hi' ▸ hsub (hS.depth_mem hi')
    · exact hd₂ hi' ▸ hν'
  · by_cases hi' : i < n
    · have ht' : t ≤ S.depth i := hd₁ hi' ▸ ht
      cases A
      · exact (letterVal_true f₂ i g ▸ hf₂a _ t).trans (h₂.fixes ⟨i, hi'⟩ g t ht')
      · exact (letterVal_true f₁ i g ▸ hf₁a _ t).trans (h₁.fixes ⟨i, hi'⟩ g t ht')
    · obtain rfl : i = n := by omega
      have ht' : t ≤ ν := hd₂ hi' ▸ ht
      cases A
      · exact (letterVal_true f₂ i g ▸ hf₂a _ t).trans (h₂.fixes_new g t ht')
      · exact (letterVal_true f₁ i g ▸ hf₁a _ t).trans (h₁.fixes_new g t ht')
  · cases A
    · exact h₂.act_apply hS hν hf₂a i g ht
    · exact h₁.act_apply hS hν hf₁a i g ht
  · -- the image of `x`
    have h₄ : ((centre f₁ (n + 1) : aut M) : Equiv.Perm M) x = v :=
      (appCentre_eq hf₁a (n + 1) x).symm.trans h₁.meet
    have h₅ : ((centre f₂ (n + 1) : aut M) : Equiv.Perm M) ((g : Equiv.Perm M) x) = v :=
      (appCentre_eq hf₂a (n + 1) _).symm.trans h₂.meet
    change ((centre f₂ (n + 1) : aut M) : Equiv.Perm M)⁻¹
      (((centre f₁ (n + 1) : aut M) : Equiv.Perm M) x) = _
    rw [h₄, ← h₅]
    simp

end P0032
