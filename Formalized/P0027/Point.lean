module

public import Formalized.P0027.Protected
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Tactic.FinCases

/-!
# P0027: extensions of a submodel, seen from the large model

Let `M` be a submodel of `V`, and let `x` be an element of an extension `N` of `M` that does not
belong to `M`. The formulas with parameters from `M` that are true for `x` define subsets of `V`,
and these sets belong to an ultrafilter on `V`. This ultrafilter tells us everything that we need to
know about `x`. In this way we can study all extensions of `M` inside of `V`.

* `P0027.IsPoint M 𝒰`: the ultrafilter `𝒰` contains the set `{x | x < a}` for some `a ∈ M`, but it
  contains no set `{m}` with `m ∈ M`.
* `P0027.NewBelow M 𝒰 b`, `P0027.FillsCut M 𝒰`, `P0027.Selective M 𝒰`: the properties of the
  extension `M(x)`.
* `P0027.exists_realizes`: the ultrafilter that belongs to an element `x` of an extension.
* `P0027.Realizes.exists_map`: the ultrafilter of the value of a definable function at `x`.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0027

universe u v

variable {V : Type v} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The ultrafilter `𝒰` stands for an element of a cofinal extension of `M` that does not belong
to `M`. -/
structure IsPoint (M : Submodel V) (𝒰 : Ultrafilter V) : Prop where
  exists_lt : ∃ a ∈ M, ∀ᶠ x in 𝒰, x < a
  eventually_ne : ∀ m ∈ M, ∀ᶠ x in 𝒰, x ≠ m

/-- The extension `M(x)` has an element below `b` that does not belong to `M`. This element is the
value of a function `f` at `x`. -/
def NewBelow (M : Submodel V) (𝒰 : Ultrafilter V) (b : V) : Prop :=
  ∃ f : V → V, (FunOver M fun v : Fin 1 → V ↦ f (v 0)) ∧ (∀ᶠ x in 𝒰, f x < b) ∧
    ∀ m ∈ M, ∀ᶠ x in 𝒰, f x ≠ m

/-- The extension `M(x)` has an element that is larger than all standard numbers and smaller than
all nonstandard elements of `M`. -/
def FillsCut (M : Submodel V) (𝒰 : Ultrafilter V) : Prop :=
  ∃ f : V → V, (FunOver M fun v : Fin 1 → V ↦ f (v 0)) ∧ (∀ n : ℕ, ∀ᶠ x in 𝒰, (n : V) < f x) ∧
    ∀ d ∈ M, IsNonstandardElement d → ∀ᶠ x in 𝒰, f x < d

/-- The extension `M(x)` is minimal: every element `f x` of `M(x)` belongs to `M`, or `x` belongs to
`M(f x)`. -/
def Selective (M : Submodel V) (𝒰 : Ultrafilter V) : Prop :=
  ∀ f : V → V, (FunOver M fun v : Fin 1 → V ↦ f (v 0)) → (∃ m ∈ M, ∀ᶠ x in 𝒰, f x = m) ∨
    ∃ h : V → V, (FunOver M fun v : Fin 1 → V ↦ h (v 0)) ∧ ∀ᶠ x in 𝒰, h (f x) = x

/-! ### Formulas -/

/-- The variables of `φ` are renamed by the map `k`. -/
def ren {n m : ℕ} (k : Fin n → Fin m) (φ : ArithmeticSemisentence n) : ArithmeticSemisentence m :=
  φ ⇜ fun i ↦ (#(k i) : ClosedSemiterm ℒₒᵣ m)

@[simp] theorem eval_ren {A : Type*} [ORingStructure A] {n m : ℕ} (k : Fin n → Fin m)
    (φ : ArithmeticSemisentence n) (v : Fin m → A) : A ⊧/v (ren k φ) ↔ A ⊧/(v ∘ k) φ := by
  rw [ren, Semiformula.eval_substs]
  exact iff_of_eq (congrArg (fun e ↦ A ⊧/e φ) (funext fun i ↦ by simp))

/-- Let `γ` define a function of a parameter `p` and of `x`. This formula says that `φ` is true for
the value `z` of this function, for `x`, and for further parameters. -/
def compF {n : ℕ} (γ : ArithmeticSemisentence 3) (φ : ArithmeticSemisentence (n + 2)) :
    ArithmeticSemisentence (n + 1 + 1) :=
  ∃¹ (ren ![0, 2, 1] γ ⋏ ren (0 :> 1 :> fun i ↦ i.succ.succ.succ) φ)

theorem eval_compF {A : Type*} [ORingStructure A] {n : ℕ} (γ : ArithmeticSemisentence 3)
    (φ : ArithmeticSemisentence (n + 2)) (x p : A) (q : Fin n → A) :
    A ⊧/(x :> p :> q) (compF γ φ) ↔ ∃ z, A ⊧/![z, p, x] γ ∧ A ⊧/(z :> x :> q) φ := by
  rw [compF, Semiformula.eval_ex]
  refine exists_congr fun z ↦ ?_
  have e₁ : (z :> x :> p :> q) ∘ ![0, 2, 1] = ![z, p, x] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have e₂ : (z :> x :> p :> q) ∘ (0 :> 1 :> fun i ↦ i.succ.succ.succ) = z :> x :> q :=
    funext fun i ↦ by
      cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> simp
  simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq, eval_ren, e₁, e₂]

/-- The formula `η` is true for `x`, the parameter `m` and `z`, and `x` is the least number with
this property. -/
def leastF (η : ArithmeticSemisentence 3) : ArithmeticSemisentence 3 :=
  ren ![1, 2, 0] η ⋏ (∀¹ (“!!(#0) < !!(#2)” 🡒 ∼(ren ![0, 3, 1] η)))

theorem eval_leastF {A : Type*} [ORingStructure A] (η : ArithmeticSemisentence 3) (z x m : A) :
    A ⊧/![z, x, m] (leastF η) ↔ A ⊧/![x, m, z] η ∧ ∀ w < x, ¬A ⊧/![w, m, z] η := by
  have e₁ : ![z, x, m] ∘ ![1, 2, 0] = ![x, m, z] := funext fun i ↦ by fin_cases i <;> rfl
  have e₂ (w : A) : (w :> ![z, x, m]) ∘ ![0, 3, 1] = ![w, m, z] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [leastF, LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq, eval_ren, e₁,
    Semiformula.eval_all]
  refine and_congr_right fun _ ↦ forall_congr' fun w ↦ ?_
  simp [e₂]

/-- The formula `γ` is true for at most one value `z`. -/
def uniqF (γ : ArithmeticSemisentence 3) : ArithmeticSemisentence 2 :=
  ∀¹ ∀¹ ((ren ![0, 3, 2] γ ⋏ ren ![1, 3, 2] γ) 🡒 “!!(#0) = !!(#1)”)

theorem eval_uniqF {A : Type*} [ORingStructure A] (γ : ArithmeticSemisentence 3) (x p : A) :
    A ⊧/![x, p] (uniqF γ) ↔ ∀ z z', A ⊧/![z', p, x] γ → A ⊧/![z, p, x] γ → z' = z := by
  rw [uniqF, Semiformula.eval_all]
  refine forall_congr' fun z ↦ ?_
  rw [Semiformula.eval_all]
  refine forall_congr' fun z' ↦ ?_
  have e₁ : (z' :> z :> ![x, p]) ∘ ![0, 3, 2] = ![z', p, x] := funext fun i ↦ by fin_cases i <;> rfl
  have e₂ : (z' :> z :> ![x, p]) ∘ ![1, 3, 2] = ![z, p, x] := funext fun i ↦ by fin_cases i <;> rfl
  simp [e₁, e₂]

section

variable {M : Submodel V} {N : Type u} [ORingStructure N] {j : M → N} {x : N} {𝒰 : Ultrafilter V}

/-- The ultrafilter `𝒰` belongs to the element `x` of the extension `N` of `M`: a formula with
parameters from `M` is true for `x` in `N` if and only if it is true in `V` for almost all elements
of `V` in the sense of `𝒰`. -/
def Realizes (j : M → N) (x : N) (𝒰 : Ultrafilter V) : Prop :=
  ∀ {n : ℕ} (φ : ArithmeticSemisentence (n + 1)) (p : Fin n → M),
    N ⊧/(x :> j ∘ p) φ ↔ ∀ᶠ y in 𝒰, V ⊧/(y :> Subtype.val ∘ p) φ

/-- Every element of an elementary extension of `M` has an ultrafilter. -/
theorem exists_realizes (hj : IsElementary j) (x : N) : ∃ 𝒰 : Ultrafilter V, Realizes j x 𝒰 := by
  let S : Set (Set V) := {A | ∃ (n : ℕ) (φ : ArithmeticSemisentence (n + 1)) (p : Fin n → M),
    A = {y | V ⊧/(y :> Subtype.val ∘ p) φ} ∧ N ⊧/(x :> j ∘ p) φ}
  have hinter : ∀ A ∈ S, ∀ B ∈ S, A ∩ B ∈ S := by
    rintro _ ⟨n, φ, p, rfl, hφ⟩ _ ⟨n', ψ, q, rfl, hψ⟩
    let k₁ : Fin (n + 1) → Fin (n + n' + 1) := 0 :> fun i ↦ (Fin.castAdd n' i).succ
    let k₂ : Fin (n' + 1) → Fin (n + n' + 1) := 0 :> fun i ↦ (Fin.natAdd n i).succ
    refine ⟨n + n', ren k₁ φ ⋏ ren k₂ ψ, Fin.append p q, Set.ext fun y ↦ ?_, ?_⟩
    · have e₁ : (y :> Subtype.val ∘ Fin.append p q) ∘ k₁ = y :> Subtype.val ∘ p :=
        funext fun i ↦ by cases i using Fin.cases <;> simp [k₁]
      have e₂ : (y :> Subtype.val ∘ Fin.append p q) ∘ k₂ = y :> Subtype.val ∘ q :=
        funext fun i ↦ by cases i using Fin.cases <;> simp [k₂]
      simp [e₁, e₂]
    · have e₁ : (x :> j ∘ Fin.append p q) ∘ k₁ = x :> j ∘ p :=
        funext fun i ↦ by cases i using Fin.cases <;> simp [k₁]
      have e₂ : (x :> j ∘ Fin.append p q) ∘ k₂ = x :> j ∘ q :=
        funext fun i ↦ by cases i using Fin.cases <;> simp [k₂]
      simp [e₁, e₂, hφ, hψ]
  have hne : ∀ A ∈ S, A.Nonempty := by
    rintro _ ⟨n, φ, p, rfl, hφ⟩
    have h₁ : N ⊧/(j ∘ p) (∃¹ φ) := (Semiformula.eval_ex ..).mpr ⟨x, hφ⟩
    exact (Semiformula.eval_ex ..).mp ((M.isElementary_val n _ p).mp ((hj n _ p).mpr h₁))
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty S fun T hT ↦ by
    refine hne _ ?_
    induction T using Finset.induction with
    | empty => exact ⟨0, ⊤, ![], by simp, by simp⟩
    | insert A T _ ih =>
      rw [Finset.coe_insert, Set.sInter_insert]
      exact hinter _ (hT (by simp)) _ (ih fun B hB ↦ hT (by simp [Finset.mem_coe.mp hB]))
  refine ⟨𝒰, fun {n} φ p ↦ ⟨fun h ↦ h𝒰 ⟨n, φ, p, rfl, h⟩, fun h ↦ ?_⟩⟩
  by_contra hcon
  have h₁ : ∀ᶠ y in 𝒰, V ⊧/(y :> Subtype.val ∘ p) (∼φ) := h𝒰 ⟨n, ∼φ, p, rfl, by simpa using hcon⟩
  obtain ⟨y, hy, hy'⟩ := (h.and h₁).exists
  simp [hy] at hy'

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
/-- Let `𝒰` be the ultrafilter of `x`, and let `f` be a function that is definable over `M`. Then
the extension has an element `z`, the value of `f` at `x`, such that a formula is true for `z` and
`x` if and only if it is true for `f y` and `y`, for almost all `y`. -/
theorem Realizes.exists_value (h : Realizes j x 𝒰) {f : V → V}
    (hf : FunOver M fun v : Fin 1 → V ↦ f (v 0)) :
    ∃ z : N, ∀ {n : ℕ} (φ : ArithmeticSemisentence (n + 2)) (q : Fin n → M),
      N ⊧/(z :> x :> j ∘ q) φ ↔ ∀ᶠ y in 𝒰, V ⊧/(f y :> y :> Subtype.val ∘ q) φ := by
  obtain ⟨p, hp, g, ⟨γ, hγ⟩, hfg⟩ := hf
  let P : M := ⟨p, hp⟩
  have hγ' (z y : V) : V ⊧/![z, p, y] γ ↔ z = f y := by
    rw [show f y = g (p :> ![y]) from hfg ![y]]
    exact hγ z (p :> ![y])
  -- the formula for the value
  have key {n : ℕ} (φ : ArithmeticSemisentence (n + 2)) (q : Fin n → M) :
      (∃ z, N ⊧/![z, j P, x] γ ∧ N ⊧/(z :> x :> j ∘ q) φ) ↔
        ∀ᶠ y in 𝒰, V ⊧/(f y :> y :> Subtype.val ∘ q) φ := by
    have h₁ := h (compF γ φ) (P :> q)
    rw [Matrix.comp_vecCons'', eval_compF, Matrix.comp_vecCons''] at h₁
    refine h₁.trans (Filter.eventually_congr (.of_forall fun y ↦ ?_))
    rw [eval_compF]
    exact ⟨fun ⟨z, hz, h⟩ ↦ (hγ' z y).mp hz ▸ h, fun h ↦ ⟨f y, (hγ' _ y).mpr rfl, h⟩⟩
  have huniq : ∀ z z', N ⊧/![z', j P, x] γ → N ⊧/![z, j P, x] γ → z' = z := by
    have h₁ := h (uniqF γ) ![P]
    rw [Matrix.comp_vecCons'', Matrix.empty_eq (j ∘ ![])] at h₁
    refine (eval_uniqF γ x (j P)).mp (h₁.mpr (.of_forall fun y ↦ ?_))
    rw [Matrix.comp_vecCons'', Matrix.empty_eq (_ ∘ ![])]
    exact (eval_uniqF γ y p).mpr fun z z' h h' ↦ ((hγ' _ _).mp h).trans ((hγ' _ _).mp h').symm
  obtain ⟨z, hz, -⟩ := (key (n := 0) ⊤ ![]).mpr (.of_forall fun y ↦ by simp)
  refine ⟨z, fun {n} φ q ↦ ⟨fun h ↦ (key φ q).mp ⟨z, hz, h⟩, fun h ↦ ?_⟩⟩
  obtain ⟨z', hz', h'⟩ := (key φ q).mpr h
  exact huniq z z' hz' hz ▸ h'

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
/-- The value of `f` at `x` has the ultrafilter that is the image of `𝒰` under `f`. -/
theorem Realizes.exists_map (h : Realizes j x 𝒰) {f : V → V}
    (hf : FunOver M fun v : Fin 1 → V ↦ f (v 0)) : ∃ z : N, Realizes j z (𝒰.map f) ∧
      ∀ φ : ArithmeticSemisentence 3, ∀ m : M,
        N ⊧/![z, x, j m] φ ↔ ∀ᶠ y in 𝒰, V ⊧/![f y, y, m] φ := by
  obtain ⟨z, hz⟩ := h.exists_value hf
  refine ⟨z, fun {n} φ p ↦ ?_, fun φ m ↦ ?_⟩
  · have h₁ := hz (ren (0 :> fun i ↦ i.succ.succ) φ) p
    have e₁ : (z :> x :> j ∘ p) ∘ (0 :> fun i ↦ i.succ.succ) = z :> j ∘ p :=
      funext fun i ↦ by cases i using Fin.cases <;> simp
    rw [eval_ren, e₁] at h₁
    refine h₁.trans ((Filter.eventually_congr (.of_forall fun y ↦ ?_)).trans
      (Filter.eventually_map (m := f)).symm)
    have e₂ : (f y :> y :> Subtype.val ∘ p) ∘ (0 :> fun i ↦ i.succ.succ) =
        f y :> Subtype.val ∘ p := funext fun i ↦ by cases i using Fin.cases <;> simp
    rw [eval_ren, e₂]
  · have h₁ := hz φ ![m]
    rw [Matrix.comp_vecCons'', Matrix.empty_eq (j ∘ ![])] at h₁
    refine h₁.trans (Filter.eventually_congr (.of_forall fun y ↦ ?_))
    rw [Matrix.comp_vecCons'', Matrix.empty_eq (_ ∘ ![])]

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem Realizes.lt_iff (h : Realizes j x 𝒰) (a : M) : x < j a ↔ ∀ᶠ y : V in 𝒰, y < a := by
  simpa [Matrix.comp_vecCons'] using h “x a. x < a” ![a]

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem Realizes.eq_iff (h : Realizes j x 𝒰) (m : M) : x = j m ↔ ∀ᶠ y : V in 𝒰, y = m := by
  simpa [Matrix.comp_vecCons'] using h “x a. x = a” ![m]

variable [N↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem Realizes.natCast_lt_iff (h : Realizes j x 𝒰) (n : ℕ) :
    (n : N) < x ↔ ∀ᶠ y : V in 𝒰, (n : V) < y := by
  simpa [numeral_eq_natCast] using h (n := 0) (“x. ↑n < x”) ![]

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem Realizes.isPoint (h : Realizes j x 𝒰) (hcof : IsCofinalMap j) (hx : x ∉ Set.range j) :
    IsPoint M 𝒰 where
  exists_lt := by
    obtain ⟨a, ha⟩ := hcof x
    exact ⟨a, a.2, (h.lt_iff a).mp ha⟩
  eventually_ne m hm := by
    have h₁ := (h.eq_iff ⟨m, hm⟩).not.mp fun h ↦ hx ⟨_, h.symm⟩
    exact Ultrafilter.eventually_not.mpr h₁

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem Realizes.exists_lt (h : Realizes j x 𝒰) {b : M} (hb : NewBelow M 𝒰 b) :
    ∃ y : N, y ∉ Set.range j ∧ y < j b := by
  obtain ⟨f, hf, hfb, hfm⟩ := hb
  obtain ⟨z, hz, -⟩ := h.exists_map hf
  refine ⟨z, ?_, (hz.lt_iff b).mpr hfb⟩
  rintro ⟨m, rfl⟩
  have h₁ : ∀ᶠ y in 𝒰, f y = m := (hz.eq_iff m).mp rfl
  obtain ⟨y, hy, hy'⟩ := (h₁.and (hfm m m.2)).exists
  exact hy' hy

theorem Realizes.fillsStandardCut (h : Realizes j x 𝒰) (hf : FillsCut M 𝒰) :
    FillsStandardCut j := by
  obtain ⟨f, hf, hfn, hfd⟩ := hf
  obtain ⟨z, hz, -⟩ := h.exists_map hf
  refine ⟨z, fun n ↦ (hz.natCast_lt_iff n).mpr (hfn n), fun d hd ↦ (hz.lt_iff d).mpr ?_⟩
  exact hfd d d.2 ((M.isElementary_val.isNonstandardElement_iff d).mpr hd)

theorem Realizes.fillsCut (h : Realizes j x 𝒰) (hx : IsNonstandardElement x)
    (hd : ∀ d : M, IsNonstandardElement d → x < j d) : FillsCut M 𝒰 := by
  refine ⟨fun x ↦ x, .proj 0, fun n ↦ (h.natCast_lt_iff n).mp (hx n), fun d hdM hdn ↦ ?_⟩
  exact (h.lt_iff ⟨d, hdM⟩).mp (hd ⟨d, hdM⟩
    ((M.isElementary_val.isNonstandardElement_iff ⟨d, hdM⟩).mp hdn))

/-- If the extension `N` is minimal, then the extension `M(x)` is also minimal. -/
theorem Realizes.selective (h : Realizes j x 𝒰) (hj : IsMinimalExtension j) : Selective M 𝒰 := by
  intro f hf
  obtain ⟨z, hz, hzx⟩ := h.exists_map hf
  -- the submodel that is generated by `z`
  let A := hj.isElementary.range.hull z
  have hA : Set.range j ⊆ Set.range (Subtype.val : A → N) := by
    rintro _ ⟨m, rfl⟩
    exact ⟨⟨j m, hj.isElementary.range.le_hull z ⟨m, rfl⟩⟩, rfl⟩
  rcases hj.eq_or_eq A Subtype.val A.isElementary_val hA with h₁ | h₁
  · left
    have h₂ : z ∈ Set.range j := h₁ ▸ ⟨⟨z, Submodel.self_mem_hull _ z⟩, rfl⟩
    obtain ⟨m, rfl⟩ := h₂
    exact ⟨m, m.2, (hz.eq_iff m).mp rfl⟩
  · right
    obtain ⟨⟨_, g, ⟨_, ⟨m, rfl⟩, G, ⟨η, hη⟩, hG⟩, rfl⟩, hgx⟩ := h₁ x
    replace hgx : x = G (j m :> ![z]) := hgx.symm.trans (hG ![z])
    -- the same formula defines a function on `V`
    have h₂ : N ⊧/![z, x, j m] (leastF η) := (eval_leastF η z x (j m)).mpr
      ⟨(hη x (j m :> ![z])).mpr hgx, fun w hw h ↦
        hw.ne (((hη w (j m :> ![z])).mp h).trans hgx.symm)⟩
    obtain ⟨k, hk, hk'⟩ := PredOver.exists_least (K := M) (k := 1)
      (P := fun w v ↦ V ⊧/![w, (m : V), v 0] η) (DefPred.over (R := fun w ↦ V ⊧/w η)
        ⟨η, fun _ ↦ Iff.rfl⟩ (F := fun v : Fin 2 → V ↦ ![v 0, (m : V), v 1])
          (.vecCons (.proj 0) (.vecCons (.const m.2) (.vecCons (.proj 1) .vecEmpty))))
    refine ⟨fun u ↦ k ![u], hk.comp (F := fun v ↦ ![v 0]) (.vecCons (.proj 0) .vecEmpty),
      ((hzx (leastF η) m).mp h₂).mono fun y hy ↦ ?_⟩
    obtain ⟨h₃, h₄⟩ := (eval_leastF η (f y) y m).mp hy
    obtain ⟨h₅, h₆⟩ := hk' ![f y] ⟨y, h₃⟩
    exact le_antisymm (not_lt.mp fun h ↦ h₆ y h h₃) (not_lt.mp fun h ↦ h₄ _ h h₅)

end

end P0027
