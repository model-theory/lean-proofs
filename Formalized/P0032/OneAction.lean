module

public import Formalized.Common.IteratedUltrapower
public import Formalized.Common.AutomorphismFamily
public import Formalized.Common.PeanoAut
public import Formalized.P0028.SkolemLanguage
public import Formalized.P0032.Heisenberg

/-!
# P0032: one action on an iterated ultrapower

This file corresponds to Step 2 of the proof of Proposition 5.3 in the paper, where Lemma 5.4 on
iterated ultrapowers (`Formalized.Common.IteratedUltrapower`) is applied to each of the two
actions. Let the group `Dₙ` act on a model `M` of Peano arithmetic, and let `U` be an ultrafilter on
`M`. We take the iterated ultrapower `N` of `M` along the ordered index set of `Γₙ`, in the language
with symbols for the generators of `Dₙ`. So the action of `Dₙ` extends to `N`, the group `Γₙ` acts
on `N` by moving the indices, and we get an action of `Dₙ₊₁` on `N`. For the generator `u` of `N`
the type of the pair of `u` and `Zₙ₊₁ u` is prescribed by `U` and by the action of `Zₙ` on `M`
(`P0032.exists_extension_of_action`).
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Filter
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding _root_.FirstOrder

namespace P0032

open _root_.FirstOrder.Language (Structure LHom withAuts autsFun)
open P0028 (skolemLang skolemStructure skolemTheory skolem)

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-! ### Automorphisms of the model and of the structure with Skolem functions -/

/-- Every automorphism of a model of Peano arithmetic is an automorphism for the language with
Skolem functions. -/
noncomputable def autEquiv (h : aut M) :
    let _ := skolemStructure M
    M ≃[skolemLang] M :=
  let _ := skolemStructure M
  { toEquiv := (h : Equiv.Perm M)
    map_fun' := fun φ v ↦ (DefFun.aut (f := fun v ↦ skolem φ v)
      ⟨P0028.skolemGraph φ, fun y v ↦ P0028.eval_skolemGraph φ v y⟩ h.2 v)
    map_rel' := fun φ v ↦ eval_aut h.2 φ v }

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
/-- Every automorphism for the language with Skolem functions is an automorphism of the model. -/
theorem mem_aut_of_equiv [s : skolemLang.Structure M] (hs : skolemStructure M = s)
    (τ : M ≃[skolemLang] M) : τ.toEquiv ∈ aut M := by
  have hrel (φ : ArithmeticSemisentence 3) (v : Fin 3 → M) : s.RelMap φ v ↔ M ⊧/v φ := by
    subst hs
    exact Iff.rfl
  have key (φ : ArithmeticSemisentence 3) (x y z : M) :
      M ⊧/![τ x, τ y, τ z] φ ↔ M ⊧/![x, y, z] φ := by
    have h := (hrel φ _).symm.trans ((τ.map_rel (n := 3) φ ![x, y, z]).trans (hrel φ _))
    rwa [show τ ∘ ![x, y, z] = ![τ x, τ y, τ z] from funext fun i ↦ by
      cases i using Fin.cases with
      | zero => rfl
      | succ i => revert i; exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩] at h
  constructor
  · intro x y
    have := (key “z x y. z = x + y” (x + y) x y).mpr (by simp)
    exact (by simpa using this : τ (x + y) = τ x + τ y)
  · intro x y
    have := (key “z x y. z = x * y” (x * y) x y).mpr (by simp)
    exact (by simpa using this : τ (x * y) = τ x * τ y)

/-! ### Relations -/

/-- The relations that we need for the generators of `Dₙ`, as pairs of words, together with the
relations that say that the other generators are trivial. -/
def relations (n : ℕ) : Set (List (Σ i, Gen i) × List (Σ i, Gen i)) :=
  {r | (∃ i s, r = ([⟨i, .p s⟩, ⟨i, .q s⟩], [⟨i, .q s⟩, ⟨i, .p s⟩, ⟨i, .z⟩])) ∨
    (∃ i s t, s ≠ t ∧ r = ([⟨i, .p s⟩, ⟨i, .q t⟩], [⟨i, .q t⟩, ⟨i, .p s⟩])) ∨
    (∃ i g, r = ([⟨i, .z⟩, ⟨i, g⟩], [⟨i, g⟩, ⟨i, .z⟩])) ∨
    (∃ i j g h, i ≠ j ∧ r = ([⟨i, g⟩, ⟨j, h⟩], [⟨j, h⟩, ⟨i, g⟩])) ∨
    ∃ i g, n ≤ i ∧ r = ([⟨i, g⟩], [])}

omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
/-- The set `relations n` says that `IsHeisenberg` is true and that the generators with `i ≥ n` are
trivial. -/
theorem forall_relations_iff {f : ∀ i, Gen i → Equiv.Perm M} {n : ℕ} :
    (∀ r ∈ relations n, ∀ x : M, r.1.foldr (fun l ↦ f l.1 l.2) x =
      r.2.foldr (fun l ↦ f l.1 l.2) x) ↔ IsHeisenberg f ∧ ∀ i, n ≤ i → ∀ g, f i g = 1 := by
  constructor
  · intro h
    refine ⟨⟨fun i s ↦ ?_, fun i s t hst ↦ ?_, fun i g ↦ ?_, fun {i j} hij g h' ↦ ?_⟩,
      fun i hi g ↦ ?_⟩
    · exact Equiv.ext fun x ↦ h _ (.inl ⟨i, s, rfl⟩) x
    · exact Equiv.ext fun x ↦ h _ (.inr (.inl ⟨i, s, t, hst, rfl⟩)) x
    · exact Equiv.ext fun x ↦ h _ (.inr (.inr (.inl ⟨i, g, rfl⟩))) x
    · exact Equiv.ext fun x ↦ h _ (.inr (.inr (.inr (.inl ⟨i, j, g, h', hij, rfl⟩)))) x
    · exact Equiv.ext fun x ↦ h _ (.inr (.inr (.inr (.inr ⟨i, g, hi, rfl⟩)))) x
  · rintro ⟨h, h'⟩ r (⟨i, s, rfl⟩ | ⟨i, s, t, hst, rfl⟩ | ⟨i, g, rfl⟩ | ⟨i, j, g, k, hij, rfl⟩ |
      ⟨i, g, hi, rfl⟩) x
    · exact Equiv.congr_fun (h.p_mul_q i s) x
    · exact Equiv.congr_fun (h.commute_p_q i hst).eq x
    · exact Equiv.congr_fun (h.commute_z i g).eq x
    · exact Equiv.congr_fun (h.commute hij g k).eq x
    · exact Equiv.congr_fun (h' i hi g) x

/-! ### The index set -/

/-- The ordered index set for the group `Γₙ`. -/
abbrev LevelIndex (n : ℕ) : Type := Index (Lex (Fin n → Bool))

instance (n : ℕ) : Finite (Lex (Fin n → Bool)) := inferInstanceAs (Finite (Fin n → Bool))

/-- The generators of the group `Γₙ` as automorphisms of the index set. -/
noncomputable def genIndex {n : ℕ} : Gen n → (LevelIndex n ≃o LevelIndex n)
  | .p s => Index.p (toLex s)
  | .q s => Index.q (toLex s)
  | .z => Index.z

variable {G : Type*} [Group G] {n : ℕ}

/-- If the group of all automorphisms of the index set acts, then the generators of `Γₙ` satisfy
their relations. -/
theorem genIndex_relations (φ : (LevelIndex n ≃o LevelIndex n) →* G) :
    (∀ s, φ (genIndex (.p s)) * φ (genIndex (.q s)) =
      φ (genIndex (.q s)) * φ (genIndex (.p s)) * φ (genIndex (n := n) .z)) ∧
    (∀ s t, s ≠ t → Commute (φ (genIndex (.p s))) (φ (genIndex (n := n) (.q t)))) ∧
    ∀ g : Gen n, Commute (φ (genIndex .z)) (φ (genIndex g)) := by
  have hz (g : Gen n) : Commute (genIndex (n := n) .z) (genIndex g) := by
    refine DFunLike.ext _ _ fun x ↦ ?_
    cases g with
    | p s => exact (Index.p_z _ x).symm
    | q s => exact (Index.q_z _ x).symm
    | z => rfl
  refine ⟨fun s ↦ ?_, fun s t hst ↦ ?_, fun g ↦ (hz g).map φ⟩
  · rw [← map_mul, ← map_mul, ← map_mul]
    refine congrArg φ (DFunLike.ext _ _ fun x ↦ ?_)
    refine (Index.p_q (toLex s) x).trans ?_
    exact DFunLike.congr_fun ((hz (.q s)).mul_right (hz (.p s))).eq x
  · refine Commute.map (DFunLike.ext _ _ fun x ↦ ?_) φ
    exact Index.p_q_of_ne (fun h ↦ hst (toLex.injective h)) x

/-- The product of permutations as an iterated application. -/
theorem prodUpTo_apply {X : Type*} {Γ : Subgroup (Equiv.Perm X)} (h : ℕ → Γ) (n : ℕ) (x : X) :
    ((prodUpTo h n : Γ) : Equiv.Perm X) x =
      (List.range n).foldr (fun i y ↦ (h i : Equiv.Perm X) y) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [prodUpTo_succ, List.range_succ, List.foldr_append]
    exact ih _

/-! ### The extension -/

/-- **One action on an iterated ultrapower** (Step 2 of the proof of Proposition 5.3 of the paper).
The action `f` of `Dₙ` on `M` extends to an action `f'` of `Dₙ₊₁` on an elementary extension `N`,
such that the new generators fix all elements of `M`. There is an element `u` of `N` such that the
type of the pair `u, Zₙ₊₁ u` over `M` is the limit of the types of the pairs `a, Zₙ b`. -/
theorem exists_extension_of_action {n : ℕ} {f : ∀ i, Gen i → aut M} (hf : IsHeisenberg f)
    (hfn : ∀ i, n ≤ i → ∀ g, f i g = 1) (U : Ultrafilter M) :
    ∃ (N : Type) (_ : ORingStructure N) (_ : N↓[ℒₒᵣ] ⊧* 𝗣𝗔) (j : M → N)
      (f' : ∀ i, Gen i → aut N) (u : N), P0028.IsElementary j ∧ IsHeisenberg f' ∧
      (∀ i, n < i → ∀ g, f' i g = 1) ∧
      (∀ i g t, (f' i g : Equiv.Perm N) (j t) = j ((f i g : Equiv.Perm M) t)) ∧
      (∀ i < n, ∀ g d, (f i g : Equiv.Perm M) ∈ stab (Set.Iic d) →
        (f' i g : Equiv.Perm N) ∈ stab (Set.Iic (j d))) ∧
      ∀ {k : ℕ} (t : Fin k → M) (φ : ArithmeticSemisentence (k + 2)),
        N ⊧/(u :> ((centre f' (n + 1) : aut N) : Equiv.Perm N) u :> j ∘ t) φ ↔
          ∀ᶠ b in U, ∀ᶠ a in U, M ⊧/(a :> ((centre f n : aut M) : Equiv.Perm M) b :> t) φ := by
  classical
  let I : Type := Σ i, Gen i
  let ι : skolemLang →ᴸ withAuts skolemLang I := LHom.sumInl
  -- the model `M` with its action
  let _ : skolemLang.Structure M := skolemStructure M
  let σ : I → (M ≃[skolemLang] M) := fun l ↦ autEquiv (f l.1 l.2)
  let _ : (withAuts skolemLang I).Structure M := _root_.FirstOrder.Language.withAutsStructure σ
  have : ι.IsExpansionOn M := _root_.FirstOrder.Language.withAutsStructure_isExpansionOn σ
  have hf₀ : IsHeisenberg fun i g ↦ (f i g : Equiv.Perm M) := hf.map (aut M).subtype
  have hM : M ⊨ (skolemTheory M).withAuts (relations n) :=
    _root_.FirstOrder.Language.Theory.model_withAuts_iff.mpr
      ⟨_root_.FirstOrder.Language.model_completeTheory, σ, fun _ _ ↦ rfl,
        forall_relations_iff.mpr ⟨hf₀, fun i hi g ↦ by rw [hfn i hi g]; rfl⟩⟩
  -- the iterated ultrapower
  obtain ⟨N, _, F, u, σN, hσmul, hσF, hσu, hpair⟩ :=
    _root_.FirstOrder.Language.exists_iteratedUltrapower (L := withAuts skolemLang I) U
      (LevelIndex n)
  let s : skolemLang.Structure N := ι.reduct N
  have : ι.IsExpansionOn N := ι.isExpansionOn_reduct N
  obtain ⟨hNT, τ, hτ, hτR⟩ := _root_.FirstOrder.Language.Theory.model_withAuts_iff.mp
    ((F.theory_model_iff _).mp hM)
  have : Nonempty N := ⟨F 0⟩
  obtain ⟨_, _, hs, -⟩ := P0028.exists_oRingStructure hNT
  -- the relation symbols are the formulas of arithmetic
  have hrel {k : ℕ} (φ : ArithmeticSemisentence k) (v : Fin k → N) :
      Structure.RelMap (ι.onRelation φ) v ↔ N ⊧/v φ :=
    iff_of_eq (congrArg (fun s : skolemLang.Structure N ↦ s.RelMap (n := k) φ v) hs.symm)
  -- the automorphisms that move the indices commute with the old action
  have hcomm (π : LevelIndex n ≃o LevelIndex n) (l : I) (x : N) :
      σN π (τ l x) = τ l (σN π x) := by
    rw [← hτ, ← hτ]
    refine ((σN π).map_fun (_root_.FirstOrder.Language.autsSymbol l) ![x]).trans
      (congrArg _ (funext fun i ↦ ?_))
    rw [Subsingleton.elim i 0]
    rfl
  have hFτ (l : I) (t : M) : τ l (F t) = F ((f l.1 l.2 : Equiv.Perm M) t) := by
    rw [← hτ]
    refine Eq.trans ?_ (F.map_fun (_root_.FirstOrder.Language.autsSymbol l) ![t]).symm
    refine congrArg (Structure.funMap (_root_.FirstOrder.Language.autsSymbol l))
      (funext fun i ↦ ?_)
    rw [Subsingleton.elim i 0]
    rfl
  -- the new action
  let ρ₀ (i : ℕ) (g : Gen i) : Equiv.Perm N := (τ ⟨i, g⟩).toEquiv
  have hρ₀ := (forall_relations_iff (f := ρ₀)).mp hτR
  let γ : (LevelIndex n ≃o LevelIndex n) →* Equiv.Perm N :=
    { toFun := fun π ↦ (σN π).toEquiv
      map_one' := Equiv.ext fun x ↦
        (σN 1).injective ((hσmul 1 1 x).symm.trans (by rw [one_mul]; rfl))
      map_mul' := fun π ρ ↦ Equiv.ext (hσmul π ρ) }
  let ρ : ∀ i, Gen i → Equiv.Perm N := Function.update ρ₀ n fun g ↦ γ (genIndex g)
  have hρn (g : Gen n) : ρ n g = γ (genIndex g) := by simp only [ρ, Function.update_self]
  have hρi {i : ℕ} (hi : i ≠ n) (g : Gen i) : ρ i g = ρ₀ i g := by
    simp only [ρ, Function.update_of_ne hi]
  have hρ : IsHeisenberg ρ := hρ₀.1.update n (genIndex_relations γ).1 (genIndex_relations γ).2.1
    (genIndex_relations γ).2.2 fun i _ x y ↦ Equiv.ext fun z ↦ (hcomm (genIndex y) ⟨i, x⟩ z).symm
  have hρaut (i : ℕ) (g : Gen i) : ρ i g ∈ aut N := by
    rcases eq_or_ne i n with rfl | hi
    · rw [hρn]
      let π := genIndex g
      exact mem_aut_of_equiv hs
        { toEquiv := (σN π).toEquiv
          map_fun' := fun f v ↦ (σN π).map_fun (ι.onFunction f) v
          map_rel' := fun r v ↦ (σN π).map_rel (ι.onRelation r) v }
    · rw [hρi hi]
      exact mem_aut_of_equiv hs (τ ⟨i, g⟩)
  let f' (i : ℕ) (g : Gen i) : aut N := ⟨ρ i g, hρaut i g⟩
  have hf' : IsHeisenberg f' := .of_map (φ := (aut N).subtype) Subtype.val_injective hρ
  let j₀ : LevelIndex n := Classical.arbitrary _
  refine ⟨N, _, inferInstance, F, f', u j₀, fun k φ v ↦ ?_, hf', fun i hi g ↦ ?_, fun i g t ↦ ?_,
    fun i hi g d hd ↦ ?_, ?_⟩
  · exact ((hrel φ _).symm.trans (F.map_rel (ι.onRelation φ) v)).symm
  · exact Subtype.ext ((hρi hi.ne' g).trans (hρ₀.2 i hi.le g))
  · rcases eq_or_ne i n with rfl | hi
    · rw [hfn i le_rfl g]
      exact (Equiv.congr_fun (hρn g) _).trans (hσF _ t)
    · exact (Equiv.congr_fun (hρi hi g) _).trans (hFτ ⟨i, g⟩ t)
  · -- a sentence with the parameter `d` says that the generator fixes all elements up to `d`
    let le : (withAuts skolemLang I).Relations 2 :=
      ι.onRelation (“x y. x ≤ y” : ArithmeticSemisentence 2)
    let v : (withAuts skolemLang I).Term (Fin 1 ⊕ Fin 1) := .var (.inr 0)
    let θ : (withAuts skolemLang I).Formula (Fin 1) :=
      ((le.formula₂ v (.var (.inl 0))).imp ((v.autsWord [⟨i, g⟩]).equal v)).iAlls (Fin 1)
    have key (K : Type) [(withAuts skolemLang I).Structure K] (w : Fin 1 → K) : θ.Realize w ↔
        ∀ t : K, Structure.RelMap le ![t, w 0] → autsFun skolemLang (⟨i, g⟩ : I) t = t := by
      simp only [θ, v, _root_.FirstOrder.Language.Formula.realize_iAlls,
        _root_.FirstOrder.Language.Formula.realize_imp,
        _root_.FirstOrder.Language.Formula.realize_rel₂,
        _root_.FirstOrder.Language.Formula.realize_equal,
        _root_.FirstOrder.Language.Term.realize_autsWord,
        _root_.FirstOrder.Language.Term.realize_var, Sum.elim_inl, Sum.elim_inr]
      exact ⟨fun h t ↦ h fun _ ↦ t, fun h t ↦ h (t 0)⟩
    have hθ := ((key N _).symm.trans (F.map_formula θ ![d])).trans (key M _)
    have h₁ := hθ.mpr fun t ht ↦ by
      have ht' : t ≤ d := by simpa using show M ⊧/![t, d] “x y. x ≤ y” from ht
      exact apply_of_mem_stab hd ht'
    refine mem_stab_iff.mpr ⟨(f' i g).2, fun t ht ↦ (Equiv.congr_fun (hρi hi.ne g) t).trans ?_⟩
    refine (hτ ⟨i, g⟩ t).symm.trans (h₁ t ((hrel _ _).mpr ?_))
    simpa using ht
  · -- the type of a pair of generators
    intro k t φ
    let w : List I := (List.range n).map fun i ↦ ⟨i, .z⟩
    let ts : Fin (k + 2) → (withAuts skolemLang I).Term (M ⊕ Fin 2) :=
      .var (.inr 0) :> _root_.FirstOrder.Language.Term.autsWord w (.var (.inr 1)) :>
        fun i ↦ .var (.inl (t i))
    let ψ : (withAuts skolemLang I).Formula (M ⊕ Fin 2) :=
      _root_.FirstOrder.Language.Relations.formula (ι.onRelation φ) ts
    have key (K : Type) [(withAuts skolemLang I).Structure K] (v : M ⊕ Fin 2 → K) :
        ψ.Realize v ↔ Structure.RelMap (ι.onRelation φ) (v (.inr 0) :>
          (List.range n).foldr (fun i y ↦ autsFun skolemLang (⟨i, .z⟩ : I) y) (v (.inr 1)) :>
            fun i ↦ v (.inl (t i))) := by
      refine _root_.FirstOrder.Language.Formula.realize_rel.trans
        (iff_of_eq (congrArg _ (funext fun i ↦ ?_)))
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero =>
          refine (_root_.FirstOrder.Language.Term.realize_autsWord w _ v).trans ?_
          exact List.foldr_map
        | succ i => rfl
    have h₁ := ((key N _).symm.trans (hpair j₀ (Index.z j₀) (Index.lt_z j₀) ψ)).trans
      (eventually_congr (.of_forall fun b ↦ eventually_congr (.of_forall fun a ↦ key M _)))
    refine ((hrel φ _).symm.trans (iff_of_eq (congrArg _ ?_))).trans (h₁.trans ?_)
    · -- the image of `u` under `Zₙ₊₁`
      refine congrArg (fun y ↦ (u j₀ :> y :> F ∘ t : Fin (k + 2) → N)) ?_
      rw [centre_succ]
      have h₂ : (f' n .z : Equiv.Perm N) (u j₀) = u (Index.z j₀) :=
        (Equiv.congr_fun (hρn .z) (u j₀)).trans (hσu Index.z j₀)
      refine (prodUpTo_apply (fun i ↦ f' i .z) n _).trans ?_
      refine (congrArg (fun x ↦ (List.range n).foldr
        (fun i y ↦ (f' i .z : Equiv.Perm N) y) x) h₂).trans ?_
      refine List.foldr_ext _ _ _ fun i hi y ↦ ?_
      exact (Equiv.congr_fun (hρi (List.mem_range.mp hi).ne .z) y).trans (hτ _ y).symm
    · refine eventually_congr (.of_forall fun b ↦ eventually_congr (.of_forall fun a ↦ ?_))
      refine iff_of_eq (congrArg (fun y ↦ M ⊧/(a :> y :> t) φ) ?_)
      exact (prodUpTo_apply (fun i ↦ f i .z) n b).symm

end P0032
