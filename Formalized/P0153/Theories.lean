module

public import Formalized.Common.IndependenceSentence
public import Formalized.Common.VCDensity
public import Formalized.P0153
public import Formalized.P0153.Pattern

/-!
# P0153: the VC-density in monadically NIP theories

Let `T` be a complete theory without finite models. The *VC-density* of a formula `φ(x; y)` in `T`
is the infimum of all real numbers `r ≥ 0` such that, for a constant `C`, there are at most
`C * |B| ^ r` types over `B` in the formula `φ`, for all finite nonempty sets `B` of tuples in
models of `T`. For `n ≥ 1` let `vc^T(n)` be the supremum of the VC-densities of all formulas
`φ(x; y)` in which `x` has length `n`. M. Aschenbrenner, A. Dolich, D. Haskell, D. Macpherson and
S. Starchenko introduced this function in *Vapnik–Chervonenkis density in some theories without the
independence property, I*, Trans. Amer. Math. Soc. 368 (2016), arXiv:1109.5438v1, Section 3.2. Its
smallest possible values are `vc^T(n) = n`. This file proves Corollary 1.3 of the paper
*Monadically dependent classes have few types over finite sets*:

* `P0153.vc_eq`: if `T` is monadically NIP, then `vc^T(n) = n` for all `n`.

## The notions in Lean

* `P0153.MonadicallyNIP T`: no expansion of a model of `T` by finitely many unary predicates has
  the independence property. By `P0153.monadicallyNIP_iff`, this is true if and only if the models
  of `T` form a monadically dependent class. For example, all theories without symbols are
  monadically NIP (`P0153.monadicallyNIP_of_empty`).
* `T.vcDensity φ` and `T.vc n`, in `Formalized.Common.VCDensity`, are the VC-density and `vc^T(n)`.
  In the paper `y` is the tuple of parameters, the density is that of the sets `{a ∈ Y | φ(a; b)}`
  for a finite set `Y` of tuples, and `vc^T(n)` belongs to the formulas in which `y` has length `n`.
  So `x` and `y` are exchanged there. The function `vc^T` is the same.

As in the other files, a condition on a theory is required in all its models in the universe of its
language. For a complete theory this is the same as in a monster model.

## The proof

Let `φ(x; y)` be a formula, where `x` has length `n` and `y` has length `m`. We consider every model
of `T` as a structure with only one relation, which has `n + m` arguments and is defined by `φ`. If
`B` is a finite set of tuples `y` and `A` is the set of their entries, then the type of quantifier
rank `0` of a tuple over `A` in this structure determines its type over `B` in the formula `φ`. So
the bound for the number of types follows from `P0153.answer`, once we know that the structures with
one relation form a monadically dependent class (`P0153.MonadicallyDependent.relationClass`). For
this we show that the models of `T` do (`P0153.MonadicallyNIP.monadicallyDependent_models`).
Otherwise one formula with colours has patterns of the independence property of all finite sizes in
expansions of models of `T`. By compactness, one of these expansions has patterns of all sizes.

The paper first derives a bound for the types in one formula in a monadically dependent class
(Corollary 1.2), and replaces the function symbols in `T` by relation symbols. This is not needed
here, because the structures have only the relation that `φ` defines.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace P0153

variable {L : Language.{u, v}}

/-- The theory `T` is **monadically NIP**: no expansion of a model of `T` by finitely many unary
predicates has the independence property. (A formula contains only finitely many of the predicates.
So it does not matter whether one allows infinitely many.) -/
def MonadicallyNIP (T : L.Theory) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (n : ℕ) (σ : Fin n → Set M),
    letI := coloursStructure σ
    ((L.sum (colours (Fin n))).completeTheory M).IsNIP

/-! ### One formula as a relation -/

/-- The relation symbols of the language with one relation symbol, which has `l` arguments. -/
inductive OneRel (l : ℕ) : ℕ → Type
  /-- The relation symbol. -/
  | R : OneRel l l

/-- The language with one relation symbol with `l` arguments and nothing else. -/
def oneRelation (l : ℕ) : Language.{0, 0} := ⟨fun _ => Empty, OneRel l⟩

instance (l : ℕ) : (oneRelation l).IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

instance (l : ℕ) : Finite (Σ n, (oneRelation l).Relations n) :=
  .of_surjective (fun _ : Unit => (⟨l, .R⟩ : Σ n, (oneRelation l).Relations n))
    (by rintro ⟨_, ⟨⟩⟩; exact ⟨(), rfl⟩)

variable {n m : ℕ}

/-- A formula `φ(x; y)` makes every structure `M` a structure with one relation. -/
@[reducible] def relationStructure (φ : L.Formula (Fin n ⊕ Fin m)) (M : Type w) [L.Structure M] :
    (oneRelation (n + m)).Structure M where
  RelMap | .R => fun x => φ.Realize (Sum.elim (x ∘ Fin.castAdd m) (x ∘ Fin.natAdd n))

/-- A formula of `L` is a uniform property. -/
theorem Uniform.formula {κ : Type} {α β : Type*} (φ : L.Formula β) (g : β → α) :
    Uniform (fun _ _ _ x => φ.Realize (x ∘ g) : Rel.{u, v, w} L κ α) :=
  ⟨(LHom.sumInl : L →ᴸ L.sum (colours κ)).onFormula (φ.relabel g), fun M _ σ x => by
    let := coloursStructure σ
    exact (LHom.realize_onFormula _ _).trans Formula.realize_relabel⟩

/-- Every formula in the language of one relation and colours says something that a formula of `L`
with the same colours says as well, if the relation is given by a formula of `L`. -/
theorem Uniform.of_oneRelation {κ : Type} {α : Type*} (φ : L.Formula (Fin n ⊕ Fin m)) {k : ℕ}
    (θ : ((oneRelation (n + m)).sum (colours κ)).BoundedFormula α k) :
    Uniform (L := L) (κ := κ) (fun (M : Type w) _ σ (x : α ⊕ Fin k → M) =>
      letI := relationStructure φ M
      letI := coloursStructure σ
      θ.Realize (x ∘ Sum.inl) (x ∘ Sum.inr)) := by
  have hterm {k : ℕ} (s : ((oneRelation (n + m)).sum (colours κ)).Term (α ⊕ Fin k)) :
      ∃ a, s = .var a := by
    cases s with
    | var a => exact ⟨a, rfl⟩
    | func f _ => exact f.elim Empty.elim Empty.elim
  induction θ with
  | falsum => exact (const False).congr fun _ _ _ _ => Iff.rfl
  | equal s₁ s₂ =>
    obtain ⟨a, rfl⟩ := hterm s₁
    obtain ⟨b, rfl⟩ := hterm s₂
    refine (Uniform.eq a b).congr fun M _ σ x => ?_
    simp only [BoundedFormula.Realize, Term.realize, Sum.elim_comp_inl_inr]
  | rel R ts =>
    choose g hg using fun i => hterm (ts i)
    obtain rfl : ts = fun i => .var (g i) := funext hg
    rcases R with r | r
    · cases r with
      | R =>
        refine (Uniform.formula φ (Sum.elim (g ∘ Fin.castAdd m) (g ∘ Fin.natAdd n))).congr
          fun M _ σ x => ?_
        simp only [BoundedFormula.Realize, Term.realize, Sum.elim_comp_inl_inr, Sum.comp_elim]
        rfl
    · cases r with
      | colour c =>
        refine (Uniform.colour c (g 0)).congr fun M _ σ x => ?_
        simp only [BoundedFormula.Realize, Term.realize, Sum.elim_comp_inl_inr]
        rfl
  | imp θ₁ θ₂ h₁ h₂ => exact (h₁.imp h₂).congr fun _ _ _ _ => Iff.rfl
  | @all k θ h =>
    let g : α ⊕ Fin (k + 1) → (α ⊕ Fin k) ⊕ Unit :=
      Sum.elim (.inl ∘ .inl) (Fin.snoc (fun i => .inl (.inr i)) (.inr ()))
    refine Uniform.congr (Uniform.forall_elem (P := fun M _ σ x a =>
      letI := relationStructure φ M
      letI := coloursStructure σ
      θ.Realize (x ∘ Sum.inl) (Fin.snoc (x ∘ Sum.inr) a)) ((h.relabel g).congr fun M _ σ x => ?_))
      fun _ _ _ _ => Iff.rfl
    have h1 : (x ∘ g) ∘ Sum.inr = Fin.snoc ((x ∘ Sum.inl) ∘ Sum.inr) (x (Sum.inr ())) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [g]
    rw [h1]
    rfl

/-! ### Compactness -/

/-- Every structure in the language `L` with colours consists of a structure in the language `L` and
of subsets that interpret the colours. -/
theorem exists_colours {κ : Type} {N : Type w} (S : (L.sum (colours κ)).Structure N) :
    ∃ (S₁ : L.Structure N) (σ : κ → Set N),
      S = @Language.sumStructure L (colours κ) N S₁ (coloursStructure σ) := by
  refine ⟨(LHom.sumInl : L →ᴸ L.sum (colours κ)).reduct N,
    fun c => {a | S.RelMap (Sum.inr (ColourRel.colour c) : (L.sum (colours κ)).Relations 1) ![a]},
    ?_⟩
  refine Structure.ext ?_ ?_
  · funext n f x
    rcases f with f | f
    · rfl
    · exact f.elim
  · funext n r x
    rcases r with r | r
    · rfl
    · cases r with
      | colour c =>
        have : x = ![x 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
        rw [this]
        rfl

/-- A pattern of a given size contains patterns of all smaller sizes. -/
theorem hasIndependencePropertyAt_of_le {L' : Language.{u, v}} {α β : Type}
    {ψ : L'.Formula (α ⊕ β)} {M : Type w} [L'.Structure M] {j k : ℕ} (hjk : j ≤ k)
    (h : ψ.HasIndependencePropertyAt M k) : ψ.HasIndependencePropertyAt M j := by
  obtain ⟨b, hb⟩ := h
  refine ⟨fun i => b (i.castLE hjk), fun I => ?_⟩
  obtain ⟨a, ha⟩ := hb (Fin.castLE hjk '' I)
  exact ⟨a, fun i => (ha _).trans ((Fin.castLE_injective hjk).mem_set_image)⟩

/-- **Compactness.** If a formula with colours has patterns of the independence property of all
finite sizes in models of `T` with interpretations of the colours, then one model with one
interpretation has patterns of all finite sizes. -/
theorem exists_model_forall_hasIndependencePropertyAt {T : L.Theory} {κ α β : Type} [Finite α]
    [Finite β] (ψ : (L.sum (colours κ)).Formula (α ⊕ β))
    (h : ∀ k, ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T)
      (σ : κ → Set M), letI := coloursStructure σ; ψ.HasIndependencePropertyAt M k) :
    ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T) (σ : κ → Set M),
      letI := coloursStructure σ; ∀ k, ψ.HasIndependencePropertyAt M k := by
  let Tk : ℕ → (L.sum (colours κ)).Theory := fun k =>
    LHom.sumInl.onTheory T ∪ {s | ∃ j ≤ k, s = ψ.independenceSentence j}
  have hTk : Directed (· ⊆ ·) Tk := by
    refine Monotone.directed_le fun k k' hk => Set.union_subset_union_right _ ?_
    rintro s ⟨j, hj, hs⟩
    exact ⟨j, hj.trans hk, hs⟩
  have hsat : Theory.IsSatisfiable (⋃ k, Tk k) := by
    refine (Theory.isSatisfiable_directed_union_iff hTk).2 fun k => ?_
    obtain ⟨M, _, _, _, σ, hM⟩ := h k
    let := coloursStructure σ
    have h1 : M ⊨ LHom.sumInl.onTheory (L' := L.sum (colours κ)) T :=
      (LHom.onTheory_model _ T).2 inferInstance
    have h2 : M ⊨ Tk k := (Theory.model_union_iff).2 ⟨h1, ⟨fun s ⟨j, hj, hs⟩ => hs ▸
      (ψ.realize_independenceSentence j M).2 (hasIndependencePropertyAt_of_le hj hM)⟩⟩
    exact Theory.Model.isSatisfiable M
  obtain ⟨@⟨N, S, hN, _⟩⟩ := hsat
  obtain ⟨S₁, σ, rfl⟩ := exists_colours S
  let := coloursStructure σ
  have h1 : N ⊨ LHom.sumInl.onTheory (L' := L.sum (colours κ)) T :=
    hN.mono (Set.subset_union_left.trans (Set.subset_iUnion Tk 0))
  refine ⟨N, S₁, inferInstance, (LHom.onTheory_model _ T).1 h1, σ, fun k => ?_⟩
  exact (ψ.realize_independenceSentence k N).1
    (hN.realize_of_mem _ (Set.mem_iUnion.2 ⟨k, .inr ⟨k, le_rfl, rfl⟩⟩))

/-! ### The class of all models -/

/-- The class of all models of the theory `T`. -/
def models (T : L.Theory) : Set (CategoryTheory.Bundled.{max u v} L.Structure) :=
  {M | Nonempty M ∧ M ⊨ T}

/-- If `T` is monadically NIP, then the models of `T` form a monadically dependent class. -/
theorem MonadicallyNIP.monadicallyDependent_models {T : L.Theory} (hN : MonadicallyNIP T) :
    MonadicallyDependent (models T) := by
  intro hC
  obtain ⟨r, θ, hθ⟩ := hC.exists_pattern
  -- The formula `θ(x, y) ∨ θ(y, x)` has patterns of all sizes.
  let ψ : (L.sum (colours (Fin r))).Formula (Fin 1 ⊕ Fin 1) :=
    θ.relabel ![.inr 0, .inl 0] ⊔ θ.relabel ![.inl 0, .inr 0]
  obtain ⟨M, _, _, _, σ, hM⟩ := exists_model_forall_hasIndependencePropertyAt (T := T) ψ fun k => by
    obtain ⟨M, ⟨_, _⟩, σ, a, b, -, -, hab⟩ := hθ k
    refine ⟨M, inferInstance, inferInstance, inferInstance, σ, fun i _ => a i, fun I =>
      ⟨fun _ => b I, fun i => ?_⟩⟩
    refine Iff.trans ?_ (hab i I)
    let := coloursStructure σ
    have h1 : Sum.elim (fun _ : Fin 1 => b I) (fun _ : Fin 1 => a i) ∘ ![.inr 0, .inl 0] =
        ![a i, b I] := by
      funext j
      fin_cases j <;> rfl
    have h2 : Sum.elim (fun _ : Fin 1 => b I) (fun _ : Fin 1 => a i) ∘ ![.inl 0, .inr 0] =
        ![b I, a i] := by
      funext j
      fin_cases j <;> rfl
    refine Formula.realize_sup.trans (or_congr ?_ ?_)
    · rw [Formula.realize_relabel, h1]
      rfl
    · rw [Formula.realize_relabel, h2]
      rfl
  let := coloursStructure σ
  exact hN M r σ 1 1 ψ fun k => ⟨M, inferInstance, inferInstance, inferInstance, hM k⟩

/-- A theory is monadically NIP if and only if its models form a monadically dependent class. -/
theorem monadicallyNIP_iff {T : L.Theory} :
    MonadicallyNIP T ↔ MonadicallyDependent (models T) := by
  refine ⟨fun h => h.monadicallyDependent_models, fun hC M _ _ _ n σ => ?_⟩
  let := coloursStructure σ
  refine Theory.isNIP_completeTheory fun k l φ => ?_
  obtain ⟨d, hd⟩ := Uniform.tame hC
    (P := fun _ _ σ x => Evaluates φ σ x) ⟨φ, fun _ _ _ _ => Iff.rfl⟩
  exact ⟨d + 1, fun ⟨b, hb⟩ => hd ⟨M, inferInstance⟩ ⟨inferInstance, inferInstance⟩ σ b hb⟩

/-- Every theory in the language without symbols is monadically NIP. -/
theorem monadicallyNIP_of_empty (T : Language.empty.Theory) : MonadicallyNIP T :=
  monadicallyNIP_iff.2 fun ⟨n, θ, h⟩ => monadicallyDependent_sets ⟨n, θ, fun m H =>
    let ⟨M, _, hM⟩ := h m H
    ⟨M, trivial, hM⟩⟩

/-- The models of `T` as structures with one relation, which is defined by the formula `φ`. -/
def relationClass (T : L.Theory) (φ : L.Formula (Fin n ⊕ Fin m)) :
    Set (CategoryTheory.Bundled.{max u v} (oneRelation (n + m)).Structure) :=
  {N | ∃ M ∈ models T, N = ⟨M, relationStructure φ M⟩}

/-- If the models of `T` form a monadically dependent class, then this is still true if we only keep
the relation that a formula defines. -/
theorem MonadicallyDependent.relationClass {T : L.Theory} (hT : MonadicallyDependent (models T))
    (φ : L.Formula (Fin n ⊕ Fin m)) : MonadicallyDependent (relationClass T φ) := by
  rintro ⟨r, θ, hθ⟩
  obtain ⟨θ', hθ'⟩ := ((Uniform.of_oneRelation φ θ).relabel (Sum.elim id Fin.elim0)).congr
    (Q := fun M _ σ x => letI := relationStructure φ M; Evaluates θ σ x) fun M _ σ x => by
      let := relationStructure φ M
      let := coloursStructure σ
      have : (x ∘ Sum.elim id Fin.elim0) ∘ Sum.inr = default := Subsingleton.elim _ _
      rw [this]
      rfl
  refine hT ⟨r, θ', fun k H => ?_⟩
  obtain ⟨_, ⟨M, hM, rfl⟩, σ, f, hf⟩ := hθ k H
  refine ⟨M, hM, σ, f, fun i j hij => ?_⟩
  rw [hθ', hθ']
  exact hf i j hij

/-! ### The VC-density -/

/-- Let `T` be a monadically NIP theory and `φ(x; y)` a formula, where `x` has length `n`. For every
`ε > 0` there is a constant `c` such that, in all models of `T`, there are at most
`c * |B| ^ (n + ε)` types over `B` in the formula `φ`, for all finite nonempty sets `B`. -/
theorem MonadicallyNIP.hasVCExponent {T : L.Theory} (hN : MonadicallyNIP T)
    (φ : L.Formula (Fin n ⊕ Fin m)) {ε : ℝ} (hε : 0 < ε) : T.HasVCExponent φ (n + ε) := by
  classical
  obtain ⟨c, hc⟩ := answer (hN.monadicallyDependent_models.relationClass φ) n 0 ε hε
  refine ⟨|c| * ((m : ℝ) + 1) ^ (n + ε), fun M _ _ _ B hB => ?_⟩
  -- the set of all entries of the tuples in `B`, and one more element
  let A : Finset M := insert (Classical.arbitrary M) (B.biUnion fun b => Finset.univ.image b)
  have hbA {b} (hb : b ∈ B) (j) : b j ∈ A := Finset.mem_insert_of_mem
    (Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_image_of_mem b (Finset.mem_univ j)⟩)
  have hA : A.card ≤ (m + 1) * B.card := by
    refine (Finset.card_insert_le _ _).trans ?_
    have h1 : (B.biUnion fun b => Finset.univ.image b).card ≤ B.card * m :=
      Finset.card_biUnion_le_card_mul _ _ _ fun b _ => Finset.card_image_le.trans (by simp)
    have h2 := hB.card_pos
    nlinarith
  let := relationStructure φ M
  obtain ⟨hfin, hle⟩ := hc ⟨M, relationStructure φ M⟩
    ⟨⟨M, inferInstance⟩, ⟨inferInstance, inferInstance⟩, rfl⟩ A (Finset.insert_nonempty _ _)
  -- The type of quantifier rank `0` over `A` determines the type over `B` in the formula `φ`.
  have hfac : Function.FactorsThrough (φ.typeOver (B : Set (Fin m → M)))
      (typeOver (L := oneRelation (n + m)) 0 A : (Fin n → M) → _) := by
    intro a a' h
    ext b
    refine and_congr_right fun hb => ?_
    let χ : (oneRelation (n + m)).Formula (A ⊕ Fin n) :=
      Relations.formula OneRel.R fun i => .var (Fin.append .inr (fun j => .inl ⟨b j, hbA hb j⟩) i)
    have hχ (a : Fin n → M) : χ ∈ typeOver (L := oneRelation (n + m)) 0 A a ↔
        φ.Realize (Sum.elim a b) := by
      have h1 : χ.foRank ≤ 0 := (BoundedFormula.foRank_rel (L := oneRelation (n + m)) _ _).le
      have h2 : (fun i => (Term.var (Fin.append Sum.inr (fun j => Sum.inl ⟨b j, hbA hb j⟩) i) :
          (oneRelation (n + m)).Term (A ⊕ Fin n)).realize (Sum.elim (↑) a)) = Fin.append a b := by
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [Term.realize]
      refine (and_iff_right h1).trans (Formula.realize_rel.trans ?_)
      rw [h2]
      have h3 : Fin.append a b ∘ Fin.castAdd m = a := funext fun i => by simp
      have h4 : Fin.append a b ∘ Fin.natAdd n = b := funext fun i => by simp
      show φ.Realize (Sum.elim (Fin.append a b ∘ Fin.castAdd m) (Fin.append a b ∘ Fin.natAdd n)) ↔ _
      rw [h3, h4]
    rw [← hχ, ← hχ, h]
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff _).1 hfac
  calc ((Set.range (φ.typeOver (B : Set (Fin m → M)))).ncard : ℝ)
      ≤ (Set.range (typeOver (L := oneRelation (n + m)) 0 A : (Fin n → M) → _)).ncard := by
        rw [hg, Set.range_comp]
        exact_mod_cast Set.ncard_image_le hfin
    _ ≤ c * (A.card : ℝ) ^ (n + ε) := hle
    _ ≤ |c| * (((m : ℝ) + 1) * B.card) ^ (n + ε) := by
        gcongr
        · exact le_abs_self c
        · exact_mod_cast hA
    _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]

/-- **Corollary 1.3 of the paper.** Let `T` be a complete monadically NIP theory without finite
models. Then `vc^T(n) = n` for all `n`. -/
theorem vc_eq {T : L.Theory} (hT : T.IsComplete) (hN : MonadicallyNIP T)
    (hinf : ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T], Infinite M) (n : ℕ) :
    T.vc n = n := by
  refine le_antisymm (iSup₂_le fun m φ => ?_) ?_
  · have h : T.vcDensity φ ≤ ((n : NNReal) : ENNReal) :=
      Theory.vcDensity_le_iff.2 fun ε hε => by simpa using hN.hasVCExponent φ hε
    simpa using h
  · obtain ⟨M⟩ := hT.1
    have := hinf M
    exact Theory.natCast_le_vc M n

end P0153
