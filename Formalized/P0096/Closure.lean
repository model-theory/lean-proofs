module

public import Formalized.P0096.Admissible
public import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Vandermonde

/-!
# P0096: algebraic extensions of the base field

If `F ⪯ₐ M`, then `F' ⪯ₐ M ⊔ F'` for every algebraic extension `F'` of `F`. For the proof let `E` be
an extension of general type of the algebraic closure of `F` inside `M ⊔ acl F`. The conjugates of
`E` over `M` generate a field of general type. By the invertibility of the Vandermonde matrix it is
generated over `acl F` by elements of `M`, and so these elements belong to `F`. This is the argument
of [CFT, Lemma 4.4].

## Main definitions

* `P0096.acl F`: the algebraic closure of the subfield `F` of `Ω` in `Ω`.

## Main statements

* `P0096.GeneralTypeCore.GT.image`: general type is invariant under isomorphisms of subfields.
* `P0096.GeneralTypeCore.GT.sup`: two fields of general type generate a field of general type.
* `P0096.GeneralTypeCore.Adm.sup_acl` and `P0096.GeneralTypeCore.Adm.sup_algebraic`.
-/

@[expose] public section

namespace P0096

open scoped IntermediateField

variable {Ω Ω' : Type} [Field Ω] [Field Ω']

theorem isAlgebraic_sup_closure {F : Subfield Ω} {S : Set Ω} (h : ∀ x ∈ S, IsAlgebraic F x) {x : Ω}
    (hx : x ∈ F ⊔ Subfield.closure S) : IsAlgebraic F x := by
  have h1 := IntermediateField.isAlgebraic_adjoin fun x hx ↦ (h x hx).isIntegral
  rw [sup_closure_eq] at hx
  exact (isAlgebraic_algebraMap_iff (Subtype.val_injective :
    Function.Injective (algebraMap (IntermediateField.adjoin F S) Ω))).2 (h1.isAlgebraic ⟨x, hx⟩)

/-- The algebraic closure of a subfield of `Ω` in `Ω`. -/
def acl (F : Subfield Ω) : Subfield Ω := (algebraicClosure F Ω).toSubfield

theorem mem_acl {F : Subfield Ω} {x : Ω} : x ∈ acl F ↔ IsAlgebraic F x :=
  mem_algebraicClosure_iff

theorem le_acl (F : Subfield Ω) : F ≤ acl F := fun x hx ↦
  mem_acl.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : F))

instance isAlgClosed_acl [IsAlgClosed Ω] (F : Subfield Ω) : IsAlgClosed (acl F) :=
  (algebraicClosure.isAlgClosure F Ω).isAlgClosed

section Conjugates

variable [CharZero Ω] {F M : Subfield Ω}

/-- Finitely many elements of `M ⊔ acl F` belong to `M(θ)` for some `θ` in `acl F`. -/
theorem exists_common_generator (hF : F ≤ M) (S : Finset Ω)
    (hS : (S : Set Ω) ⊆ (M ⊔ acl F : Subfield Ω)) :
    ∃ θ ∈ acl F, (S : Set Ω) ⊆ (M ⊔ Subfield.closure {θ} : Subfield Ω) := by
  classical
  have h1 : M ⊔ acl F = Subfield.closure ((M : Set Ω) ∪ acl F) := by
    rw [Subfield.closure_union, Subfield.closure_eq, Subfield.closure_eq]
  rw [h1] at hS
  obtain ⟨R, hR, hSR⟩ := exists_finset_subset_closure S.finite_toSet hS
  let R₁ := R.filter (· ∈ acl F)
  have hR₁ : ∀ y ∈ (R₁ : Set Ω), IsAlgebraic F y := fun y hy ↦
    mem_acl.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
  let K := IntermediateField.adjoin F (R₁ : Set Ω)
  have hfin : FiniteDimensional F K :=
    IntermediateField.finiteDimensional_adjoin fun y hy ↦ (hR₁ y hy).isIntegral
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F K
  have hKL : K.toSubfield ≤ acl F := by
    rw [← sup_closure_eq]
    exact sup_closure_le.2 ⟨le_acl F, fun y hy ↦ mem_acl.2 (hR₁ y hy)⟩
  refine ⟨α, hKL α.2, fun x hx ↦ ?_⟩
  refine (Subfield.closure_le.2 fun y hy ↦ ?_ : Subfield.closure (R : Set Ω) ≤ _) (hSR hx)
  rcases hR hy with hyM | hyL
  · exact (le_sup_left : M ≤ _) hyM
  have hyK : y ∈ K := IntermediateField.subset_adjoin F _
    (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hy, hyL⟩))
  have h2 : (⟨y, hyK⟩ : K) ∈ F⟮α⟯ := by
    rw [hα]
    trivial
  obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff F _).1 h2
  have h3 : y = Polynomial.aeval (α : Ω) p / Polynomial.aeval (α : Ω) q := by
    have h4 := congrArg (algebraMap K Ω) hpq
    rw [map_div₀, ← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_algebraMap_apply] at h4
    exact h4
  have h4 : ∀ p : Polynomial F, Polynomial.aeval (α : Ω) p ∈
      M ⊔ Subfield.closure {(α : Ω)} := by
    intro p
    have h5 : (α : Ω) ∈ M ⊔ Subfield.closure {(α : Ω)} := mem_sup_closure rfl
    rw [Polynomial.aeval_eq_sum_range]
    exact Subfield.sum_mem _ fun i _ ↦ Subfield.mul_mem _
      ((le_sup_left : M ≤ _) (hF (p.coeff i).2)) (Subfield.pow_mem _ h5 i)
  rw [h3]
  exact Subfield.div_mem _ (h4 p) (h4 q)

variable [IsAlgClosed Ω]

/-- The conjugates of an element `θ` of `acl F`, and the homomorphisms of `M ⊔ acl F` that map `θ`
to them. Every element of `M(θ)` is a linear combination of as many powers of `θ` as there are
conjugates. -/
theorem exists_conjugates (hF : F ≤ M) (hd : LinDisj F M (acl F)) {θ : Ω} (hθ : θ ∈ acl F) :
    ∃ (n : ℕ) (x : Fin n → Ω) (φ : Fin n → Ω → Ω), Function.Injective x ∧ (∀ l, x l ∈ acl F) ∧
      (∀ l, HomOn (φ l) ((M ⊔ acl F : Subfield Ω) : Set Ω)) ∧ (∀ l, ∀ m ∈ M, φ l m = m) ∧
      (∀ l, ∀ a ∈ acl F, φ l a ∈ acl F) ∧ (∀ l, ∀ b ∈ acl F, ∃ a ∈ acl F, φ l a = b) ∧
      (∀ l, φ l θ = x l) ∧ ∀ s ∈ M ⊔ Subfield.closure {θ},
        ∃ m : Fin n → Ω, (∀ j, m j ∈ M) ∧ s = ∑ j, m j * θ ^ (j : ℕ) := by
  classical
  have hθi : IsIntegral F θ := (mem_acl.1 hθ).isIntegral
  let p := minpoly F θ
  have hp : p.Monic := minpoly.monic hθi
  have hsep : p.Separable := (minpoly.irreducible hθi).separable
  have hcard : Fintype.card (p.rootSet Ω) = p.natDegree :=
    Polynomial.card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
  let e := Fintype.equivFinOfCardEq hcard
  let x : Fin p.natDegree → Ω := fun l ↦ e.symm l
  have hx : ∀ l, Polynomial.aeval (x l) p = 0 := fun l ↦
    (Polynomial.mem_rootSet.1 (e.symm l).2).2
  have hxa : ∀ l, x l ∈ acl F := fun l ↦ mem_acl.2 ⟨p, hp.ne_zero, hx l⟩
  -- the homomorphisms
  have key : ∀ l, ∃ φ : Ω → Ω, HomOn φ ((M ⊔ acl F : Subfield Ω) : Set Ω) ∧ (∀ m ∈ M, φ m = m) ∧
      (∀ a ∈ acl F, φ a ∈ acl F) ∧ (∀ b ∈ acl F, ∃ a ∈ acl F, φ a = b) ∧ φ θ = x l := by
    intro l
    let L := algebraicClosure F Ω
    let θ' : L := ⟨θ, hθ⟩
    let x' : L := ⟨x l, hxa l⟩
    have hθ' : IsAlgebraic F θ' := Algebra.IsAlgebraic.isAlgebraic θ'
    have h1 : Polynomial.aeval x' (minpoly F θ') = 0 := by
      have h2 : minpoly F θ' = p := (minpoly.algebraMap_eq (algebraMap L Ω).injective θ').symm
      rw [h2]
      refine Subtype.ext ?_
      have h3 := Polynomial.aeval_algebraMap_apply Ω x' p
      exact h3.symm.trans (hx l)
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' hθ' h1
    obtain ⟨g, hg, hgσ⟩ := exists_homOn (A := acl F) ((algebraMap L Ω).comp (σ : L →+* L))
    have hgF : ∀ a ∈ F, a = g a := by
      intro a ha
      rw [hgσ ⟨a, le_acl F ha⟩]
      have h2 : σ (algebraMap F L ⟨a, ha⟩) = algebraMap F L ⟨a, ha⟩ := σ.commutes _
      exact (congrArg Subtype.val h2).symm
    obtain ⟨φ, hφ, hφM, hφa⟩ := HomOn.glue (F' := F) (A' := M) (L' := acl F)
      (g := fun x : Ω ↦ x) (h := g) ⟨rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩ hg hF (le_acl F)
      hgF hd (fun y hy ↦ ⟨y, hy, rfl⟩) (fun _ hx ↦ hx)
      (fun a ha ↦ by rw [hgσ ⟨a, ha⟩]; exact (σ ⟨a, ha⟩).2) hd
    refine ⟨φ, hφ, hφM, fun a ha ↦ ?_, fun b hb ↦ ?_, ?_⟩
    · rw [hφa a ha, hgσ ⟨a, ha⟩]
      exact (σ ⟨a, ha⟩).2
    · refine ⟨σ.symm ⟨b, hb⟩, (σ.symm ⟨b, hb⟩).2, ?_⟩
      rw [hφa _ (σ.symm ⟨b, hb⟩).2, hgσ ⟨_, (σ.symm ⟨b, hb⟩).2⟩]
      exact congrArg Subtype.val (σ.apply_symm_apply ⟨b, hb⟩)
    · rw [hφa θ hθ, hgσ ⟨θ, hθ⟩]
      exact congrArg Subtype.val hσ
  choose φ h1 h2 h3 h4 h5 using key
  refine ⟨_, x, φ, fun i j hij ↦ e.symm.injective (Subtype.ext hij), hxa, h1, h2, h3, h4, h5,
    fun s hs ↦ ?_⟩
  refine (mem_sup_closure_singleton (d := p.natDegree) (c := fun i ↦ (p.coeff i : Ω))
    (fun i ↦ hF (p.coeff i).2) ?_).1 hs
  have h6 := minpoly.aeval F θ
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_smul,
    Finset.sum_range] at h6
  rw [add_comm]
  exact h6

end Conjugates

namespace GeneralTypeCore

variable {G : GeneralTypeCore} [CharZero Ω]

/-- General type is invariant under isomorphisms of subfields. -/
theorem GT.image {g : Ω → Ω'} {F E : Subfield Ω} (hg : HomOn g (E : Set Ω)) (hF : F ≤ E)
    (h : G.GT F E) : G.GT (Subfield.closure (g '' F)) (Subfield.closure (g '' E)) := by
  let F₀ : Subfield E := F.comap E.subtype
  have h1 : F₀.map E.subtype = F := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hF hx⟩, hx, rfl⟩⟩
  have h2 : (⊤ : Subfield E).map E.subtype = E := by
    ext x
    exact ⟨fun ⟨y, _, hyx⟩ ↦ hyx ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, trivial, rfl⟩⟩
  have h3 : ∀ A : Subfield E, A.map hg.toFieldHom =
      Subfield.closure (g '' (A.map E.subtype : Set Ω)) := by
    intro A
    have h4 : g '' (A.map E.subtype : Set Ω) = (A.map hg.toFieldHom : Set Ω') := by
      ext y
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, ⟨x, hx, rfl⟩, rfl⟩
    rw [h4, Subfield.closure_eq]
  have h4 := (G.map hg.toFieldHom F₀ ⊤).2 ((G.map E.subtype F₀ ⊤).1 (by rwa [h1, h2]))
  rwa [h3, h3, h1, h2] at h4

/-- Two fields of general type over the same algebraically closed field generate a field of
general type. -/
theorem GT.sup {k₀ : Subfield Ω} [IsAlgClosed k₀] {E E' : Subfield Ω} (h : G.GT k₀ E)
    (h' : G.GT k₀ E') : G.GT k₀ (E ⊔ E') :=
  G.fibre k₀ h (G.mono h.le h')

theorem gt_self (k₀ : Subfield Ω) : G.GT k₀ k₀ := by
  have := G.alg k₀ ∅ (by simp)
  simpa using this

theorem GT.finset_sup {k₀ : Subfield Ω} [IsAlgClosed k₀] {σ : Type*} (S : Finset σ)
    {E : σ → Subfield Ω} (h : ∀ i ∈ S, G.GT k₀ (E i)) : G.GT k₀ (k₀ ⊔ S.sup E) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using gt_self k₀
  | insert i S _ ih =>
    have h1 := (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)).sup
      (h i (Finset.mem_insert_self i S))
    rwa [sup_assoc, sup_comm _ (E i), ← Finset.sup_insert] at h1

variable [IsAlgClosed Ω] {F M : Subfield Ω}

omit [IsAlgClosed Ω] in
theorem Adm.linDisj_acl (h : G.Adm F M) : LinDisj F M (acl F) :=
  linDisj_of_isAlgebraic h.1 (le_acl F) (fun _ hx hx' ↦ h.mem_of_isAlgebraic hx hx')
    fun _ hx ↦ mem_acl.1 hx

/-- Admissible extensions stay admissible over the algebraic closure of the base field. -/
theorem Adm.sup_acl (h : G.Adm F M) : G.Adm (acl F) (M ⊔ acl F) := by
  classical
  have hd := h.linDisj_acl
  refine ⟨le_sup_right, fun E hE hG ↦ ?_⟩
  obtain ⟨S, rfl⟩ := G.fg hG
  obtain ⟨θ, hθ, hSθ⟩ := exists_common_generator h.1 S (sup_closure_le.1 hE).2
  obtain ⟨n, x, φ, hx, hxa, hφ, hφM, hφa, hφa', hφθ, hrep⟩ := exists_conjugates h.1 hd hθ
  choose m hmM hm using fun s : S ↦ hrep s (hSθ s.2)
  let E₀ := acl F ⊔ Subfield.closure (S : Set Ω)
  have hφs : ∀ l (s : S), φ l s = ∑ j, m s j * x l ^ (j : ℕ) := by
    intro l s
    have hθM : θ ∈ M ⊔ acl F := (le_sup_right : acl F ≤ _) hθ
    have hmM' : ∀ j, m s j ∈ M ⊔ acl F := fun j ↦ (le_sup_left : M ≤ _) (hmM s j)
    conv_lhs => rw [hm s]
    rw [(hφ l).toSubring.sum _ _ fun j ↦ Subfield.mul_mem _ (hmM' j) (Subfield.pow_mem _ hθM _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hφ l).mul _ (hmM' j) _ (Subfield.pow_mem _ hθM _), hφM l _ (hmM s j),
      (hφ l).toSubring.pow hθM, hφθ]
  -- the conjugates generate a field of general type
  let E₂ := acl F ⊔ Finset.univ.sup fun l ↦ Subfield.closure (φ l '' E₀)
  have h2 : G.GT (acl F) E₂ := by
    refine GT.finset_sup _ fun l _ ↦ ?_
    have h3 := hG.image ((hφ l).mono hE) le_sup_left
    have h4 : Subfield.closure (φ l '' (acl F : Set Ω)) = acl F := by
      refine le_antisymm (Subfield.closure_le.2 ?_) fun b hb ↦ ?_
      · rintro _ ⟨a, ha, rfl⟩
        exact hφa l a ha
      · obtain ⟨a, ha, hab⟩ := hφa' l b hb
        exact Subfield.subset_closure ⟨a, ha, hab⟩
    rwa [h4] at h3
  have hφE : ∀ l, ∀ y ∈ E₀, φ l y ∈ E₂ := fun l y hy ↦
    (le_sup_right : Finset.univ.sup _ ≤ E₂) ((Finset.le_sup (f := fun l ↦
      Subfield.closure (φ l '' (E₀ : Set Ω))) (Finset.mem_univ l)) (Subfield.subset_closure
        ⟨y, hy, rfl⟩))
  -- it is generated by elements of `M`
  let X : Finset Ω := Finset.univ.image fun q : S × Fin n ↦ m q.1 q.2
  let E₃ := F ⊔ Subfield.closure (X : Set Ω)
  have hmX : ∀ s j, m s j ∈ E₃ := fun s j ↦
    mem_sup_closure (Finset.mem_image_of_mem _ (Finset.mem_univ (s, j)))
  have hE₃M : E₃ ≤ M := by
    refine sup_closure_le.2 ⟨h.1, fun y hy ↦ ?_⟩
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact hmM q.1 q.2
  have h3 : acl F ⊔ E₃ = E₂ := by
    refine le_antisymm (sup_le le_sup_left (sup_closure_le.2 ⟨(le_acl F).trans le_sup_left,
      fun y hy ↦ ?_⟩)) (sup_le le_sup_left (Finset.sup_le fun l _ ↦ Subfield.closure_le.2 ?_))
    · obtain ⟨⟨s, k⟩, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      let V : Matrix (Fin n) (Fin n) (acl F) := Matrix.vandermonde fun l ↦ ⟨x l, hxa l⟩
      have hV : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.2 fun i j hij ↦
        hx (congrArg (fun z : acl F ↦ (z : Ω)) hij)
      have h4 : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.2 hV)
      have h5 : m s k = ∑ l, ((V⁻¹ k l : acl F) : Ω) * φ l s := by
        have h6 : ∀ j : Fin n, ∑ l, ((V⁻¹ k l : acl F) : Ω) * x l ^ (j : ℕ) =
            if k = j then 1 else 0 := by
          intro j
          have h7 := congrArg (fun z : acl F ↦ (z : Ω)) (congrFun (congrFun h4 k) j)
          rw [Matrix.mul_apply, Matrix.one_apply] at h7
          push_cast at h7
          refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans (h7.trans ?_)
          · have h8 : ((V l j : acl F) : Ω) = x l ^ (j : ℕ) := rfl
            rw [h8]
          · split_ifs <;> rfl
        simp_rw [hφs, Finset.mul_sum]
        rw [Finset.sum_comm]
        have h7 : ∀ j : Fin n, ∑ l, ((V⁻¹ k l : acl F) : Ω) * (m s j * x l ^ (j : ℕ)) =
            m s j * if k = j then 1 else 0 := by
          intro j
          rw [← h6, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
        simp_rw [h7]
        simp
      rw [h5]
      exact Subfield.sum_mem _ fun l _ ↦ Subfield.mul_mem _
        ((le_sup_left : acl F ≤ E₂) (Subtype.prop _)) (hφE l s (mem_sup_closure s.2))
    · rintro _ ⟨y, hy, rfl⟩
      refine (hφ l).maps_sup_closure hE (fun a ha ↦ (le_sup_left : acl F ≤ _) (hφa l a ha))
        (fun s hs ↦ ?_) hy
      have h4 := hφs l ⟨s, hs⟩
      rw [h4]
      exact Subfield.sum_mem _ fun j _ ↦ Subfield.mul_mem _
        ((le_sup_right : E₃ ≤ _) (hmX _ j)) (Subfield.pow_mem _
          ((le_sup_left : acl F ≤ _) (hxa l)) _)
  -- so it is trivial
  have h4 : G.GT F E₃ := G.descend (le_acl F) le_sup_left (hd.mono_left hE₃M) (by rwa [h3])
  have h5 : E₃ ≤ F := h.2 _ hE₃M h4
  refine sup_closure_le.2 ⟨le_rfl, fun s hs ↦ ?_⟩
  have h6 : s = ∑ j, m ⟨s, hs⟩ j * θ ^ (j : ℕ) := hm ⟨s, hs⟩
  rw [SetLike.mem_coe, h6]
  exact Subfield.sum_mem _ fun j _ ↦ Subfield.mul_mem _ (le_acl F (h5 (hmX _ j)))
    (Subfield.pow_mem _ hθ _)

/-- Admissible extensions stay admissible over algebraic extensions of the base field. -/
theorem Adm.sup_algebraic (h : G.Adm F M) {F' : Subfield Ω} (hF : F ≤ F')
    (hF' : ∀ x ∈ F', IsAlgebraic F x) : G.Adm F' (M ⊔ F') := by
  have hF'a : F' ≤ acl F := fun x hx ↦ mem_acl.2 (hF' x hx)
  refine ⟨le_sup_right, fun E hE hG ↦ ?_⟩
  have h1 : E ≤ acl F := h.sup_acl.le_of_gt hF'a hG (hE.trans (sup_le_sup_left hF'a M))
  have h2 := h.linDisj_acl.base_right hF hF'a h.1
  rw [sup_comm] at h2
  exact fun x hx ↦ h2.mem_of_mem (hE hx) (h1 hx)

end GeneralTypeCore

end P0096
