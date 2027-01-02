module

public import Formalized.Common.Trichotomy.Defs
public import Formalized.P0010.General.Dimension
public import PaperLib.ModelTheory.Stability.DefinableClosure
import Formalized.Common.DefinableChoice
import Formalized.Common.DefinableRelations
import Formalized.Common.OMinimalFiniteFibers
import Formalized.P0010.General.FieldTheorem
import Formalized.P0010.Setup.Basic

/-!
# The dimension of a strongly minimal structure that is not locally modular

Let `R` be an o-minimal expansion of an ordered field, and let `M` be a strongly minimal structure
that is a reduct of a structure interpreted in `R` and that is not locally modular. We show that the
dimension of `M` is `2` (`P0010.hasDim_two`). This is the first statement of Corollary 1.3(ii) of
the paper.

The elements of `M` are represented by tuples from `R`. By definable choice there is a definable
set of tuples that contains exactly one representative of every element, and the dimension of `M` is
the dimension of such a set. By the main theorem there is a definable relation between `R ^ 2`, the
universe of the field `R[i]`, and `M` whose projections have finite fibres and images with finite
complements. So both sets have the same dimension.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language Trichotomy

universe u v u' v' w w'

namespace P0010

variable {L : Language.{u, v}} {R : Type w} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [L.Structure R] {L' : Language.{u', v'}} {M : Type w'} [L'.Structure M]

/-- **Representatives.** In an o-minimal expansion of an ordered field there is a definable set that
contains exactly one representative of every element of `M`. This is the case of a language with a
symbol for the order. -/
private theorem exists_representatives_aux [L.IsOrdered] [L.OrderedStructure R] [L.IsOMinimal R]
    [DefinableField L R] (I : InducedReduct L R L' M) :
    ∃ A : Set (Fin I.n → R), L.IsDefinableSetOver (univ : Set R) A ∧ A ⊆ I.carrier ∧
      BijOn I.proj A univ := by
  have hE₀ : L.DefinableOver (univ : Set R) fun p : (Fin I.n → R) × (Fin I.n → R) =>
      (p.1 ∈ I.carrier ∧ p.2 ∈ I.carrier) ∧ I.proj p.1 = I.proj p.2 := by
    have h := I.definable 2 {v | v 0 = v 1} (isDefinableSetOver_iff_definable.1 (by
      change L'.DefinableOver (univ : Set M) fun v : Fin 2 → M => v 0 = v 1
      fun_prop))
    refine (congrArg (L.DefinableOver (univ : Set R)) (funext fun p => propext ?_)).mp
      (DefinableOver.comp (isDefinableSetOver_iff_definable.2 h)
        (g := fun (p : (Fin I.n → R) × (Fin I.n → R)) (q : Fin 2 × Fin I.n) =>
          (![p.1, p.2] : Fin 2 → Fin I.n → R) q.1 q.2) (by fun_prop))
    rw [mem_ofPred_eq, Fin.forall_fin_two]
    rfl
  -- the tuples that represent the same element as `y`
  let E (y : Fin I.n → R) : Set (Fin I.n → R) :=
    {y' | (y ∈ I.carrier ∧ y' ∈ I.carrier) ∧ I.proj y = I.proj y'}
  have hE : L.DefinableOver (univ : Set R) E := .ofPred hE₀
  have hcar : L.IsDefinableSetOver (univ : Set R) I.carrier :=
    (congrArg (L.DefinableOver (univ : Set R)) (funext fun y => propext
      ⟨fun h => h.1.1, fun h => ⟨⟨h, h⟩, rfl⟩⟩)).mp
        (hE₀.comp (g := fun y : Fin I.n → R => (y, y)) (by fun_prop))
  have hpick (y : Fin I.n → R) (hy : y ∈ I.carrier) : pickTuple (E y) ∈ E y :=
    pickTuple_mem (hE.isDefinableSetOver (.const_tuple fun i =>
      (L.dcl R).le_closure _ (mem_univ (y i)))) ⟨y, ⟨hy, hy⟩, rfl⟩
  have hEeq (y y' : Fin I.n → R) (hy : y ∈ I.carrier) (hy' : y' ∈ I.carrier)
      (h : I.proj y = I.proj y') : E y = E y' := by
    ext z
    change (_ ∧ _) ∧ I.proj y = I.proj z ↔ (_ ∧ _) ∧ I.proj y' = I.proj z
    rw [h]
    exact and_congr_left' (and_congr_left' (iff_of_true hy hy'))
  refine ⟨{y | y ∈ I.carrier ∧ pickTuple (E y) = y}, ?_, fun y hy => hy.1, fun y _ => mem_univ _,
    fun y hy y' hy' h => ?_, fun x _ => ?_⟩
  · refine .and hcar ?_
    fun_prop
  · rw [← hy.2, ← hy'.2, hEeq y y' hy.1 hy'.1 h]
  · obtain ⟨y, hy, rfl⟩ := I.surjOn (mem_univ x)
    obtain ⟨⟨-, h₁⟩, h₂⟩ := hpick y hy
    exact ⟨pickTuple (E y), ⟨h₁, by rw [← hEeq y _ hy h₁ h₂]⟩, h₂.symm⟩

/-- The theorem on the dimension for a language with a symbol for the order. The set `G` is the
graph of the isomorphism between the field and `R[i]`. -/
private theorem dimension_eq_two [L.IsOrdered] [L.OrderedStructure R] [L.IsOMinimal R]
    (I : InducedReduct L R L' M) (D : InterpRing L' M (QuadraticAlgebra R (-1) 0))
    (hG : L.IsDefinableSetOver (univ : Set R) {z : (Fin D.n × Fin I.n) ⊕ Fin 2 → R |
      (∀ i, (fun j => z (.inl (i, j))) ∈ I.carrier) ∧
      (fun i => I.proj fun j => z (.inl (i, j))) ∈ D.carrier ∧
      D.proj (fun i => I.proj fun j => z (.inl (i, j))) = ⟨z (.inr 0), z (.inr 1)⟩})
    {Γ : Set (QuadraticAlgebra R (-1) 0 × M)} (hΓ : D.IsDefinableRel Γ)
    (hfin : IsFiniteCorrespondence Γ) {A : Set (Fin I.n → R)}
    (hA : L.IsDefinableSetOver (univ : Set R) A) (hAI : A ⊆ I.carrier)
    (hbij : BijOn I.proj A univ) : L.dimension R A = (2 : ℕ) := by
  obtain ⟨hΓ₁, hΓ₂, hΓ₃, hΓ₄⟩ := hfin
  -- the relation between `R ^ 2` and the representatives
  let Δ : (Fin 2 → R) → (Fin I.n → R) → Prop := fun a y =>
    y ∈ A ∧ ((⟨a 0, a 1⟩ : QuadraticAlgebra R (-1) 0), I.proj y) ∈ Γ
  have hΔ : L.DefinableOver (univ : Set R) fun p : (Fin 2 → R) × (Fin I.n → R) => Δ p.1 p.2 := by
    have h₁ := I.definable (D.n + 1) _ (hΓ.preimage_comp (finSumFinEquiv (m := D.n) (n := 1)))
    have h₂ : L.DefinableOver (univ : Set R) fun p : (Fin 2 → R) × (Fin I.n → R) =>
        p.2 ∈ A ∧ ∃ w : Fin D.n × Fin I.n → R,
          Sum.elim w p.1 ∈ {z : (Fin D.n × Fin I.n) ⊕ Fin 2 → R |
            (∀ i, (fun j => z (.inl (i, j))) ∈ I.carrier) ∧
            (fun i => I.proj fun j => z (.inl (i, j))) ∈ D.carrier ∧
            D.proj (fun i => I.proj fun j => z (.inl (i, j))) = ⟨z (.inr 0), z (.inr 1)⟩} ∧
          (fun q : Fin (D.n + 1) × Fin I.n => (Fin.append (fun i j => w (i, j))
            (fun _ : Fin 1 => p.2) : Fin (D.n + 1) → Fin I.n → R) q.1 q.2) ∈
              {z : Fin (D.n + 1) × Fin I.n → R | (∀ i, (fun j => z (i, j)) ∈ I.carrier) ∧
                (fun i => I.proj fun j => z (i, j)) ∈ (fun g : Fin (D.n + 1) → M =>
                  g ∘ finSumFinEquiv) ⁻¹' {z : Fin D.n ⊕ Fin 1 → M | z ∘ Sum.inl ∈ D.carrier ∧
                    (D.proj (z ∘ Sum.inl), z (Sum.inr 0)) ∈ Γ}} := by
      refine .and (hA.comp .snd) (.exists_tuple (.and (hG.comp (by fun_prop)) ?_))
      refine DefinableOver.comp (isDefinableSetOver_iff_definable.2 h₁) (.pi fun q => ?_)
      obtain ⟨i, j⟩ := q
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Fin.append_left]
        fun_prop
      · simp only [Fin.append_right]
        fun_prop
    refine (congrArg (L.DefinableOver (univ : Set R)) (funext fun p => propext ?_)).mp h₂
    have h₃ (w : Fin D.n × Fin I.n → R) (y : Fin I.n → R) :
        (fun i => I.proj fun j => (Fin.append (fun i j => w (i, j))
          (fun _ : Fin 1 => y) : Fin (D.n + 1) → Fin I.n → R) i j) =
            Fin.append (fun i => I.proj fun j => w (i, j)) fun _ : Fin 1 => I.proj y := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
    have h₄ (x : Fin D.n → M) (m : M) :
        (Fin.append x (fun _ : Fin 1 => m) ∘ finSumFinEquiv) ∘ Sum.inl = x ∧
          (Fin.append x (fun _ : Fin 1 => m) ∘ finSumFinEquiv) (Sum.inr 0) = m :=
      ⟨funext fun i => by simp, by simp⟩
    constructor
    · rintro ⟨hy, w, ⟨-, -, hw⟩, -, hwy⟩
      refine ⟨hy, ?_⟩
      rw [h₃, mem_preimage, mem_ofPred_eq, (h₄ _ _).1, (h₄ _ _).2] at hwy
      have h₅ := hwy.2
      change D.proj (fun i => I.proj fun j => w (i, j)) = _ at hw
      rw [hw] at h₅
      exact h₅
    · rintro ⟨hy, h₅⟩
      refine ⟨hy, ?_⟩
      obtain ⟨t, ht, ht'⟩ := D.surjOn (mem_univ (⟨p.1 0, p.1 1⟩ : QuadraticAlgebra R (-1) 0))
      choose r hr hr' using fun i => I.surjOn (mem_univ (t i))
      have h₆ : (fun i => I.proj fun j => r i j) = t := funext hr'
      refine ⟨fun q => r q.1 q.2, ⟨hr, ?_, ?_⟩, ?_, ?_⟩
      · change (fun i => I.proj fun j => r i j) ∈ D.carrier
        rwa [h₆]
      · change D.proj (fun i => I.proj fun j => r i j) = _
        rw [h₆, ht']
        rfl
      · intro i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · simp only [Fin.append_left]
          exact hr i
        · simp only [Fin.append_right]
          exact hAI hy
      · refine (congrArg (· ∈ _) (h₃ (fun q => r q.1 q.2) p.2)).mpr ?_
        rw [mem_preimage, mem_ofPred_eq, (h₄ _ _).1, (h₄ _ _).2]
        change (fun i => I.proj fun j => r i j) ∈ D.carrier ∧
          (D.proj (fun i => I.proj fun j => r i j), I.proj p.2) ∈ Γ
        rw [h₆, ht']
        exact ⟨ht, h₅⟩
  -- the fibres are finite
  have hinj : Function.Injective fun a : Fin 2 → R => (⟨a 0, a 1⟩ : QuadraticAlgebra R (-1) 0) :=
    fun a b h => funext (Fin.forall_fin_two.2 (QuadraticAlgebra.ext_iff.1 h))
  have hfib₁ (a : Fin 2 → R) : {y | Δ a y}.Finite := by
    refine Set.Finite.of_finite_image ((hΓ₁ ⟨a 0, a 1⟩).subset ?_)
      (hbij.injOn.mono fun y hy => hy.1)
    rintro _ ⟨y, hy, rfl⟩
    exact hy.2
  have hfib₂ (y : Fin I.n → R) : {a | Δ a y}.Finite :=
    ((hΓ₂ (I.proj y)).preimage hinj.injOn).subset fun a ha => ha.2
  have hzero {n : ℕ} {P : (Fin n → R) → Prop} (h : ∃ x, P x) :
      ((0 : ℕ) : WithBot ℕ∞) ≤ L.dimension R {x | P x} := by
    simpa using dimension_nonneg (L := L) (M := R) (A := {x | P x}) h
  -- the two images
  let B₁ : Set (Fin 2 → R) := {a | ∃ y, Δ a y}
  have hB₁ : L.IsDefinableSetOver (univ : Set R) B₁ := .exists_tuple hΔ
  let A₁ : Set (Fin I.n → R) := {y | ∃ a, Δ a y}
  have hA₁ : L.IsDefinableSetOver (univ : Set R) A₁ :=
    .exists_tuple (hΔ.comp (g := fun p : (Fin I.n → R) × (Fin 2 → R) => (p.2, p.1)) (by fun_prop))
  have h₁ : L.dimension R B₁ ≤ L.dimension R A := by
    simpa using dimension_add_le_dimension_add hΔ (A := B₁) (B := A) (e := 0) (e' := 0)
      (fun a y h => h.1) (fun a ha => hzero ha) fun y _ => by
        simpa using dimension_le_zero_of_finite (L := L) (M := R) (hfib₂ y)
  have h₂ : L.dimension R A₁ ≤ L.dimension R (univ : Set (Fin 2 → R)) := by
    simpa using dimension_add_le_dimension_add (Γ := fun y a => Δ a y)
      (hΔ.comp (g := fun p : (Fin I.n → R) × (Fin 2 → R) => (p.2, p.1)) (by fun_prop))
      (A := A₁) (B := univ) (e := 0) (e' := 0) (fun _ _ _ => mem_univ _) (fun y hy => hzero hy)
        fun a _ => by simpa using dimension_le_zero_of_finite (L := L) (M := R) (hfib₁ a)
  -- their complements are finite
  have h₃ : B₁ᶜ.Finite := by
    refine (hΓ₃.preimage hinj.injOn).subset fun a ha ⟨m, hm⟩ => ha ?_
    obtain ⟨y, hy, rfl⟩ := hbij.surjOn (mem_univ m)
    exact ⟨y, hy, hm⟩
  have h₄ : (A \ A₁).Finite := by
    refine Set.Finite.of_finite_image (hΓ₄.subset ?_) (hbij.injOn.mono sdiff_subset)
    rintro _ ⟨y, hy, rfl⟩ ⟨x, hx⟩
    exact hy.2 ⟨![x.re, x.im], hy.1, hx⟩
  have h₅ : L.dimension R (univ : Set (Fin 2 → R)) = (2 : ℕ) := by
    refine le_antisymm (dimension_le_natCast (.const_prop True)) ?_
    rw [← dimension_box (L := L) (M := R) (d := 2) (a := 0) (b := 1) fun _ => zero_lt_one]
    exact dimension_mono (subset_univ _)
  have h₆ : L.dimension R B₁ᶜ ≤ 0 := dimension_le_zero_of_finite h₃
  have h₇ : L.dimension R (A \ A₁) ≤ 0 := dimension_le_zero_of_finite h₄
  have h₀ : ¬ ((2 : ℕ) : WithBot ℕ∞) ≤ 0 := by
    exact_mod_cast (by decide : ¬ (2 : ℕ) ≤ 0)
  refine le_antisymm ?_ ?_
  · have h : A ⊆ A₁ ∪ A \ A₁ := fun y hy => (em (y ∈ A₁)).imp id fun h => ⟨hy, h⟩
    refine (dimension_mono h).trans ?_
    rw [dimension_union hA₁, max_le_iff]
    exact ⟨h₂.trans h₅.le, h₇.trans (by exact_mod_cast Nat.zero_le 2)⟩
  · refine le_trans ?_ h₁
    have h := h₅
    rw [← union_compl_self B₁, dimension_union hB₁] at h
    rcases le_max_iff.1 h.ge with h | h
    · exact h
    · exact (h₀ (h.trans h₆)).elim

/-- **The dimension is two.** Let `R` be an o-minimal expansion of an ordered field, and let `M` be
a strongly minimal structure that is a reduct of a structure interpreted in `R` and that is not
locally modular. Then `dim M = 2`. Here the dimension of `M` is the dimension of a definable set of
tuples that contains exactly one representative of every element of `M`: there is such a set, and
all sets of this kind have dimension `2`. -/
theorem hasDim_two [L.IsOMinimal R]
    (hlt : (univ : Set R).Definable L {z : Fin 2 → R | z 0 < z 1})
    (hadd : (univ : Set R).Definable L {z : Fin 3 → R | z 0 + z 1 = z 2})
    (hmul : (univ : Set R).Definable L {z : Fin 3 → R | z 0 * z 1 = z 2})
    (hM : L'.IsStronglyMinimal M) (I : InducedReduct L R L' M) (hlm : ¬ IsLocallyModular L' M) :
    (∃ A : Set (Fin I.n → R), (univ : Set R).Definable L A ∧ A ⊆ I.carrier ∧
      BijOn I.proj A univ) ∧
    ∀ A : Set (Fin I.n → R), (univ : Set R).Definable L A → A ⊆ I.carrier →
      BijOn I.proj A univ → HasDim 2 A := by
  -- the language of all definable relations of `R` has a symbol for the order
  have hle : L.IsDefinableSetOver (univ : Set R) {z : Fin 2 → R | z 0 ≤ z 1} := by
    have h := (definableOver_iff_definable.2 hlt).comp (g := fun z : Fin 2 → R => ![z 1, z 0])
      (by fun_prop)
    exact (congrArg (L.DefinableOver univ) (funext fun z => propext not_lt)).mp h.not
  let _ : (definableRel L R).IsOrdered := ⟨⟨_, hle⟩⟩
  have _ : (definableRel L R).OrderedStructure R := ⟨fun x => Iff.rfl⟩
  have hdef {n : ℕ} (S : Set (Fin n → R)) :
      (∅ : Set R).Definable (definableRel L R) S ↔ (univ : Set R).Definable L S := by
    rw [← isDefinableSetOver_iff_definable, ← isDefinableSetOver_iff_definable]
    exact isDefinableSetOver_definableRel_iff
  have _ : DefinableField (definableRel L R) R := by
    constructor
    · exact definableOver_iff_definableFun.1 (.of_graph
        ((definableOver_iff_definable.2 ((hdef _).2 hadd)).comp
          (g := fun p : (Fin 2 → R) × R => ![p.1 0, p.1 1, p.2]) (by fun_prop)))
    · exact definableOver_iff_definableFun.1 (.of_graph
        ((definableOver_iff_definable.2 ((hdef _).2 hmul)).comp
          (g := fun p : (Fin 2 → R) × R => ![p.1 0, p.1 1, p.2]) (by fun_prop)))
  have _ : (definableRel L R).IsOMinimal R := ⟨fun S hS =>
    IsOMinimal.isFiniteUnionOfPointsAndIntervals_of_definable₁ (L := L)
      ((definable_univ_iff hdef _).1 hS)⟩
  have hdef' {α : Type} [Finite α] (S : Set (α → R)) :
      (definableRel L R).IsDefinableSetOver (univ : Set R) S ↔ (univ : Set R).Definable L S :=
    isDefinableSetOver_iff_definable.trans (definable_univ_iff hdef S)
  let I' : InducedReduct (definableRel L R) R L' M :=
    { n := I.n
      carrier := I.carrier
      proj := I.proj
      surjOn := I.surjOn
      definable := fun k S hS => (definable_univ_iff hdef _).2 (I.definable k S hS) }
  obtain ⟨-, D, -, hG, Γ, hΓ, hfin⟩ := exists_stronglyMinimal_field hlt hadd hmul hM I hlm
  refine ⟨?_, fun A hA hAI hbij => ?_⟩
  · obtain ⟨A, hA, h⟩ := exists_representatives_aux (L := definableRel L R) I'
    exact ⟨A, (hdef' A).1 hA, h⟩
  · exact (hasDim_iff (L := definableRel L R) ((hdef' A).2 hA)).2
      (dimension_eq_two I' D ((hdef' _).2 hG) hΓ hfin ((hdef' A).2 hA) hAI hbij)

end P0010
