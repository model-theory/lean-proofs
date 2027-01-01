module

public import Formalized.Common.Monster.Imaginary
import Formalized.Common.Monster.ImaginaryForking
import Formalized.Common.Supersimple

/-!
# Imaginary elements in elementary extensions

Let `f : N → M` be an elementary embedding. Each sort of imaginary elements of `M` gives a sort of
imaginary elements of `N`, with the same formula.

* `FirstOrder.Language.ImaginarySort.comap`: this sort.
* `FirstOrder.Language.ImaginarySort.exists_comap_eq`: all sorts of imaginary elements of `N` arise
  in this way.
* `FirstOrder.Language.Imaginary.of_mem_aclEq_comap_iff`: algebraicity of an imaginary element with
  a representative in `N` is the same in `N` and in `M`.
* `FirstOrder.Language.Imaginary.exists_of_eq_of_mem_aclEq`: an imaginary element of `M` that is
  algebraic over a subset of `N` has a representative in `N`.
-/

@[expose] public section

universe u v w₁ w₂

open Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {N : Type w₁} {M : Type w₂} [L.Structure N] [L.Structure M]
  (f : N ↪ₑ[L] M)

/-- The sort of imaginary elements of the elementary substructure `N` of `M` that belongs to a sort
of imaginary elements of `M`. -/
def ImaginarySort.comap (S : ImaginarySort L M) : ImaginarySort L N where
  arity := S.arity
  rel := S.rel.comap (f ∘ ·)
  definable := by
    obtain ⟨θ, hθ⟩ := empty_definable_iff.1 S.definable
    refine empty_definable_iff.2 ⟨θ, ?_⟩
    ext x
    have := Set.ext_iff.1 hθ (f ∘ x)
    rw [mem_ofPred_eq, mem_ofPred_eq, f.map_formula] at this
    exact this

theorem ImaginarySort.comap_rel (S : ImaginarySort L M) {x y : Fin S.arity → N} :
    (S.comap f).rel x y ↔ S.rel (f ∘ x) (f ∘ y) := Iff.rfl

private theorem comp_map_inl {K : Type*} {k : ℕ} (w : (Fin k ⊕ Fin k) ⊕ Fin k → K) :
    w ∘ (Sum.map Sum.inl id : Fin k ⊕ Fin k → (Fin k ⊕ Fin k) ⊕ Fin k) =
      Sum.elim (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inr) := by
  funext i
  rcases i with i | i <;> rfl

private theorem comp_map_inr {K : Type*} {k : ℕ} (w : (Fin k ⊕ Fin k) ⊕ Fin k → K) :
    w ∘ (Sum.map Sum.inr id : Fin k ⊕ Fin k → (Fin k ⊕ Fin k) ⊕ Fin k) =
      Sum.elim (w ∘ Sum.inl ∘ Sum.inr) (w ∘ Sum.inr) := by
  funext i
  rcases i with i | i <;> rfl

/-- Every sort of imaginary elements of `N` belongs to a sort of imaginary elements of `M`. -/
theorem ImaginarySort.exists_comap_eq (S' : ImaginarySort L N) :
    ∃ S : ImaginarySort L M, S.comap f = S' := by
  obtain ⟨k, r, hr⟩ := S'
  obtain ⟨θ, hθ⟩ := empty_definable_iff.1 hr
  have hθ' (x y : Fin k → N) : r x y ↔ θ.Realize (Sum.elim x y) := Set.ext_iff.1 hθ (Sum.elim x y)
  -- a formula that is true for all tuples of `N` is true for all tuples of `M`
  have key {α : Type} [Finite α] (φ : L.Formula α) (h : ∀ x : α → N, φ.Realize x) (x : α → M) :
      φ.Realize x := by
    by_contra hx
    obtain ⟨x', hx'⟩ := f.exists_forall_realize (ι := Unit) (s := {()}) (β := fun _ => Empty)
      (φ := fun _ => (φ.not.relabel Sum.inl : L.Formula (α ⊕ Empty))) (b := fun _ => Empty.elim)
      (a := x) fun _ _ => by
        rw [Formula.realize_relabel, Sum.elim_comp_inl, Formula.realize_not]
        exact hx
    have := hx' () (by simp)
    rw [Formula.realize_relabel, Sum.elim_comp_inl, Formula.realize_not] at this
    exact this (h x')
  have hrefl (x : Fin k → M) : θ.Realize (Sum.elim x x) := by
    have := key (θ.relabel (Sum.elim id id)) (fun x => by
      rw [Formula.realize_relabel, Sum.comp_elim]
      exact (hθ' x x).1 (r.refl' x)) x
    rwa [Formula.realize_relabel, Sum.comp_elim] at this
  have hsymm (x y : Fin k → M) (h : θ.Realize (Sum.elim x y)) : θ.Realize (Sum.elim y x) := by
    have := key (θ.imp (θ.relabel Sum.swap)) (fun z => BoundedFormula.realize_imp.2 fun hz => by
      refine Formula.realize_relabel.2 ?_
      rw [← Sum.elim_comp_inl_inr z, Sum.elim_swap]
      refine (hθ' _ _).1 (r.symm' ((hθ' _ _).2 ?_))
      rw [Sum.elim_comp_inl_inr]
      exact hz) (Sum.elim x y)
    have h' := Formula.realize_relabel.1 (BoundedFormula.realize_imp.1 this h)
    rwa [Sum.elim_swap] at h'
  have htrans (x y z : Fin k → M) (h : θ.Realize (Sum.elim x y)) (h' : θ.Realize (Sum.elim y z)) :
      θ.Realize (Sum.elim x z) := by
    have := key ((θ.relabel Sum.inl : L.Formula ((Fin k ⊕ Fin k) ⊕ Fin k)).imp
      ((θ.relabel (Sum.map Sum.inr id)).imp (θ.relabel (Sum.map Sum.inl id)))) (fun w =>
      BoundedFormula.realize_imp.2 fun h₁ => BoundedFormula.realize_imp.2 fun h₂ => by
        replace h₁ := Formula.realize_relabel.1 h₁
        replace h₂ := Formula.realize_relabel.1 h₂
        refine Formula.realize_relabel.2 ?_
        rw [comp_map_inr] at h₂
        rw [comp_map_inl]
        refine (hθ' _ _).1 (r.trans' ((hθ' _ _).2 ?_) ((hθ' _ _).2 h₂))
        rw [← Sum.elim_comp_inl_inr (w ∘ Sum.inl)] at h₁
        exact h₁) (Sum.elim (Sum.elim x y) z)
    have h₃ := BoundedFormula.realize_imp.1 (BoundedFormula.realize_imp.1 this
      (Formula.realize_relabel.2 h)) (Formula.realize_relabel.2 (by rw [comp_map_inr]; exact h'))
    have h₄ := Formula.realize_relabel.1 h₃
    rw [comp_map_inl] at h₄
    exact h₄
  refine ⟨⟨k, ⟨fun x y => θ.Realize (Sum.elim x y), hrefl, hsymm _ _, htrans _ _ _⟩, ?_⟩, ?_⟩
  · refine empty_definable_iff.2 ⟨θ, ?_⟩
    ext x
    rw [mem_ofPred_eq, mem_ofPred_eq]
    exact iff_of_eq (congrArg θ.Realize (Sum.elim_comp_inl_inr x))
  · have : (⟨fun x y => θ.Realize (Sum.elim x y), hrefl, hsymm _ _, htrans _ _ _⟩ :
        Setoid (Fin k → M)).comap (f ∘ ·) = r := by
      ext x y
      change θ.Realize (Sum.elim (f ∘ x) (f ∘ y)) ↔ r x y
      rw [← Sum.comp_elim, f.map_formula, hθ']
    unfold ImaginarySort.comap
    congr

/-- The formula that says that every tuple `z` with the property `φ(z; d)` is equivalent to one of
the tuples `x₀, …, x_{q-1}`. Here `θ` defines the equivalence relation. -/
noncomputable def coverFormula {k m : ℕ} (θ : L.Formula (Fin k ⊕ Fin k))
    (φ : L.Formula (Fin k ⊕ Fin m)) (q : ℕ) : L.Formula ((Fin q × Fin k) ⊕ Fin m) :=
  ((φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr) :
    Fin k ⊕ Fin m → ((Fin q × Fin k) ⊕ Fin m) ⊕ Fin k)).imp (Formula.iSup fun i : Fin q =>
      θ.relabel (Sum.elim Sum.inr fun j => .inl (.inl (i, j))))).iAlls (Fin k)

theorem realize_coverFormula {k m : ℕ} {θ : L.Formula (Fin k ⊕ Fin k)}
    {φ : L.Formula (Fin k ⊕ Fin m)} {q : ℕ} {x : Fin q × Fin k → N} {d : Fin m → N} :
    (coverFormula θ φ q).Realize (Sum.elim x d) ↔ ∀ z : Fin k → N, φ.Realize (Sum.elim z d) →
      ∃ i, θ.Realize (Sum.elim z fun j => x (i, j)) := by
  rw [coverFormula, Formula.realize_iAlls]
  refine forall_congr' fun z => BoundedFormula.realize_imp.trans (imp_congr ?_ ?_)
  · refine Formula.realize_relabel.trans ?_
    rw [Sum.comp_elim]
    rfl
  · refine Formula.realize_iSup.trans (exists_congr fun i => Formula.realize_relabel.trans ?_)
    rw [Sum.comp_elim]
    rfl

/-- A set of tuples with finitely many classes is covered by the classes of finitely many of its
members. -/
theorem Imaginary.exists_cover {S : ImaginarySort L M} {X : Set (Fin S.arity → M)}
    (hX : (of S '' X).Finite) : ∃ (q : ℕ) (x : Fin q × Fin S.arity → M),
      ∀ z ∈ X, ∃ i, S.rel z fun j => x (i, j) := by
  obtain ⟨q, g, -, hg⟩ := hX.fin_param
  choose x hx hxg using fun i => hg.subset (mem_range_self i)
  refine ⟨q, fun p => x p.1 p.2, fun z hz => ?_⟩
  obtain ⟨i, hi⟩ := hg.symm.subset (mem_image_of_mem (of S) hz)
  exact ⟨i, of_eq_of.1 (hi.symm.trans (hxg i).symm)⟩

theorem Imaginary.finite_of_cover {S : ImaginarySort L M} {X : Set (Fin S.arity → M)} {q : ℕ}
    {x : Fin q → Fin S.arity → M} (h : ∀ z ∈ X, ∃ i, S.rel z (x i)) : (of S '' X).Finite := by
  refine (finite_range fun i => of S (x i)).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨i, hi⟩ := h z hz
  exact ⟨i, (of_eq_of.2 hi).symm⟩

/-- Let the set `X` of tuples of `M` be definable over the image of `D ⊆ N`, and let it have
finitely many classes. Then these classes have representatives in `N`. -/
theorem Imaginary.exists_cover_of_definable {S : ImaginarySort L M} {D : Set N}
    {X : Set (Fin S.arity → M)} (hX : (f '' D).Definable L X) (hfin : (of S '' X).Finite) :
    ∃ (X' : Set (Fin S.arity → N)) (q : ℕ) (x : Fin q → Fin S.arity → N), D.Definable L X' ∧
      (∀ z, z ∈ X' ↔ f ∘ z ∈ X) ∧ (∀ z ∈ X, ∃ i, S.rel z (f ∘ x i)) ∧
        ∀ y : Fin S.arity → N, (∃ z ∈ X, S.rel z (f ∘ y)) → ∃ z ∈ X', S.rel (f ∘ z) (f ∘ y) := by
  obtain ⟨m, d', φ, hd', rfl⟩ := hX.exists_formula_fin
  choose d hd hdd' using hd'
  obtain rfl : f ∘ d = d' := funext hdd'
  obtain ⟨θ, hθ⟩ := empty_definable_iff.1 S.definable
  have hθ' (z z' : Fin S.arity → M) : S.rel z z' ↔ θ.Realize (Sum.elim z z') :=
    Set.ext_iff.1 hθ (Sum.elim z z')
  obtain ⟨q, x, hx⟩ := exists_cover hfin
  -- the cover can be chosen in `N`
  obtain ⟨x', hx'⟩ := f.exists_forall_realize (ι := Unit) (s := {()})
    (φ := fun _ => coverFormula θ φ q) (b := fun _ => d) (a := x) (fun _ _ =>
      realize_coverFormula.2 fun z hz => by simpa only [← hθ'] using hx z hz)
  have h₁ := (f.map_formula _ _).2 (hx' () (by simp))
  rw [Sum.comp_elim, realize_coverFormula] at h₁
  refine ⟨{z | φ.Realize (Sum.elim z d)}, q, fun i j => x' (i, j),
    definable_iff_exists_formula_sum.2 ⟨φ.relabel (Sum.elim Sum.inr fun j => .inl ⟨d j, hd j⟩), ?_⟩,
    fun z => ?_, fun z hz => ?_, fun y ⟨z, hz, hzy⟩ => ?_⟩
  · ext z
    rw [mem_ofPred_eq, mem_ofPred_eq, Formula.realize_relabel, Sum.comp_elim]
    rfl
  · rw [mem_ofPred_eq, mem_ofPred_eq, ← Sum.comp_elim, f.map_formula]
  · obtain ⟨i, hi⟩ := h₁ z hz
    exact ⟨i, (hθ' _ _).2 hi⟩
  · obtain ⟨z', hz'⟩ := f.exists_forall_realize (ι := Unit) (s := {()})
      (φ := fun _ => (φ.relabel (Sum.map id Sum.inl) ⊓ θ.relabel (Sum.map id Sum.inr) :
        L.Formula (Fin S.arity ⊕ (Fin m ⊕ Fin S.arity)))) (b := fun _ => Sum.elim d y) (a := z)
      (fun _ _ => by
        rw [Formula.realize_inf, Formula.realize_relabel, Formula.realize_relabel, Sum.comp_elim,
          Sum.elim_comp_map, Sum.elim_comp_map]
        exact ⟨hz, (hθ' _ _).1 hzy⟩)
    have h₂ := hz' () (by simp)
    rw [Formula.realize_inf, Formula.realize_relabel, Formula.realize_relabel, Sum.elim_comp_map,
      Sum.elim_comp_map] at h₂
    refine ⟨z', h₂.1, (hθ' _ _).2 ?_⟩
    rw [← Sum.comp_elim, f.map_formula]
    exact h₂.2

/-- Let the set `X` of tuples of `N` be definable over `D`, and let it be covered by finitely many
classes. Then it is contained in such a set of tuples of `M`. -/
theorem Imaginary.exists_definable_of_cover {S : ImaginarySort L M} {D : Set N}
    {X : Set (Fin S.arity → N)} (hX : D.Definable L X) {q : ℕ} {x : Fin q → Fin S.arity → N}
    (hx : ∀ z ∈ X, ∃ i, S.rel (f ∘ z) (f ∘ x i)) : ∃ X' : Set (Fin S.arity → M),
      (f '' D).Definable L X' ∧ (∀ z ∈ X, f ∘ z ∈ X') ∧ (of S '' X').Finite := by
  obtain ⟨m, d, φ, hd, rfl⟩ := hX.exists_formula_fin
  obtain ⟨θ, hθ⟩ := empty_definable_iff.1 S.definable
  have hθ' (z z' : Fin S.arity → M) : S.rel z z' ↔ θ.Realize (Sum.elim z z') :=
    Set.ext_iff.1 hθ (Sum.elim z z')
  have h₁ := (f.map_formula (coverFormula θ φ q) (Sum.elim (fun p => x p.1 p.2) d)).2
    (realize_coverFormula.2 fun z hz => by
      obtain ⟨i, hi⟩ := hx z hz
      refine ⟨i, ?_⟩
      have h₂ := (hθ' _ _).1 hi
      rwa [← Sum.comp_elim, f.map_formula] at h₂)
  rw [Sum.comp_elim, realize_coverFormula] at h₁
  refine ⟨{z | φ.Realize (Sum.elim z (f ∘ d))}, ?_, fun z hz => ?_, ?_⟩
  · refine definable_iff_exists_formula_sum.2
      ⟨φ.relabel (Sum.elim Sum.inr fun j => .inl ⟨f (d j), mem_image_of_mem f (hd j)⟩), ?_⟩
    ext z
    rw [mem_ofPred_eq, mem_ofPred_eq, Formula.realize_relabel, Sum.comp_elim]
    rfl
  · rw [mem_ofPred_eq, ← Sum.comp_elim, f.map_formula]
    exact hz
  · refine finite_of_cover (x := fun i => f ∘ x i) fun z hz => ?_
    obtain ⟨i, hi⟩ := h₁ z hz
    exact ⟨i, (hθ' _ _).2 hi⟩

/-- An imaginary element of `M` that is algebraic over the image of a subset of `N` has a
representative in `N`. -/
theorem Imaginary.exists_of_eq_of_mem_aclEq {D : Set N} {e : Imaginary L M}
    (he : e ∈ L.aclEq (f '' D)) : ∃ x : Fin e.sort.arity → N, of e.sort (f ∘ x) = e := by
  obtain ⟨X, hX, hfin, z, hz, hze⟩ := mem_aclEq_iff_exists.1 he
  obtain ⟨-, q, x, -, -, hx, -⟩ := exists_cover_of_definable f hX hfin
  obtain ⟨i, hi⟩ := hx z hz
  exact ⟨x i, (of_eq_of.2 hi).symm.trans hze⟩

/-- Algebraicity of an imaginary element with a representative in `N` is the same in `N` and in
`M`. -/
theorem Imaginary.of_mem_aclEq_comap_iff {S : ImaginarySort L M} {D : Set N}
    {x : Fin S.arity → N} : of (S.comap f) x ∈ L.aclEq D ↔ of S (f ∘ x) ∈ L.aclEq (f '' D) := by
  constructor
  · intro h
    obtain ⟨X, hX, hfin, z, hz, hzx⟩ := mem_aclEq_iff_exists.1 h
    obtain ⟨q, x', hx'⟩ := exists_cover (S := S.comap f) hfin
    obtain ⟨X', hX', hXX', hfin'⟩ := exists_definable_of_cover f (S := S) hX
      (x := fun i j => x' (i, j)) hx'
    exact mem_aclEq_iff_exists.2 ⟨X', hX', hfin', f ∘ z, hXX' z hz,
      of_eq_of.2 ((S.comap_rel f).1 (of_eq_of.1 hzx))⟩
  · intro h
    obtain ⟨X, hX, hfin, z, hz, hzx⟩ := mem_aclEq_iff_exists.1 h
    obtain ⟨X', q, x', hX', hXX', hx', hy⟩ := exists_cover_of_definable f hX hfin
    obtain ⟨z', hz', hzz'⟩ := hy x ⟨z, hz, of_eq_of.1 hzx⟩
    refine mem_aclEq_iff_exists.2 ⟨X', hX', ?_, z', hz', of_eq_of.2 hzz'⟩
    refine finite_of_cover (S := S.comap f) (x := x') fun z hz => ?_
    exact hx' _ ((hXX' z).1 hz)

end FirstOrder.Language
