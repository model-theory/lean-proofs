module

public import Formalized.Common.SameType
public import TauCeti.ModelTheory.Saturation.Basic
import Formalized.Vendor.TauCeti.ModelTheory.Saturation.Supplement
import Mathlib.ModelTheory.ElementarySubstructures
import Mathlib.Order.Zorn
import TauCeti.ModelTheory.Satisfiability
import TauCeti.ModelTheory.Substructures

/-!
# Construction of saturated and strongly homogeneous models

Every nonempty structure `M` has, for every cardinal `κ`, an elementary extension that is
`κ`-saturated and strongly `κ`-homogeneous:
`FirstOrder.Language.exists_isSaturated_and_exists_equiv`.

The usual proof takes the union of a long elementary chain of saturated structures and extends
partial elementary maps by a transfinite back-and-forth. The proof given here is a variant of
Henkin's construction and needs neither chains of structures nor ordinals. Let `K` be an infinite
type with at least `κ` elements. We introduce names (`Name L M K`) for the elements of the structure
that we want to build:

* a name for each element of `M`;
* for each family `t : K → Name L M K` of names and each set `Φ` of formulas `φ(y, x)`, where `y` is
  a family of variables indexed by `K`, a name for an element that satisfies all formulas `φ(t, x)`
  for `φ` in `Φ`, provided that these formulas are finitely satisfiable;
* for each two families `a, b : K → Name L M K` and each name `c`, a name for the image of `c`, and
  a name for the preimage of `c`, under an automorphism that maps `a` to `b`, provided that `a` and
  `b` have the same type.

A set `D` of names with values in some structure is *good* (`Good`) if it contains with each name
the names from which this name is built, and if the values are as described. By compactness, the
union of a chain of good sets, where the types of the values are kept, is good (`State.exists_ub`),
and a single name can always be added to a good set (`State.exists_witness_mem`,
`State.exists_move_mem`). By Zorn's lemma the set of all names is good. The values of all names then
form an elementary substructure by the test of Tarski and Vaught, and this is the structure that we
want: it is saturated because of the second kind of names and strongly homogeneous because of the
third kind.
-/

public section

universe u v w w'

open Cardinal

namespace FirstOrder.Language

namespace MonsterConstruction

/-! ### Names -/

/-- The names for the elements of the structure that we want to build. Here `K` is the index type of
the families of parameters that are treated. -/
inductive Name (L : Language.{u, v}) (M : Type w) (K : Type w') : Type (max u v w w')
  /-- The name of an element `m` of the given structure. -/
  | base (m : M) : Name L M K
  /-- The name of an element `x` that satisfies the formulas `φ(t, x)` for `φ` in `Φ`. -/
  | witness (t : K → Name L M K) (Φ : Set (L.Formula (K ⊕ Unit))) : Name L M K
  /-- The name of the image (for `s = true`) or of the preimage (for `s = false`) of `c` under an
  automorphism that maps `a` to `b`. -/
  | move (s : Bool) (a b : K → Name L M K) (c : Name L M K) : Name L M K

open Name

section FinSat

variable {L : Language.{u, v}} {N N' : Type*} [L.Structure N] [L.Structure N'] {ι : Type*}

variable (L) in
/-- The set of formulas `φ(a, x)`, for `φ` in `Φ`, in the variable `x` with parameters `a` is
**finitely satisfiable**. -/
def FinSat (a : ι → N) (Φ : Set (L.Formula (ι ⊕ Unit))) : Prop :=
  ∀ s : Finset (L.Formula (ι ⊕ Unit)), ↑s ⊆ Φ → ∃ x : N, ∀ φ ∈ s, φ.Realize (Sum.elim a fun _ => x)

theorem FinSat.congr {a : ι → N} {a' : ι → N'} {Φ : Set (L.Formula (ι ⊕ Unit))}
    (h : FinSat L a Φ) (ha : L.SameType a a') : FinSat L a' Φ := fun s hs => by
  obtain ⟨x, hx⟩ := h s hs
  obtain ⟨y, hy⟩ := ha.exists_forall_realize_sumElim s hx
  exact ⟨y (), hy⟩

theorem sameType_comp {C : Type*} {D : Set C} {v : C → N} {v' : C → N'}
    (h : L.SameType (fun d : D => v d) fun d : D => v' d) {f : ι → C} (hf : ∀ i, f i ∈ D) :
    L.SameType (v ∘ f) (v' ∘ f) :=
  h.comp fun i => ⟨f i, hf i⟩

end FinSat

variable {L : Language.{u, v}} {M : Type w} {K : Type w'}

/-- The pairs of names that belong together under the automorphism that maps `a` to `b`, as far as
this is decided by the names in `D`. -/
def pairs (D : Set (Name L M K)) (a b : K → Name L M K) : Set (Name L M K × Name L M K) :=
  {p | (∃ k, p = (a k, b k)) ∨ (∃ c, move true a b c ∈ D ∧ p = (c, move true a b c)) ∨
    ∃ c, move false a b c ∈ D ∧ p = (move false a b c, c)}

variable [L.Structure M]

/-- The set `D` of names is **good** for the values `v` in a structure `N` if it contains the names
of the elements of `M` and with each name also the names from which it is built, and if the values
of the names in `D` are as intended. -/
structure Good (D : Set (Name L M K)) {N : Type*} [L.Structure N] (v : Name L M K → N) : Prop where
  base_mem : ∀ m, base m ∈ D
  base_type : L.SameType (id : M → M) fun m => v (base m)
  witness_sub : ∀ {t Φ}, witness t Φ ∈ D → ∀ k, t k ∈ D
  realize_witness : ∀ {t Φ}, witness t Φ ∈ D → FinSat L (v ∘ t) Φ →
    ∀ φ ∈ Φ, φ.Realize (Sum.elim (v ∘ t) fun _ => v (witness t Φ))
  move_sub : ∀ {s a b c}, move s a b c ∈ D → (∀ k, a k ∈ D) ∧ (∀ k, b k ∈ D) ∧ c ∈ D
  sameType_pairs : ∀ {s a b c}, move s a b c ∈ D → L.SameType (v ∘ a) (v ∘ b) →
    L.SameType (fun p : pairs D a b => v p.1.1) fun p : pairs D a b => v p.1.2

section Good

variable {D : Set (Name L M K)} {N N' : Type*} [L.Structure N] [L.Structure N']
  {v : Name L M K → N} {v' : Name L M K → N'} {s : Bool} {a b : K → Name L M K} {c : Name L M K}

/-- If one name of the form `move s a b c` lies in a good set `D`, then all names in `pairs D a b`
lie in `D`. -/
theorem Good.pairs_mem (h : Good D v) (hD : move s a b c ∈ D) {p : Name L M K × Name L M K}
    (hp : p ∈ pairs D a b) : p.1 ∈ D ∧ p.2 ∈ D := by
  rcases hp with ⟨k, rfl⟩ | ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
  · exact ⟨(h.move_sub hD).1 k, (h.move_sub hD).2.1 k⟩
  · exact ⟨(h.move_sub hc').2.2, hc'⟩
  · exact ⟨hc', (h.move_sub hc').2.2⟩

/-- Whether a set `D` of names is good depends only on the type of the values of the names in `D`.
-/
theorem Good.congr (h : Good D v) (hv : L.SameType (fun d : D => v d) fun d : D => v' d) :
    Good D v' where
  base_mem := h.base_mem
  base_type := h.base_type.trans (sameType_comp hv h.base_mem)
  witness_sub := h.witness_sub
  realize_witness {t Φ} hD hΦ φ hφ := by
    have ht := sameType_comp hv (h.witness_sub hD)
    have := h.realize_witness hD (hΦ.congr ht.symm) φ hφ
    have h' := sameType_comp hv (f := Sum.elim t fun _ : Unit => witness t Φ)
      (Sum.rec (h.witness_sub hD) fun _ => hD)
    rw [Sum.comp_elim, Sum.comp_elim] at h'
    exact (h' φ).1 this
  move_sub := h.move_sub
  sameType_pairs {s a b c} hD hab := by
    have ha := sameType_comp hv (h.move_sub hD).1
    have hb := sameType_comp hv (h.move_sub hD).2.1
    have := h.sameType_pairs hD ((ha.trans hab).trans hb.symm)
    exact ((sameType_comp hv fun p : pairs D a b => (h.pairs_mem hD p.2).1).symm.trans this).trans
      (sameType_comp hv fun p : pairs D a b => (h.pairs_mem hD p.2).2)

end Good

/-! ### Changing the value of one name

A structure is given as an element of `Theory.ModelType ∅`, that is, as a nonempty structure. -/

section Step

variable {C : Type w}

/-- **Compactness.** Suppose that each finite part of a set `Q` of formulas, whose variables are the
elements of `C`, becomes true if the value of `e` is changed suitably. Then in some structure there
are values for which all formulas in `Q` are true, and the elements of a set `D` that does not
contain `e` have the same type as before. -/
theorem exists_forall_realize_and_sameType (N : Theory.ModelType.{u, v, w'} (∅ : L.Theory))
    (v : C → N) (D : Set C) {e : C} (he : e ∉ D) (Q : Set (L.Formula C)) [DecidableEq C]
    (hQ : ∀ s : Finset (L.Formula C), ↑s ⊆ Q →
      ∃ x : N, ∀ φ ∈ s, φ.Realize (Function.update v e x)) :
    ∃ (N' : Theory.ModelType.{u, v, max u v w} (∅ : L.Theory)) (v' : C → N'),
      L.SameType (fun d : D => v d) (fun d : D => v' d) ∧ ∀ φ ∈ Q, φ.Realize v' := by
  classical
  obtain ⟨N', v', h⟩ := Theory.exists_modelType_forall_realize_of_finset (T := (∅ : L.Theory))
    ({ψ | ∃ φ : L.Formula D, φ.Realize (fun d : D => v d) ∧ φ.relabel (↑) = ψ} ∪ Q) fun s hs => by
      obtain ⟨x, hx⟩ := hQ (s.filter (· ∈ Q)) fun φ hφ => (Finset.mem_filter.1 hφ).2
      refine ⟨N, Function.update v e x, fun ψ hψ => ?_⟩
      rcases hs hψ with ⟨φ, hφ, rfl⟩ | hψQ
      · rw [Formula.realize_relabel]
        convert hφ using 1
        exact funext fun d => Function.update_of_ne (fun h : (d : C) = e => he (h ▸ d.2)) _ _
      · exact hx ψ (Finset.mem_filter.2 ⟨hψ, hψQ⟩)
  refine ⟨N', v', SameType.of_forall_imp fun φ hφ => ?_, fun φ hφ => h φ (.inr hφ)⟩
  exact Formula.realize_relabel.1 (h _ (.inl ⟨φ, hφ, rfl⟩))

/-- The value of `e` can be chosen so that it satisfies a given set `Φ` of formulas with parameters
`t`, provided that `Φ` is finitely satisfiable. -/
theorem exists_realize_witness {D : Set C} (N : Theory.ModelType.{u, v, w'} (∅ : L.Theory))
    (v : C → N) {ι : Type*} {t : ι → C} (ht : ∀ k, t k ∈ D) {e : C} (he : e ∉ D)
    (Φ : Set (L.Formula (ι ⊕ Unit))) :
    ∃ (N' : Theory.ModelType.{u, v, max u v w} (∅ : L.Theory)) (v' : C → N'),
      L.SameType (fun d : D => v d) (fun d : D => v' d) ∧
      (FinSat L (v' ∘ t) Φ → ∀ φ ∈ Φ, φ.Realize (Sum.elim (v' ∘ t) fun _ => v' e)) := by
  classical
  by_cases hΦ : FinSat L (v ∘ t) Φ
  · obtain ⟨N', v', hv, h⟩ := exists_forall_realize_and_sameType N v D he
      (Formula.relabel (Sum.elim t fun _ => e) '' Φ) fun s hs => by
        obtain ⟨s', hs', rfl⟩ := Finset.subset_set_image_iff.1 hs
        obtain ⟨x, hx⟩ := hΦ s' hs'
        refine ⟨x, fun ψ hψ => ?_⟩
        obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hψ
        rw [Formula.realize_relabel, Sum.comp_elim]
        convert hx φ hφ using 2
        · exact funext fun k => Function.update_of_ne (fun h : t k = e => he (h ▸ ht k)) _ _
        · exact funext fun _ => Function.update_self _ _ _
    refine ⟨N', v', hv, fun _ φ hφ => ?_⟩
    have := h _ ⟨φ, hφ, rfl⟩
    rwa [Formula.realize_relabel, Sum.comp_elim] at this
  · obtain ⟨N', v', hv, -⟩ := exists_forall_realize_and_sameType N v D he ∅ fun s hs =>
      ⟨Classical.arbitrary N, fun φ hφ => (hs hφ).elim⟩
    exact ⟨N', v', hv, fun h => (hΦ (h.congr (sameType_comp hv ht).symm)).elim⟩

/-- If the families `l` and `r` have the same type, then the value of `e` can be chosen so that
`l, c` and `r, e` have the same type. -/
theorem exists_sameType_sumElim {D : Set C} (N : Theory.ModelType.{u, v, w'} (∅ : L.Theory))
    (v : C → N) {ι : Type*} {l r : ι → C} (hl : ∀ i, l i ∈ D) (hr : ∀ i, r i ∈ D)
    (hlr : L.SameType (v ∘ l) (v ∘ r)) {c e : C} (hc : c ∈ D) (he : e ∉ D) :
    ∃ (N' : Theory.ModelType.{u, v, max u v w} (∅ : L.Theory)) (v' : C → N'),
      L.SameType (fun d : D => v d) (fun d : D => v' d) ∧
      L.SameType (v' ∘ Sum.elim l fun _ : Unit => c) (v' ∘ Sum.elim r fun _ : Unit => e) := by
  classical
  obtain ⟨N', v', hv, h⟩ := exists_forall_realize_and_sameType N v D he
    {ψ | ∃ φ : L.Formula (ι ⊕ Unit), φ.Realize (v ∘ Sum.elim l fun _ : Unit => c) ∧
      φ.relabel (Sum.elim r fun _ => e) = ψ} fun s hs => by
      choose φ hφ hs using fun ψ : s => hs ψ.2
      obtain ⟨x, hx⟩ := hlr.exists_forall_realize_sumElim (Finset.univ.image φ)
        (x := fun _ => v c) fun ψ hψ => by
          obtain ⟨χ, -, rfl⟩ := Finset.mem_image.1 hψ
          have := hφ χ
          rwa [Sum.comp_elim] at this
      refine ⟨x (), fun ψ hψ => ?_⟩
      have hψ' : (φ ⟨ψ, hψ⟩).relabel (Sum.elim r fun _ => e) = ψ := hs ⟨ψ, hψ⟩
      rw [← hψ', Formula.realize_relabel, Sum.comp_elim]
      convert hx (φ ⟨ψ, hψ⟩) (by simp) using 2
      · exact funext fun k => Function.update_of_ne (fun h : r k = e => he (h ▸ hr k)) _ _
      · exact funext fun _ => Function.update_self _ _ _
  refine ⟨N', v', hv, SameType.trans (b := v ∘ Sum.elim l fun _ : Unit => c) ?_ ?_⟩
  · exact (sameType_comp hv (Sum.rec hl fun _ => hc)).symm
  · exact SameType.of_forall_imp fun φ hφ => Formula.realize_relabel.1 (h _ ⟨φ, hφ, rfl⟩)

/-- If all pairs in a set `P` of pairs of elements of `D` belong together, then the value of `e` can
be chosen so that the pairs in `P` and the pair `(c, e)` belong together. -/
theorem exists_sameType_insert {D : Set C} (N : Theory.ModelType.{u, v, w'} (∅ : L.Theory))
    (v : C → N) {P : Set (C × C)} (hP : ∀ p ∈ P, p.1 ∈ D ∧ p.2 ∈ D)
    (h : L.SameType (fun p : P => v p.1.1) fun p : P => v p.1.2) {c e : C} (hc : c ∈ D)
    (he : e ∉ D) :
    ∃ (N' : Theory.ModelType.{u, v, max u v w} (∅ : L.Theory)) (v' : C → N'),
      L.SameType (fun d : D => v d) (fun d : D => v' d) ∧
      L.SameType (fun p : ↥(insert (c, e) P) => v' p.1.1)
        fun p : ↥(insert (c, e) P) => v' p.1.2 := by
  obtain ⟨N', v', hv, h'⟩ := exists_sameType_sumElim N v (fun p : P => (hP p p.2).1)
    (fun p : P => (hP p p.2).2) h hc he
  have key (p : ↥(insert (c, e) P)) : ∃ i : P ⊕ Unit,
      Sum.elim (fun p : P => p.1.1) (fun _ => c) i = p.1.1 ∧
        Sum.elim (fun p : P => p.1.2) (fun _ => e) i = p.1.2 := by
    rcases p with ⟨p, rfl | hp⟩
    · exact ⟨.inr (), rfl, rfl⟩
    · exact ⟨.inl ⟨p, hp⟩, rfl, rfl⟩
  choose i hi₁ hi₂ using key
  refine ⟨N', v', hv, ?_⟩
  convert h'.comp i using 1
  · exact funext fun p => congrArg v' (hi₁ p).symm
  · exact funext fun p => congrArg v' (hi₂ p).symm

end Step

/-! ### Good sets of names with their values -/

/-- A good set of names, together with a structure that contains the values. -/
structure State (L : Language.{u, v}) (M : Type w) [L.Structure M] (K : Type w') where
  /-- the good set of names -/
  dom : Set (Name L M K)
  /-- the structure that contains the values -/
  model : Theory.ModelType.{u, v, max u v w w'} (∅ : L.Theory)
  /-- the values; those outside `dom` have no meaning -/
  val : Name L M K → model
  good : Good dom val

namespace State

/-- One state extends another if it has more names and the values of the old names have the same
type as before. -/
def LE (S S' : State L M K) : Prop :=
  S.dom ⊆ S'.dom ∧ L.SameType (fun d : S.dom => S.val d) fun d : S.dom => S'.val d

theorem LE.trans {S S' S'' : State L M K} (h : S.LE S') (h' : S'.LE S'') : S.LE S'' :=
  ⟨h.1.trans h'.1, SameType.trans h.2 (h'.2.comp (Set.inclusion h.1))⟩

theorem LE.refl (S : State L M K) : S.LE S := ⟨subset_rfl, SameType.refl _⟩

/-- The names of the elements of `M` form a good set. -/
theorem nonempty [Nonempty M] : Nonempty (State L M K) := by
  classical
  obtain ⟨N, v, h⟩ := Theory.exists_modelType_forall_realize_of_finset (T := (∅ : L.Theory))
    {ψ : L.Formula (Name L M K) | ∃ φ : L.Formula M, φ.Realize id ∧ φ.relabel base = ψ}
    fun s hs => by
      let g : Name L M K → M := fun c =>
        if h : ∃ m, c = base m then h.choose else Classical.arbitrary M
      have hg : g ∘ base = id := funext fun m => by simp [g]
      refine ⟨Theory.ModelType.of ∅ M, g, fun ψ hψ => ?_⟩
      obtain ⟨φ, hφ, rfl⟩ := hs hψ
      have : (φ.relabel base).Realize g := Formula.realize_relabel.2 (hg.symm ▸ hφ)
      exact this
  refine ⟨⟨Set.range base, N, v, fun m => ⟨m, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact SameType.of_forall_imp fun φ hφ => Formula.realize_relabel.1 (h _ ⟨φ, hφ, rfl⟩)
  all_goals simp

/-- Every nonempty chain of states has an upper bound. -/
theorem exists_ub {c : Set (State L M K)} (hc : IsChain LE c) (hne : c.Nonempty) :
    ∃ S : State L M K, ∀ S' ∈ c, S'.LE S := by
  classical
  have : Nonempty c := hne.to_subtype
  -- finitely many states of the chain have an upper bound in the chain
  have hdir (s : Finset c) : ∃ S : c, ∀ S' ∈ s, (S' : State L M K).LE S := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert S₁ s _ ih =>
      obtain ⟨S₂, h₂⟩ := ih
      by_cases h : (S₁ : State L M K).LE S₂
      · exact ⟨S₂, fun S' hS' => (Finset.mem_insert.1 hS').elim (· ▸ h) (h₂ S')⟩
      · have h' : (S₂ : State L M K).LE S₁ :=
          (hc S₁.2 S₂.2 fun h' => h (h' ▸ LE.refl _)).resolve_left h
        exact ⟨S₁, fun S' hS' => (Finset.mem_insert.1 hS').elim (· ▸ LE.refl _)
          fun hS' => (h₂ S' hS').trans h'⟩
  -- by compactness there are values for the union with the right type on each member of the chain
  obtain ⟨N, v, h⟩ := Theory.exists_modelType_forall_realize_of_finset (T := (∅ : L.Theory))
    {ψ : L.Formula (Name L M K) | ∃ S : c, ∃ φ : L.Formula S.1.dom,
      φ.Realize (fun d : S.1.dom => S.1.val d) ∧ φ.relabel (↑) = ψ} fun s hs => by
      choose S φ hφ hS using fun ψ : s => hs ψ.2
      obtain ⟨S', hS'⟩ := hdir (Finset.univ.image S)
      refine ⟨S'.1.model, S'.1.val, fun ψ hψ => ?_⟩
      have hψ' : (φ ⟨ψ, hψ⟩).relabel (↑) = ψ := hS ⟨ψ, hψ⟩
      rw [← hψ', Formula.realize_relabel]
      exact ((hS' (S ⟨ψ, hψ⟩) (by simp)).2 _).1 (hφ ⟨ψ, hψ⟩)
  have hv (S : c) : L.SameType (fun d : S.1.dom => S.1.val d) fun d : S.1.dom => v d :=
    SameType.of_forall_imp fun φ hφ => Formula.realize_relabel.1 (h _ ⟨S, φ, hφ, rfl⟩)
  have hgood (S : c) : Good S.1.dom v := S.1.good.congr (hv S)
  refine ⟨⟨⋃ S : c, S.1.dom, N, v, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun S hS =>
    ⟨Set.subset_iUnion (fun S : c => S.1.dom) ⟨S, hS⟩, hv ⟨S, hS⟩⟩⟩
  · exact fun m => Set.mem_iUnion.2 ⟨this.some, (hgood _).base_mem m⟩
  · exact (hgood this.some).base_type
  · intro t Φ hD k
    obtain ⟨S, hS⟩ := Set.mem_iUnion.1 hD
    exact Set.mem_iUnion.2 ⟨S, (hgood S).witness_sub hS k⟩
  · intro t Φ hD
    obtain ⟨S, hS⟩ := Set.mem_iUnion.1 hD
    exact (hgood S).realize_witness hS
  · intro s a b e hD
    obtain ⟨S, hS⟩ := Set.mem_iUnion.1 hD
    have := (hgood S).move_sub hS
    exact ⟨fun k => Set.mem_iUnion.2 ⟨S, this.1 k⟩, fun k => Set.mem_iUnion.2 ⟨S, this.2.1 k⟩,
      Set.mem_iUnion.2 ⟨S, this.2.2⟩⟩
  · -- finitely many pairs belong already to one member of the chain
    intro s a b e hD hab
    obtain ⟨S₀, hS₀⟩ := Set.mem_iUnion.1 hD
    refine SameType.of_finset fun q => ?_
    have hq (p : q) : ∃ S : c, p.1.1 ∈ pairs S.1.dom a b := by
      rcases p.1.2 with ⟨k, hk⟩ | ⟨e', he', hp⟩ | ⟨e', he', hp⟩
      · exact ⟨S₀, .inl ⟨k, hk⟩⟩
      · obtain ⟨S, hS⟩ := Set.mem_iUnion.1 he'
        exact ⟨S, .inr (.inl ⟨e', hS, hp⟩)⟩
      · obtain ⟨S, hS⟩ := Set.mem_iUnion.1 he'
        exact ⟨S, .inr (.inr ⟨e', hS, hp⟩)⟩
    choose S hS using hq
    obtain ⟨S', hS'⟩ := hdir (insert S₀ (Finset.univ.image S))
    have hsub (p : q) : p.1.1 ∈ pairs S'.1.dom a b := by
      have h' := (hS' (S p) (by simp)).1
      rcases hS p with ⟨k, hk⟩ | ⟨e', he', hp⟩ | ⟨e', he', hp⟩
      · exact .inl ⟨k, hk⟩
      · exact .inr (.inl ⟨e', h' he', hp⟩)
      · exact .inr (.inr ⟨e', h' he', hp⟩)
    exact ((hgood S').sameType_pairs ((hS' S₀ (by simp)).1 hS₀) hab).comp
      fun p : q => ⟨p.1.1, hsub p⟩

/-- A state can be extended by the name `witness t Φ`. -/
theorem exists_witness_mem (S : State L M K) {t : K → Name L M K} {Φ : Set (L.Formula (K ⊕ Unit))}
    (ht : ∀ k, t k ∈ S.dom) : ∃ S' : State L M K, S.LE S' ∧ witness t Φ ∈ S'.dom := by
  by_cases he : witness t Φ ∈ S.dom
  · exact ⟨S, LE.refl S, he⟩
  obtain ⟨N', v', hv, h⟩ := exists_realize_witness S.model S.val ht he Φ
  have hS := S.good.congr hv
  refine ⟨⟨insert (witness t Φ) S.dom, N', v', fun m => .inr (hS.base_mem m), hS.base_type, ?_, ?_,
    ?_, ?_⟩, ⟨Set.subset_insert _ _, hv⟩, Set.mem_insert _ _⟩
  · rintro t' Φ' (h' | h') k
    · obtain ⟨rfl, rfl⟩ := Name.witness.inj h'
      exact .inr (ht k)
    · exact .inr (hS.witness_sub h' k)
  · rintro t' Φ' (h' | h')
    · obtain ⟨rfl, rfl⟩ := Name.witness.inj h'
      exact h
    · exact hS.realize_witness h'
  · rintro s a b c (h' | h')
    · cases h'
    · have := hS.move_sub h'
      exact ⟨fun k => .inr (this.1 k), fun k => .inr (this.2.1 k), .inr this.2.2⟩
  · rintro s a b c (h' | h')
    · cases h'
    · have : pairs (insert (witness t Φ) S.dom) a b = pairs S.dom a b := by
        simp [pairs]
      rw [this]
      exact hS.sameType_pairs h'

/-- A state can be extended by the name `move s a b c`. -/
theorem exists_move_mem (S : State L M K) {s : Bool} {a b : K → Name L M K} {c : Name L M K}
    (ha : ∀ k, a k ∈ S.dom) (hb : ∀ k, b k ∈ S.dom) (hc : c ∈ S.dom) :
    ∃ S' : State L M K, S.LE S' ∧ move s a b c ∈ S'.dom := by
  classical
  by_cases he : move s a b c ∈ S.dom
  · exact ⟨S, LE.refl S, he⟩
  -- the pairs that are already there
  have hmem : ∀ p ∈ pairs S.dom a b, p.1 ∈ S.dom ∧ p.2 ∈ S.dom := by
    rintro p (⟨k, rfl⟩ | ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩)
    · exact ⟨ha k, hb k⟩
    · exact ⟨(S.good.move_sub hc').2.2, hc'⟩
    · exact ⟨hc', (S.good.move_sub hc').2.2⟩
  have hpairs (hab : L.SameType (S.val ∘ a) (S.val ∘ b)) :
      L.SameType (fun p : pairs S.dom a b => S.val p.1.1)
        fun p : pairs S.dom a b => S.val p.1.2 := by
    by_cases h : ∃ s' c', move s' a b c' ∈ S.dom
    · obtain ⟨s', c', h⟩ := h
      exact S.good.sameType_pairs h hab
    · have : ∀ p : pairs S.dom a b, ∃ k, p.1 = (a k, b k) := by
        rintro ⟨p, ⟨k, hk⟩ | ⟨c', hc', -⟩ | ⟨c', hc', -⟩⟩
        · exact ⟨k, hk⟩
        · exact (h ⟨_, _, hc'⟩).elim
        · exact (h ⟨_, _, hc'⟩).elim
      choose k hk using this
      convert hab.comp k using 1
      · exact funext fun p => congrArg (fun q => S.val q.1) (hk p)
      · exact funext fun p => congrArg (fun q => S.val q.2) (hk p)
  -- the value of the new name
  obtain ⟨N', v', hv, h⟩ : ∃ (N' : Theory.ModelType.{u, v, max u v w w'} (∅ : L.Theory))
      (v' : Name L M K → N'), L.SameType (fun d : S.dom => S.val d) (fun d : S.dom => v' d) ∧
        (L.SameType (v' ∘ a) (v' ∘ b) → L.SameType
          (fun p : pairs (insert (move s a b c) S.dom) a b => v' p.1.1)
          fun p : pairs (insert (move s a b c) S.dom) a b => v' p.1.2) := by
    by_cases hab : L.SameType (S.val ∘ a) (S.val ∘ b)
    · cases s with
      | true =>
        obtain ⟨N', v', hv, h⟩ := exists_sameType_insert S.model S.val hmem (hpairs hab) hc he
        have hsub : pairs (insert (move true a b c) S.dom) a b ⊆
            insert (c, move true a b c) (pairs S.dom a b) := by
          rintro p (⟨k, rfl⟩ | ⟨c', hc' | hc', rfl⟩ | ⟨c', hc' | hc', rfl⟩)
          · exact .inr (.inl ⟨k, rfl⟩)
          · obtain rfl : c' = c := (Name.move.inj hc').2.2.2
            exact .inl rfl
          · exact .inr (.inr (.inl ⟨c', hc', rfl⟩))
          · cases hc'
          · exact .inr (.inr (.inr ⟨c', hc', rfl⟩))
        exact ⟨N', v', hv, fun _ => h.comp (Set.inclusion hsub)⟩
      | false =>
        -- the same argument with the two sides exchanged
        obtain ⟨N', v', hv, h⟩ := exists_sameType_insert S.model S.val
          (P := Prod.swap ⁻¹' pairs S.dom a b) (fun p hp => (hmem _ hp).symm)
          ((hpairs hab).symm.comp fun p : ↥(Prod.swap ⁻¹' pairs S.dom a b) => ⟨p.1.swap, p.2⟩) hc he
        have hsub (p : pairs (insert (move false a b c) S.dom) a b) :
            p.1.swap ∈ insert (c, move false a b c) (Prod.swap ⁻¹' pairs S.dom a b) := by
          rcases p with ⟨p, ⟨k, rfl⟩ | ⟨c', hc' | hc', rfl⟩ | ⟨c', hc' | hc', rfl⟩⟩
          · exact .inr (.inl ⟨k, rfl⟩)
          · cases hc'
          · exact .inr (.inr (.inl ⟨c', hc', rfl⟩))
          · obtain rfl : c' = c := (Name.move.inj hc').2.2.2
            exact .inl rfl
          · exact .inr (.inr (.inr ⟨c', hc', rfl⟩))
        let f : pairs (insert (move false a b c) S.dom) a b →
            ↥(insert (c, move false a b c) (Prod.swap ⁻¹' pairs S.dom a b)) :=
          fun p => ⟨p.1.swap, hsub p⟩
        exact ⟨N', v', hv, fun _ => h.symm.comp f⟩
    · obtain ⟨N', v', hv, -⟩ := exists_forall_realize_and_sameType S.model S.val S.dom he ∅
        fun s hs => ⟨Classical.arbitrary S.model, fun φ hφ => (hs hφ).elim⟩
      exact ⟨N', v', hv, fun h => (hab (((sameType_comp hv ha).trans h).trans
        (sameType_comp hv hb).symm)).elim⟩
  have hS := S.good.congr hv
  refine ⟨⟨insert (move s a b c) S.dom, N', v', fun m => .inr (hS.base_mem m), hS.base_type, ?_, ?_,
    ?_, ?_⟩, ⟨Set.subset_insert _ _, hv⟩, Set.mem_insert _ _⟩
  · rintro t' Φ' (h' | h') k
    · cases h'
    · exact .inr (hS.witness_sub h' k)
  · rintro t' Φ' (h' | h')
    · cases h'
    · exact hS.realize_witness h'
  · rintro s' a' b' c' (h' | h')
    · obtain ⟨-, rfl, rfl, rfl⟩ := Name.move.inj h'
      exact ⟨fun k => .inr (ha k), fun k => .inr (hb k), .inr hc⟩
    · have := hS.move_sub h'
      exact ⟨fun k => .inr (this.1 k), fun k => .inr (this.2.1 k), .inr this.2.2⟩
  · intro s' a' b' c' h' hab'
    by_cases hab : a' = a ∧ b' = b
    · obtain ⟨rfl, rfl⟩ := hab
      exact h hab'
    · have hne : ∀ s'' c'', move s'' a' b' c'' ≠ move s a b c := fun s'' c'' h' =>
        hab ⟨(Name.move.inj h').2.1, (Name.move.inj h').2.2.1⟩
      have : pairs (insert (move s a b c) S.dom) a' b' = pairs S.dom a' b' := by
        simp only [pairs, Set.mem_insert_iff, hne, false_or]
      rw [this]
      exact hS.sameType_pairs (h'.resolve_left (hne _ _)) hab'

end State

/-! ### The structure of all values -/

/-- All names can be given values such that the set of all names is good. -/
theorem exists_good_univ (L : Language.{u, v}) (M : Type w) [L.Structure M] [Nonempty M]
    (K : Type w') : ∃ (N : Theory.ModelType.{u, v, max u v w w'} (∅ : L.Theory))
      (v : Name L M K → N), Good Set.univ v := by
  have := State.nonempty (L := L) (M := M) (K := K)
  obtain ⟨S, hS⟩ := exists_maximal_of_nonempty_chains_bounded (r := State.LE (L := L) (M := M)
    (K := K)) (fun c hc hne => State.exists_ub hc hne) State.LE.trans
  have hdom : ∀ e, e ∈ S.dom := by
    intro e
    induction e with
    | base m => exact S.good.base_mem m
    | witness t Φ ih =>
      obtain ⟨S', hle, hmem⟩ := S.exists_witness_mem (Φ := Φ) ih
      exact (hS S' hle).1 hmem
    | move s a b c iha ihb ihc =>
      obtain ⟨S', hle, hmem⟩ := S.exists_move_mem (s := s) iha ihb ihc
      exact (hS S' hle).1 hmem
  exact ⟨S.model, S.val, Set.eq_univ_of_forall hdom ▸ S.good⟩

namespace Good

variable {N : Type*} [L.Structure N] {v : Name L M K → N}

/-- A finitely satisfiable set of formulas whose parameters are values of names is satisfied by the
value of a name. -/
theorem exists_realize [Nonempty M] (h : Good Set.univ v) {ι : Type*} (j : ι ↪ K) {a : ι → N}
    (ha : ∀ i, a i ∈ Set.range v) {Φ : Set (L.Formula (ι ⊕ Unit))} (hΦ : FinSat L a Φ) :
    ∃ c, ∀ φ ∈ Φ, φ.Realize (Sum.elim a fun _ => v c) := by
  classical
  choose t₀ ht₀ using ha
  let t : K → Name L M K := Function.extend j t₀ fun _ => base (Classical.arbitrary M)
  have ht : (v ∘ t) ∘ j = a := funext fun i => by
    simp only [Function.comp_apply, t, j.injective.extend_apply, ht₀]
  have key (φ : L.Formula (ι ⊕ Unit)) (x : N) :
      (φ.relabel (Sum.map j id)).Realize (Sum.elim (v ∘ t) fun _ => x) ↔
        φ.Realize (Sum.elim a fun _ => x) := by
    rw [Formula.realize_relabel, Sum.elim_comp_map, ht, Function.comp_id]
  have := h.realize_witness (t := t) (Φ := Formula.relabel (Sum.map j id) '' Φ) (Set.mem_univ _)
    fun s hs => by
      obtain ⟨s', hs', rfl⟩ := Finset.subset_set_image_iff.1 hs
      obtain ⟨x, hx⟩ := hΦ s' hs'
      refine ⟨x, fun ψ hψ => ?_⟩
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hψ
      exact (key φ x).2 (hx φ hφ)
  exact ⟨_, fun φ hφ => (key φ _).1 (this _ ⟨φ, hφ, rfl⟩)⟩

/-- The set of the values of all names meets each nonempty set that is definable over it. By the
test of Tarski and Vaught it is therefore an elementary substructure. -/
theorem meetsDefinable [Nonempty M] [Infinite K] (h : Good Set.univ v) :
    L.MeetsDefinable (Set.range v) := by
  intro D ⟨y, hy⟩ hD
  obtain ⟨A, hA, hD⟩ := Set.definable_iff_finitely_definable.1 hD
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hD
  have hφ' (x : N) : (φ.relabel (Sum.map id fun _ => ())).Realize
      (Sum.elim (fun i : (A : Set N) => (i : N)) fun _ : Unit => x) ↔ x ∈ D := by
    rw [Formula.realize_relabel, Sum.elim_comp_map]
    exact (Set.ext_iff.1 hφ fun _ => x).symm
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (A : Set N)
  let j : (A : Set N) ↪ K :=
    e.toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding K))
  obtain ⟨c, hc⟩ := h.exists_realize j (a := fun i => (i : N)) (fun i => hA i.2)
    (Φ := {φ.relabel (Sum.map id fun _ => ())}) fun s hs => ⟨y, fun ψ hψ => by
      rw [Set.mem_singleton_iff.1 (hs hψ)]
      exact (hφ' y).2 hy⟩
  exact ⟨v c, (hφ' _).1 (hc _ rfl), c, rfl⟩

/-- Let `S` be the elementary substructure whose elements are the values of all names. Two families
in `S` with the same type, whose index type is not larger than `K`, are conjugate under an
automorphism of `S`. -/
theorem exists_equiv [Nonempty M] (h : Good Set.univ v)
    (S : L.ElementarySubstructure N) (hS : (S : Set N) = Set.range v) {ι : Type*} (j : ι ↪ K)
    {a b : ι → S} (hab : L.SameType a b) : ∃ σ : S ≃[L] S, ∀ i, σ (a i) = b i := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨Equiv.refl L S, isEmptyElim⟩
  have hmem (x : S) : (x : N) ∈ Set.range v := hS ▸ SetLike.mem_coe.2 x.2
  have hv (e : Name L M K) : v e ∈ S := by
    have : v e ∈ (S : Set N) := hS ▸ ⟨e, rfl⟩
    exact this
  choose c hc using hmem
  -- extend the families along a surjection from `K`, and choose names for the elements
  let q : K → ι := Function.invFun j
  have hq : ∀ i, q (j i) = i := Function.leftInverse_invFun j.injective
  have hab' : L.SameType (v ∘ fun k => c (a (q k))) (v ∘ fun k => c (b (q k))) := by
    have e (a : ι → S) : (v ∘ fun k => c (a (q k))) = S.subtype ∘ a ∘ q :=
      funext fun k => hc _
    rw [e, e]
    exact ((S.subtype.sameType _).symm.trans (hab.comp q)).trans (S.subtype.sameType _)
  -- the names `move s a b d` for all `d` give two enumerations of `S` with the same type
  let R := pairs (Set.univ : Set (Name L M K)) (fun k => c (a (q k))) (fun k => c (b (q k)))
  let l : R → S := fun p => ⟨v p.1.1, hv _⟩
  let r : R → S := fun p => ⟨v p.1.2, hv _⟩
  have hlr : L.SameType l r :=
    ((S.subtype.sameType l).trans (h.sameType_pairs (Set.mem_univ (move true _ _
      (c (a (Classical.arbitrary ι))))) hab')).trans (S.subtype.sameType r).symm
  obtain ⟨σ, hσ⟩ := hlr.exists_equiv
    (fun x => ⟨⟨_, .inr (.inl ⟨c x, Set.mem_univ _, rfl⟩)⟩, Subtype.ext (hc x)⟩)
    (fun x => ⟨⟨_, .inr (.inr ⟨c x, Set.mem_univ _, rfl⟩)⟩, Subtype.ext (hc x)⟩)
  refine ⟨σ, fun i => ?_⟩
  have := hσ ⟨_, .inl ⟨j i, rfl⟩⟩
  have hl : l ⟨_, .inl ⟨j i, rfl⟩⟩ = a i := Subtype.ext ((hc _).trans (by rw [hq]))
  have hr : r ⟨_, .inl ⟨j i, rfl⟩⟩ = b i := Subtype.ext ((hc _).trans (by rw [hq]))
  rwa [hl, hr] at this

end Good

end MonsterConstruction

open MonsterConstruction in
/-- **Existence of saturated and strongly homogeneous models.** Every nonempty structure `M` has,
for every cardinal `κ`, an elementary extension `𝕄` that is `κ`-saturated and in which any two
families with the same type, indexed by a type with fewer than `κ` elements, are conjugate under an
automorphism. -/
theorem exists_isSaturated_and_exists_equiv {L : Language.{u, v}} (M : Type w) [L.Structure M]
    [Nonempty M] (κ : Cardinal.{max u v w w'}) :
    ∃ (𝕄 : Type (max u v w w')) (_ : L.Structure 𝕄), Nonempty (M ↪ₑ[L] 𝕄) ∧ L.IsSaturated κ 𝕄 ∧
      ∀ {ι : Type (max u v w w')} (a b : ι → 𝕄), #ι < κ → L.SameType a b →
        ∃ σ : 𝕄 ≃[L] 𝕄, ∀ i, σ (a i) = b i := by
  let K : Type (max u v w w') := (max κ ℵ₀).out
  have hK : #K = max κ ℵ₀ := mk_out _
  have : Infinite K := infinite_iff.2 (hK ▸ le_max_right _ _)
  have hj {ι : Type (max u v w w')} (hι : #ι < κ) : Nonempty (ι ↪ K) :=
    le_def _ _ |>.1 (hι.le.trans (hK ▸ le_max_left _ _))
  obtain ⟨N, v, hv⟩ := exists_good_univ L M K
  -- the elementary substructure whose elements are the values of all names
  let S : L.ElementarySubstructure N := hv.meetsDefinable.toElementarySubstructure
  have hS : (S : Set N) = Set.range v := hv.meetsDefinable.closure_eq_self
  have hvS (c : Name L M K) : v c ∈ S := by
    have : v c ∈ (S : Set N) := hS ▸ ⟨c, rfl⟩
    exact this
  let f₀ : M → S := fun m => ⟨v (Name.base m), hvS _⟩
  have hf₀ : L.SameType id f₀ := hv.base_type.trans (S.subtype.sameType f₀).symm
  let f : M ↪ₑ[L] S := ⟨f₀, fun n φ x => (hf₀.comp x φ).symm⟩
  have : Nonempty S := ⟨f (Classical.arbitrary M)⟩
  refine ⟨S, inferInstance, ⟨f⟩, IsSaturated.of_forall_exists_realize fun {ι} a hι Φ hΦ => ?_,
    fun a b hι hab => ?_⟩
  · obtain ⟨j⟩ := hj hι
    have key (φ : L.Formula (ι ⊕ Unit)) (x : S) :
        φ.Realize (Sum.elim (fun i => (a i : N)) fun _ => (x : N)) ↔
          φ.Realize (Sum.elim a fun _ => x) := by
      have := S.subtype.sameType (Sum.elim a fun _ => x) φ
      rw [Sum.comp_elim] at this
      exact this.symm
    obtain ⟨c, hc⟩ := hv.exists_realize j (a := fun i => (a i : N)) (Φ := Φ)
      (fun i => hS ▸ SetLike.mem_coe.2 (a i).2) fun s hs => by
        obtain ⟨x, hx⟩ := hΦ s hs
        exact ⟨x, fun φ hφ => (key φ x).2 (hx φ hφ)⟩
    exact ⟨⟨v c, hvS c⟩, fun φ hφ => (key φ _).1 (hc φ hφ)⟩
  · obtain ⟨j⟩ := hj hι
    exact hv.exists_equiv S hS j hab

end FirstOrder.Language
