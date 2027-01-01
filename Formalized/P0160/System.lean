module

public import Formalized.Common.IteratedUltrafilter
public import Formalized.P0102.V4.Countable
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Globally valued fields with shifts of the rational numbers

An indiscernible sequence of submodels, indexed by the rational numbers, is here a field `L` with
a global height, together with

* an action of the monoid of all embeddings `σ : ℚ ↪o ℚ` of the order by embeddings of `L` into
  itself that preserve the height (`System.shift`);
* for every finite set `F` of rational numbers a subfield `S F` (`System.supp`), the elements with
  support in `F`.

Every element has a finite support, and `σ` maps an element with support in `F` to an element with
support in `σ F`, which depends only on the restriction of `σ` to `F`. The iterated ultrapowers of a
globally valued field have this structure (`Formalized.P0160.Ultrapower`).

This replaces the construction of Ehrenfeucht and Mostowski in Section 4.1 of the paper on P0160.
The field `L_I` of the paper is the union of the `S F` for the finite subsets `F` of `I`.

## Main definitions and results

* `P0160.System e`: the structure above.
* `P0160.System.exists_countable`: every countable set of elements is contained in a countable
  subfield that is invariant under all shifts, and the intersections of this subfield with the
  fields `S F` may be closed under any operation that maps countable sets to countable sets. In
  particular they can be algebraically closed.
-/

@[expose] public section

open P0102 Function

universe w

namespace P0160

/-- A field with a global height, with an action of the embeddings `ℚ ↪o ℚ` by embeddings that
preserve the height, and with a finite support in `ℚ` for every element. -/
structure System (e : ℝ) where
  /-- The field. -/
  L : Type w
  [field : Field L]
  /-- The height. -/
  H : GVFHeight e L
  /-- The action of the embeddings of the order. -/
  shift : (ℚ ↪o ℚ) → L →+* L
  /-- The subfield of the elements with support in a finite set. -/
  supp : Finset ℚ → Subfield L
  toFun_shift : ∀ (σ : ℚ ↪o ℚ) {n : ℕ} (x : Fin n → L), H.toFun (shift σ ∘ x) = H.toFun x
  shift_shift : ∀ (σ τ : ℚ ↪o ℚ) (c : L), shift σ (shift τ c) = shift (τ.trans σ) c
  supp_mono : Monotone supp
  exists_mem_supp : ∀ c : L, ∃ F, c ∈ supp F
  shift_mem_supp : ∀ (σ : ℚ ↪o ℚ) {F : Finset ℚ} {c : L}, c ∈ supp F →
    shift σ c ∈ supp (F.map σ.toEmbedding)
  shift_congr : ∀ {σ τ : ℚ ↪o ℚ} {F : Finset ℚ} {c : L}, c ∈ supp F → (∀ i ∈ F, σ i = τ i) →
    shift σ c = shift τ c

attribute [instance] System.field

namespace System

variable {e : ℝ} (S : System.{w} e)

/-- All fields of elements with support in a given finite set are algebraically closed. -/
def IsClosed : Prop := ∀ F, IsAlgClosed (S.supp F)

variable {S}

theorem shift_eq_self {σ : ℚ ↪o ℚ} {F : Finset ℚ} {c : S.L} (hc : c ∈ S.supp F)
    (h : ∀ i ∈ F, σ i = i) : S.shift σ c = c := by
  have h1 : S.shift (RelEmbedding.refl _) (S.shift (RelEmbedding.refl _) c) =
      S.shift (RelEmbedding.refl _) c := S.shift_shift _ _ c
  have h2 : S.shift (RelEmbedding.refl _) c = c := (S.shift _).injective h1
  rw [S.shift_congr (τ := RelEmbedding.refl _) hc h, h2]

theorem shift_ne_zero {σ : ℚ ↪o ℚ} {c : S.L} (hc : c ≠ 0) : S.shift σ c ≠ 0 :=
  (map_ne_zero _).2 hc

theorem ht_shift (σ : ℚ ↪o ℚ) (c : S.L) : S.H.ht (S.shift σ c) = S.H.ht c := by
  refine Eq.trans (congrArg S.H.toFun (funext fun i => ?_)) (S.toFun_shift σ ![c, 1])
  fin_cases i <;> simp

theorem mem_supp_of_subset {F G : Finset ℚ} (h : F ⊆ G) {c : S.L} (hc : c ∈ S.supp F) :
    c ∈ S.supp G :=
  S.supp_mono h hc

theorem exists_forall_mem_supp {ι : Type*} [Finite ι] (c : ι → S.L) : ∃ F, ∀ i, c i ∈ S.supp F := by
  have := Fintype.ofFinite ι
  choose F hF using fun i => S.exists_mem_supp (c i)
  exact ⟨Finset.univ.biUnion F, fun i =>
    mem_supp_of_subset (Finset.subset_biUnion_of_mem F (Finset.mem_univ i)) (hF i)⟩

/-- All images of an element under the shifts form a countable set. -/
theorem countable_range_shift (c : S.L) : (Set.range fun σ => S.shift σ c).Countable := by
  obtain ⟨F, hF⟩ := S.exists_mem_supp c
  refine (Set.countable_range fun g : F → ℚ => open Classical in
    if h : ∃ σ : ℚ ↪o ℚ, ∀ i : F, σ i = g i then S.shift h.choose c else c).mono ?_
  rintro _ ⟨σ, rfl⟩
  refine ⟨fun i => σ i, ?_⟩
  have h : ∃ τ : ℚ ↪o ℚ, ∀ i : F, τ i = σ i := ⟨σ, fun _ => rfl⟩
  simp only [h, dite_true]
  exact S.shift_congr hF fun i hi => h.choose_spec ⟨i, hi⟩

variable (S) in
/-- The restriction of a system to a subfield that is invariant under the shifts. -/
noncomputable def restrict (T : Subfield S.L) (hT : ∀ σ, ∀ c ∈ T, S.shift σ c ∈ T) :
    System.{w} e where
  L := T
  H := S.H.comap T.subtype
  shift σ := ((S.shift σ).comp T.subtype).codRestrict T fun c => hT σ c c.2
  supp F := (S.supp F).comap T.subtype
  toFun_shift σ _ x := S.toFun_shift σ (T.subtype ∘ x)
  shift_shift σ τ c := Subtype.ext (S.shift_shift σ τ c)
  supp_mono _ _ h _ hc := S.supp_mono h hc
  exists_mem_supp c := S.exists_mem_supp c
  shift_mem_supp σ _ c hc := S.shift_mem_supp σ (c := c.1) hc
  shift_congr hc h := Subtype.ext (S.shift_congr (Subfield.mem_comap.1 hc) h)

theorem mem_restrict_supp {T : Subfield S.L} {hT : ∀ σ, ∀ c ∈ T, S.shift σ c ∈ T} {F : Finset ℚ}
    {c : T} : c ∈ (S.restrict T hT).supp F ↔ (c : S.L) ∈ S.supp F :=
  Iff.rfl

/-- The operations under which a countable subfield is closed: the operations of a field, the roots
of the polynomials with `n + 1` coefficients, the images under the shifts, and further ones. -/
inductive CountableOp (Op : Type*) : Type _
  | zero
  | one
  | add
  | mul
  | neg
  | inv
  | root (n k : ℕ)
  | shift (k : ℕ)
  | other (o : Op)
  deriving Countable

/-- The type of the arguments of an operation. -/
def CountableOp.Arg {Op : Type} (ι : Op → Type) : CountableOp Op → Type
  | .zero => Empty
  | .one => Empty
  | .add => Bool
  | .mul => Bool
  | .neg => Unit
  | .inv => Unit
  | .root n _ => Fin (n + 1)
  | .shift _ => Unit
  | .other o => ι o

instance {Op : Type} (ι : Op → Type) [∀ o, Finite (ι o)] (o : CountableOp Op) :
    Finite (o.Arg ι) := by
  cases o <;> unfold CountableOp.Arg <;> infer_instance

/-- An enumeration of the images of an element under the shifts. -/
noncomputable def shiftEnum (c : S.L) : ℕ → S.L :=
  ((countable_range_shift c).exists_eq_range ⟨_, RelEmbedding.refl _, rfl⟩).choose

theorem range_shiftEnum (c : S.L) : Set.range (shiftEnum c) = Set.range fun σ => S.shift σ c :=
  ((countable_range_shift c).exists_eq_range ⟨_, RelEmbedding.refl _, rfl⟩).choose_spec.symm

/-- The operations under which a countable subfield is closed. -/
noncomputable def countableOp {Op : Type} {ι : Op → Type} (f : ∀ o, (ι o → S.L) → S.L) :
    ∀ o : CountableOp Op, (o.Arg ι → S.L) → S.L
  | .zero, _ => 0
  | .one, _ => 1
  | .add, x => x true + x false
  | .mul, x => x true * x false
  | .neg, x => -x ()
  | .inv, x => (x ())⁻¹
  | .root _ k, x => (GVFHeight.polyOfCoeffs x).roots.toList.getD k 0
  | .shift k, x => shiftEnum (x ()) k
  | .other o, x => f o x

/-- Every countable set of elements of a system with algebraically closed fields `S F` is contained
in a countable subfield `T` that is invariant under the shifts and closed under countably many given
operations with finitely many arguments, such that the intersections of `T` with the fields `S F`
are algebraically closed. -/
theorem exists_countable (hS : S.IsClosed) {Op : Type} [Countable Op] {ι : Op → Type}
    [∀ o, Finite (ι o)] (f : ∀ o, (ι o → S.L) → S.L) {A : Set S.L} (hA : A.Countable) :
    ∃ (T : Subfield S.L) (hT : ∀ σ, ∀ c ∈ T, S.shift σ c ∈ T), Countable T ∧ A ⊆ T ∧
      (S.restrict T hT).IsClosed ∧ ∀ o x, (∀ i, x i ∈ T) → f o x ∈ T := by
  obtain ⟨T, hAT, hTc, hcl⟩ := exists_countable_closed (CountableOp.Arg ι) (countableOp f) hA
  -- the set `T` is a subfield
  let E : Subfield S.L :=
    { carrier := T
      zero_mem' := hcl .zero (fun _ => 0) fun i => i.elim
      one_mem' := hcl .one (fun _ => 0) fun i => i.elim
      add_mem' := fun {a b} ha hb => by
        have := hcl .add (fun i => bif i then a else b) fun i => by cases i <;> assumption
        exact this
      mul_mem' := fun {a b} ha hb => by
        have := hcl .mul (fun i => bif i then a else b) fun i => by cases i <;> assumption
        exact this
      neg_mem' := fun {a} ha => hcl .neg (fun _ => a) fun _ => ha
      inv_mem' := fun a ha => hcl .inv (fun _ => a) fun _ => ha }
  have hE : ∀ σ, ∀ c ∈ E, S.shift σ c ∈ E := fun σ c hc => by
    obtain ⟨k, hk⟩ : S.shift σ c ∈ Set.range (shiftEnum c) := by
      rw [range_shiftEnum]
      exact ⟨σ, rfl⟩
    rw [← hk]
    exact hcl (.shift k) (fun _ => c) fun _ => hc
  refine ⟨E, hE, hTc.to_subtype, hAT, fun F => ?_, fun o x hx => hcl (.other o) x hx⟩
  -- the intersection with `S F` is algebraically closed
  have := hS F
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  let i₁ : (S.restrict E hE).supp F →+* S.supp F :=
    (E.subtype.comp ((S.restrict E hE).supp F).subtype).codRestrict (S.supp F) fun c => c.2
  let q₁ : Polynomial (S.supp F) := p.map i₁
  let q : Polynomial S.L := q₁.map (S.supp F).subtype
  have hq₁ : q₁.degree ≠ 0 := by
    rw [Polynomial.degree_map]
    exact Polynomial.degree_ne_of_natDegree_ne hirr.natDegree_pos.ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root q₁ hq₁
  have hq : q ≠ 0 := (Polynomial.map_ne_zero_iff (S.supp F).subtype.injective).2
    ((Polynomial.map_ne_zero_iff i₁.injective).2 hp.ne_zero)
  have hxq : q.eval (x : S.L) = 0 := by
    have : q.eval ((S.supp F).subtype x) = (S.supp F).subtype (q₁.eval x) :=
      Polynomial.eval_map_apply _ _
    rw [hx.eq_zero, map_zero] at this
    exact this
  have hx' : (x : S.L) ∈ q.roots.toList := Multiset.mem_toList.2 ((Polynomial.mem_roots hq).2 hxq)
  obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.1 hx'
  have h1 := hcl (.root q.natDegree k) (fun i : Fin (q.natDegree + 1) => q.coeff i)
    fun i : Fin (q.natDegree + 1) => by
      rw [Polynomial.coeff_map, Polynomial.coeff_map]
      exact (p.coeff i).1.2
  have h2 : countableOp f (.root q.natDegree k)
      (fun i : Fin (q.natDegree + 1) => q.coeff i) = x := by
    change (GVFHeight.polyOfCoeffs
      fun i : Fin (q.natDegree + 1) => q.coeff i).roots.toList.getD k 0 = x
    rw [GVFHeight.polyOfCoeffs_coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, hkx]
    rfl
  rw [h2] at h1
  refine ⟨⟨⟨x, h1⟩, x.2⟩, ?_⟩
  have hinj : Injective i₁ := i₁.injective
  refine hinj (Eq.trans ?_ (hx.eq_zero.trans (map_zero i₁).symm))
  rw [← Polynomial.eval_map_apply]
  rfl

end System

end P0160
