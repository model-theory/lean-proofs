module

public import Formalized.Common.Trichotomy.Excellent
import Formalized.Common.Trichotomy.ExcellentRelations
import Formalized.Common.Trichotomy.Pairs
import Formalized.Common.Trichotomy.StronglyMinimal

/-!
# A relation for the multiplication by a quotient of two slopes

Let `F` be an excellent family of plane curves in the strongly minimal structure `M`, and let
`(p, q)` be a point. We consider curves through `(p, q)` with the parameters `(b₁, b₂)`, `(e₁, e₂)`
and `(e₁', e₂')`, and we write `f`, `g`, `g'` for the functions that are given by these curves near
`(p, q)`.

The relation `P0021.transport` between `x`, `y` and `x'` says approximately that
`y - f x = g x' - f x'`. The differences are compared with the help of the curves through the points
`(p, y)`. The relation `P0021.product` between `x`, `y` and `m` says that for some `x'` we have
approximately `y - f x = g x' - f x'` and `m - f x = g' x' - f x'`. So the quotient of `m - f x` and
`y - f x` is approximately the quotient of `g' - f` and `g - f`. If this quotient has a limit `l` at
`p`, then the relation gives the multiplication by `l`.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language Trichotomy
open ClosureOperator (mem_closure_trans)

universe u v w

namespace P0021

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] (F : ExcellentFamily L M)

/-- The relation between `x`, `y` and `x'` that says approximately that the difference of `y` and
the value at `x` of the curve with the parameter `(b₁, b₂)` is equal to the difference of the values
at `x'` of the curves with the parameters `(e₁, e₂)` and `(b₁, b₂)`. -/
def transport (p b₁ b₂ e₁ e₂ : M) : Set ((M × M) × M) :=
  {u | ∃ w w' y' r₁ r₂ l : M, ((u.1.1, w), (b₁, b₂)) ∈ F.I ∧ ((u.2, w'), (b₁, b₂)) ∈ F.I ∧
    ((u.2, y'), (e₁, e₂)) ∈ F.I ∧ ((p, w), (r₂, b₂)) ∈ F.I ∧ ((p, w'), (r₂, l)) ∈ F.I ∧
    ((p, u.1.2), (r₁, b₂)) ∈ F.I ∧ ((p, y'), (r₁, l)) ∈ F.I}

/-- The relation between `x`, `y` and `m` that says approximately that the quotient of `m - f x` and
`y - f x` is a quotient of two slopes, where `f x` is the value at `x` of the curve with the
parameter `(b₁, b₂)`. For some `x'` the triple `(x, y, x')` satisfies the relation `transport` for
the parameter `(e₁, e₂)`, and `(x, m, x')` satisfies it for `(e₁', e₂')`. Moreover, each of these
two conditions holds for only finitely many `x'`. -/
def product (p b₁ b₂ e₁ e₂ e₁' e₂' : M) : Set (M × (M × M)) :=
  {v | (∃ x', ((v.1, v.2.1), x') ∈ transport F p b₁ b₂ e₁ e₂ ∧
      ((v.1, v.2.2), x') ∈ transport F p b₁ b₂ e₁' e₂') ∧
    {x' | ((v.1, v.2.1), x') ∈ transport F p b₁ b₂ e₁ e₂}.Finite ∧
    {x' | ((v.1, v.2.2), x') ∈ transport F p b₁ b₂ e₁' e₂'}.Finite}

variable {F} {A : Set M} {p b₁ b₂ e₁ e₂ e₁' e₂' : M}

/-- The relation `transport` is definable over its parameters. -/
theorem definableOver_mem_transport (hp : p ∈ L.dcl M A) (hb₁ : b₁ ∈ L.dcl M A)
    (hb₂ : b₂ ∈ L.dcl M A) (he₁ : e₁ ∈ L.dcl M A) (he₂ : e₂ ∈ L.dcl M A) {Z : Type w}
    [PlotSpace L M Z] {f : Z → (M × M) × M} (hf : L.DefinableOver A f) :
    L.DefinableOver A fun z => f z ∈ transport F p b₁ b₂ e₁ e₂ := by
  have h : L.IsDefinableSetOver A (transport F p b₁ b₂ e₁ e₂) := by
    refine .exists_elem (.exists_elem (.exists_elem (.exists_elem (.exists_elem
      (.exists_elem ?_)))))
    exact .and (F.definableOver_mem (by fun_prop (disch := assumption))) <|
      .and (F.definableOver_mem (by fun_prop (disch := assumption))) <|
      .and (F.definableOver_mem (by fun_prop (disch := assumption))) <|
      .and (F.definableOver_mem (by fun_prop (disch := assumption))) <|
      .and (F.definableOver_mem (by fun_prop (disch := assumption))) <|
      .and (F.definableOver_mem (by fun_prop (disch := assumption)))
        (F.definableOver_mem (by fun_prop (disch := assumption)))
  exact DefinableOver.comp h hf

/-- The relation `product` is definable over its parameters. -/
theorem isDefinableSetOver_product (hM : L.IsStronglyMinimal M) (hp : p ∈ A) (hb₁ : b₁ ∈ A)
    (hb₂ : b₂ ∈ A) (he₁ : e₁ ∈ A) (he₂ : e₂ ∈ A) (he₁' : e₁' ∈ A) (he₂' : e₂' ∈ A) :
    L.IsDefinableSetOver A (product F p b₁ b₂ e₁ e₂ e₁' e₂') := by
  have hle := (L.dcl M).le_closure A
  have hp := hle hp
  have hb₁ := hle hb₁
  have hb₂ := hle hb₂
  have he₁ := hle he₁
  have he₂ := hle he₂
  have he₁' := hle he₁'
  have he₂' := hle he₂'
  have hfin {e₁ e₂ : M} (he₁ : e₁ ∈ L.dcl M A) (he₂ : e₂ ∈ L.dcl M A) {f : M × (M × M) → M × M}
      (hf : L.DefinableOver A f) : L.DefinableOver A fun v : M × (M × M) =>
        {x' | (f v, x') ∈ transport F p b₁ b₂ e₁ e₂}.Finite := by
    have h := (hM.definableOver_infinite_elem (A := A)
      (P := fun (v : M × (M × M)) x' => (f v, x') ∈ transport F p b₁ b₂ e₁ e₂)
      (definableOver_mem_transport hp hb₁ hb₂ he₁ he₂ (by fun_prop (disch := assumption)))).not
    simpa only [not_infinite] using h
  refine .and (.exists_elem (.and ?_ ?_)) (.and ?_ ?_)
  · exact definableOver_mem_transport hp hb₁ hb₂ he₁ he₂ (by fun_prop)
  · exact definableOver_mem_transport hp hb₁ hb₂ he₁' he₂' (by fun_prop)
  · exact hfin he₁ he₂ (by fun_prop)
  · exact hfin he₁' he₂' (by fun_prop)

/-- If `(x, y, x')` satisfies the relation `transport`, then `y` is algebraic over the parameters,
`x` and `x'`. -/
theorem mem_acl_of_mem_transport (hp : p ∈ A) (hb₁ : b₁ ∈ A) (hb₂ : b₂ ∈ A) (he₁ : e₁ ∈ A)
    (he₂ : e₂ ∈ A) {x y x' : M} (h : ((x, y), x') ∈ transport F p b₁ b₂ e₁ e₂) :
    y ∈ L.acl M (A ∪ {x, x'}) := by
  obtain ⟨w, w', y', r₁, r₂, l, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  have key : ∀ {a b c t : M}, t ∈ L.acl M {a, b, c} → a ∈ L.acl M (A ∪ {x, x'}) →
      b ∈ L.acl M (A ∪ {x, x'}) → c ∈ L.acl M (A ∪ {x, x'}) → t ∈ L.acl M (A ∪ {x, x'}) :=
    fun h ha hb hc => mem_closure_trans (by rintro _ (rfl | rfl | rfl) <;> assumption) h
  have hle := (L.acl M).le_closure (A ∪ {x, x'})
  have hA : ∀ {a}, a ∈ A → a ∈ L.acl M (A ∪ {x, x'}) := fun ha => hle (.inl ha)
  have hx : x ∈ L.acl M (A ∪ {x, x'}) := hle (by simp)
  have hx' : x' ∈ L.acl M (A ∪ {x, x'}) := hle (by simp)
  have hw := key (F.y_mem_acl h₁) hx (hA hb₁) (hA hb₂)
  have hw' := key (F.y_mem_acl h₂) hx' (hA hb₁) (hA hb₂)
  have hy' := key (F.y_mem_acl h₃) hx' (hA he₁) (hA he₂)
  have hr₂ := key (F.fst_mem_acl h₄) (hA hp) hw (hA hb₂)
  have hl := key (F.snd_mem_acl h₅) (hA hp) hw' hr₂
  have hr₁ := key (F.fst_mem_acl h₇) (hA hp) hy' hl
  exact key (F.y_mem_acl h₆) (hA hp) hr₁ (hA hb₂)

/-- If `(x, y, m)` satisfies the relation `product`, then each of `y` and `m` is algebraic over the
parameters, `x` and the other one. -/
theorem mem_acl_of_mem_product (hp : p ∈ A) (hb₁ : b₁ ∈ A) (hb₂ : b₂ ∈ A) (he₁ : e₁ ∈ A)
    (he₂ : e₂ ∈ A) (he₁' : e₁' ∈ A) (he₂' : e₂' ∈ A) {x y m : M}
    (h : (x, (y, m)) ∈ product F p b₁ b₂ e₁ e₂ e₁' e₂') :
    m ∈ L.acl M (A ∪ {x, y}) ∧ y ∈ L.acl M (A ∪ {x, m}) := by
  -- the element `x'` is algebraic over the parameters, `x` and `y`, or `x` and `m`
  have key {e₁ e₂ e₁' e₂' y m x' : M} (he₁ : e₁ ∈ A) (he₂ : e₂ ∈ A) (he₁' : e₁' ∈ A)
      (he₂' : e₂' ∈ A) (h₁ : ((x, y), x') ∈ transport F p b₁ b₂ e₁ e₂)
      (h₂ : ((x, m), x') ∈ transport F p b₁ b₂ e₁' e₂')
      (hfin : {x' | ((x, y), x') ∈ transport F p b₁ b₂ e₁ e₂}.Finite) :
      m ∈ L.acl M (A ∪ {x, y}) := by
    have hle := (L.dcl M).le_closure (A ∪ {x, y})
    have hx' : x' ∈ L.acl M (A ∪ {x, y}) := by
      refine mem_acl_of_finite ?_ hfin h₁
      have hx : x ∈ L.dcl M (A ∪ {x, y}) := hle (by simp)
      have hy : y ∈ L.dcl M (A ∪ {x, y}) := hle (by simp)
      exact definableOver_mem_transport (hle (.inl hp)) (hle (.inl hb₁)) (hle (.inl hb₂))
        (hle (.inl he₁)) (hle (.inl he₂)) (by fun_prop (disch := assumption))
    refine mem_closure_trans ?_ (mem_acl_of_mem_transport hp hb₁ hb₂ he₁' he₂' h₂)
    rintro z (hz | rfl | rfl)
    exacts [(L.acl M).le_closure _ (.inl hz), (L.acl M).le_closure _ (by simp), hx']
  obtain ⟨⟨x', h₁, h₂⟩, h₃, h₄⟩ := h
  exact ⟨key he₁ he₂ he₁' he₂' h₁ h₂ h₃, key he₁' he₂' he₁ he₂ h₂ h₁ h₄⟩

/-- If `x` and `y` are independent over the parameters, then the relation `transport` holds for only
finitely many `x'`. -/
theorem finite_transport (hM : L.IsStronglyMinimal M) (hp : p ∈ A) (hb₁ : b₁ ∈ A) (hb₂ : b₂ ∈ A)
    (he₁ : e₁ ∈ A) (he₂ : e₂ ∈ A) {x y : M} (hA : L.acl M (A ∪ {x, y}) ≠ univ)
    (hxy : 2 ≤ (L.acl M).rk A {x, y}) :
    {x' | ((x, y), x') ∈ transport F p b₁ b₂ e₁ e₂}.Finite := by
  have hc := hM.isPregeometry_acl
  by_contra hinf
  obtain ⟨t, ht⟩ := (ne_univ_iff_exists_notMem _).1 hA
  have hle := (L.dcl M).le_closure (A ∪ {x, y})
  have hx : x ∈ L.dcl M (A ∪ {x, y}) := hle (by simp)
  have hy : y ∈ L.dcl M (A ∪ {x, y}) := hle (by simp)
  have h₁ := (hM.iff_infinite (P := fun x' => ((x, y), x') ∈ transport F p b₁ b₂ e₁ e₂)
    (definableOver_mem_transport (hle (.inl hp)) (hle (.inl hb₁)) (hle (.inl hb₂))
      (hle (.inl he₁)) (hle (.inl he₂)) (by fun_prop (disch := assumption))) ht).2 hinf
  have h₂ := mem_acl_of_mem_transport hp hb₁ hb₂ he₁ he₂ h₁
  -- exchange
  have h₃ : y ∉ L.acl M (A ∪ {x}) := fun h =>
    absurd (hxy.trans (hc.rk_pair_le_one h)) (by norm_num)
  have h₄ : y ∈ L.acl M (A ∪ {x} ∪ {t}) := by
    refine (L.acl M).monotone ?_ h₂
    rintro z (hz | rfl | rfl)
    exacts [.inl (.inl hz), .inl (.inr rfl), .inr rfl]
  refine ht ((L.acl M).monotone ?_ (hc.hasSteinitzExchange _ ⟨h₄, h₃⟩))
  rintro z ((hz | rfl) | rfl)
  exacts [.inl hz, by simp, by simp]

end P0021
