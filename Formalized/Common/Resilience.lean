module

public import Formalized.Common.Forking
public import Formalized.Vendor.NTP2Resilience.Statement
public import PaperLib.ModelTheory.Classification.Basic
import Formalized.Common.FiniteArrays
import Formalized.Common.Indiscernible
import Formalized.Vendor.NTP2Resilience.Equivalence

/-!
# NTP₂ theories are resilient

A theory is *resilient* if the following holds for all formulas `φ(x; y)`. Let `(eᵢ)`, for `i ∈ ℤ`,
be an indiscernible sequence of tuples in a model, and let `(fⱼ)`, for `j ∈ ℕ`, be a sequence with
`f₀ = e₀` that is indiscernible over all `eᵢ` with `i ≠ 0`. If the formulas `φ(x; eᵢ)` are
consistent, then the formulas `φ(x; fⱼ)` are consistent. The notion is due to I. Ben Yaacov and
A. Chernikov, *An independence theorem for NTP₂ theories*, J. Symb. Log. 79 (2014), 135–153
(arXiv:1207.0289), Definition 4.8; the equivalence with the form that is given here is Remark
4.9(i). They proved that every resilient theory is NTP₂ (Proposition 4.11) and asked whether the
converse is true (Question 4.14(i)).

A. Chernikov proved the converse in Lean (*NTP₂ and resilience*, 2026,
https://github.com/archernikov/ntp2-resilience). According to the documentation of that proof, the
argument comes from Section 7 of a draft with the title *Simplicity and cuts in indiscernible
sequences* (18 December 2026). The files of the proof are copied in
`Formalized/Vendor/NTP2Resilience`. Here we state the theorem with the definitions of this library.
As in the copied files, the language belongs to `Language.{0, 0}` and the models belong to `Type`.

* `FirstOrder.Language.Theory.IsNTP2.exists_forall_realize_of_isIndiscernibleSeq`: **NTP₂ theories
  are resilient.**
-/

@[expose] public section

universe w

open Set

namespace FirstOrder.Language

variable {L : Language.{0, 0}} {T : L.Theory}

/-- The definition of NTP₂ in the copied files follows from the one in this library. -/
theorem Theory.IsNTP2.not_tp₂ (hT : T.IsNTP2) : ¬ NTP2Resilience.TP₂ T := by
  rintro ⟨M, α, β, _, _, φ, d, k, -, hrow, hpath⟩
  refine hT.not_hasTreePropertyTwo φ (Formula.HasTreePropertyTwoIn.hasTreePropertyTwo (N := M)
    ⟨k, d, fun i J hJ => ?_, hpath⟩)
  rintro ⟨a, ha⟩
  exact hrow i (J.orderEmbOfFin hJ) (J.orderEmbOfFin hJ).strictMono
    ⟨a, fun j => ha _ (J.orderEmbOfFin_mem hJ j)⟩

/-- A sequence that is indiscernible over a set `A` is indiscernible over every family of tuples
from `A`, in the sense of the copied files. -/
theorem IsIndiscernibleSeq.indiscernibleOver {M : Type} [L.Structure M] {A : Set M}
    {I J β : Type} [LinearOrder I] {a : I → β → M} (h : L.IsIndiscernibleSeq A a) {p : J → β → M}
    (hp : ∀ j y, p j y ∈ A) : NTP2Resilience.IndiscernibleOver L p a := by
  intro n s t hst m u ψ
  let g : Fin m × β → (Fin n × β) ⊕ A := fun x =>
    Sum.elim (fun j => Sum.inr ⟨p j x.2, hp j x.2⟩) (fun l => Sum.inl (l, x.2)) (u x.1)
  have := (h.sameTypeOver hst).comp g ψ
  have key (s : Fin n → I) : (Sum.elim (fun x : Fin n × β => a (s x.1) x.2) fun c : A => (c : M)) ∘
      g = fun x => (Sum.elim p (a ∘ s)) (u x.1) x.2 := by
    funext x
    rcases hx : u x.1 with j | l <;> simp [g, hx]
  rwa [key, key] at this

/-- **NTP₂ theories are resilient** (A. Chernikov). Let `T` be an NTP₂ theory and `M` a model of
`T`. Let `(e i)`, for `i ∈ ℤ`, be an indiscernible sequence of tuples in `M`, and let `(f j)`, for
`j ∈ ℕ`, be a sequence with `f 0 = e 0` that is indiscernible over the entries of all `e i` with
`i ≠ 0`. If all finite subsets of the set of formulas `φ(x; e i)` are satisfiable, then all finite
subsets of the set of formulas `φ(x; f j)` are satisfiable. -/
theorem Theory.IsNTP2.exists_forall_realize_of_isIndiscernibleSeq (hT : T.IsNTP2) {M : Type}
    [L.Structure M] [Nonempty M] [M ⊨ T] {α β : Type} [Finite α] [Finite β]
    {φ : L.Formula (α ⊕ β)} {e : ℤ → β → M} {f : ℕ → β → M} (h₀ : f 0 = e 0)
    (he : L.IsIndiscernibleSeq ∅ e)
    (hf : L.IsIndiscernibleSeq {z | ∃ i ≠ 0, ∃ y, e i y = z} f)
    (h : ∀ s : Finset ℤ, ∃ a : α → M, ∀ i ∈ s, φ.Realize (Sum.elim a (e i))) (s : Finset ℕ) :
    ∃ a : α → M, ∀ j ∈ s, φ.Realize (Sum.elim a (f j)) := by
  classical
  obtain ⟨a, ha⟩ := NTP2Resilience.ResProof.of_ntp₂ hT.not_tp₂ (ModelType.of T M) α β φ e f h₀
    (he.indiscernibleOver fun j : Empty => j.elim)
    (hf.indiscernibleOver fun i y => ⟨i.1, i.2, y, rfl⟩)
    (fun n u => (h (Finset.univ.image u)).imp fun a ha i =>
      ha _ (Finset.mem_image_of_mem u (Finset.mem_univ i)))
    s.card fun j => (s.equivFin.symm j : ℕ)
  refine ⟨a, fun j hj => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i : Fin s.card, (s.equivFin.symm i : ℕ) = j := ⟨s.equivFin ⟨j, hj⟩, by simp⟩
  exact ha i

end FirstOrder.Language
