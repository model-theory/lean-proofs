module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Tactic

/-!
# Extension of homomorphisms with values in divisible groups

* `OAG.exists_extension`: divisible groups are injective (Baer's theorem).
* `OAG.exists_common_extension`: two homomorphisms that agree on the intersection of their domains
  `X₁` and `X₂` have a common extension with values in a divisible group.
* `OAG.exists_extension_of_chain`: extension of a homomorphism that is given on a subgroup `X`, if
  it is close to given homomorphisms `κ j` on the members `V j` of a finite chain of subgroups.
-/

@[expose] public section

namespace OAG

variable {A B Q : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup Q]

/-- The subgroup `E` is divisible. -/
def IsDivisible (E : AddSubgroup Q) : Prop := ∀ (n : ℕ), n ≠ 0 → ∀ q ∈ E, ∃ q' ∈ E, n • q' = q

/-- **Baer's theorem.** Divisible groups are injective. Let `j : A → B` be a homomorphism, and let
`f` be a homomorphism from `A` to a divisible group `E` that vanishes on the kernel of `j`. Then `f`
factors through `j`. -/
theorem exists_extension {E : AddSubgroup Q} (hE : IsDivisible E) (j : A →+ B) (f : A →+ Q)
    (hf : ∀ a, f a ∈ E) (h : ∀ a, j a = 0 → f a = 0) :
    ∃ F : B →+ Q, (∀ b, F b ∈ E) ∧ ∀ a, F (j a) = f a := by
  have : IsDivisibleBy E ℕ := ⟨fun q {n} hn => by
    obtain ⟨q', hq', h⟩ := hE n hn q q.2
    exact ⟨⟨q', hq'⟩, Subtype.ext h⟩⟩
  obtain ⟨F, hF⟩ := (Module.Baer.of_isDivisibleBy E).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift j) (QuotientAddGroup.kerLift_injective j)
    (QuotientAddGroup.lift j.ker (f.codRestrict E hf) fun a ha => Subtype.ext (h a ha))
  exact ⟨E.subtype.comp F, fun b => (F b).2, fun a =>
    congrArg Subtype.val (DFunLike.congr_fun hF (a : A ⧸ j.ker))⟩

/-- Two homomorphisms that agree on `X₁ ∩ X₂` and map `X₁` and `X₂` to a divisible group `E` have a
common extension with values in `E`. -/
theorem exists_common_extension {E : AddSubgroup Q} (hE : IsDivisible E) {X₁ X₂ : AddSubgroup A}
    (f₁ f₂ : A →+ Q) (h : ∀ x ∈ X₁, x ∈ X₂ → f₁ x = f₂ x) (h₁ : ∀ x ∈ X₁, f₁ x ∈ E)
    (h₂ : ∀ x ∈ X₂, f₂ x ∈ E) :
    ∃ F : A →+ Q, (∀ a, F a ∈ E) ∧ (∀ x ∈ X₁, F x = f₁ x) ∧ ∀ x ∈ X₂, F x = f₂ x := by
  obtain ⟨F, hFE, hF⟩ := exists_extension (A := X₁ × X₂) hE (X₁.subtype.coprod X₂.subtype)
    ((f₁.comp X₁.subtype).coprod (f₂.comp X₂.subtype))
    (fun x => by simpa using add_mem (h₁ x.1 x.1.2) (h₂ x.2 x.2.2)) (by
      rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hxy
      have hxy' : x + y = 0 := by simpa using hxy
      obtain rfl : x = -y := eq_neg_of_add_eq_zero_left hxy'
      have := h (-y) hx (neg_mem hy)
      simp [this])
  refine ⟨F, hFE, fun x hx => ?_, fun x hx => ?_⟩
  · simpa using hF (⟨x, hx⟩, 0)
  · simpa using hF (0, ⟨x, hx⟩)

/-- **Extension along a chain.** Let `V 0 ≥ V 1 ≥ … ≥ V m` be subgroups of `A`, and let `κ j` be
endomorphisms that preserve `V j` and `V (j + 1)`. Let `f` be a homomorphism that is close to `κ j`
on `X ∩ V j`: the values of `f - κ j` are in `V (j + 1)`. Let `h` be a homomorphism that agrees with
`f` on `X ∩ V m` and preserves `V m`. Then there is a homomorphism `g` that agrees with `h` on `V m`
and with `f` on `X ∩ V 0`, and that is close to `κ j` on `V j`.

All homomorphisms can be required to have an additional property that is given by a subgroup `P` of
`A × A`. The assumption `hglue` says that this is possible for one step of the chain. -/
theorem exists_extension_of_chain (P : AddSubgroup (A × A)) (X : AddSubgroup A) (f : A →+ A)
    (V : ℕ → AddSubgroup A) (κ : ℕ → A →+ A) (m : ℕ) (hV : ∀ j < m, V (j + 1) ≤ V j)
    (hκ : ∀ j < m, ∀ v ∈ V j, κ j v ∈ V j) (hκ' : ∀ j < m, ∀ v ∈ V (j + 1), κ j v ∈ V (j + 1))
    (hf : ∀ j < m, ∀ v ∈ X, v ∈ V j → f v - κ j v ∈ V (j + 1)) (hfP : ∀ v ∈ X, (v, f v) ∈ P)
    (hglue : ∀ j < m, ∀ u₁ u₂ : A →+ A, (∀ v ∈ X, v ∈ V (j + 1) → u₁ v = u₂ v) →
      (∀ v ∈ X, v ∈ V j → u₁ v ∈ V (j + 1) ∧ (v, κ j v + u₁ v) ∈ P) →
      (∀ v ∈ V (j + 1), u₂ v ∈ V (j + 1) ∧ (v, κ j v + u₂ v) ∈ P) →
      ∃ e : A →+ A, (∀ v ∈ X, v ∈ V j → e v = u₁ v) ∧ (∀ v ∈ V (j + 1), e v = u₂ v) ∧
        ∀ v ∈ V j, e v ∈ V (j + 1) ∧ (v, κ j v + e v) ∈ P)
    (h : A →+ A) (hh : ∀ v ∈ V m, h v ∈ V m ∧ (v, h v) ∈ P)
    (hhf : ∀ v ∈ X, v ∈ V m → h v = f v) :
    ∃ g : A →+ A, (∀ v ∈ V m, g v = h v) ∧ (∀ v ∈ X, v ∈ V 0 → g v = f v) ∧
      (∀ j < m, ∀ v ∈ V j, g v - κ j v ∈ V (j + 1)) ∧ ∀ v ∈ V 0, (v, g v) ∈ P := by
  induction m generalizing h with
  | zero => exact ⟨h, fun _ _ => rfl, hhf, by simp, fun v hv => (hh v hv).2⟩
  | succ m ih =>
    have hm := m.lt_succ_self
    obtain ⟨e, he₁, he₂, he⟩ := hglue m hm (f - κ m) (h - κ m)
      (fun v hv hv' => by simp [hhf v hv hv'])
      (fun v hv hv' => ⟨hf m hm v hv hv', by simpa using hfP v hv⟩)
      (fun v hv => ⟨sub_mem (hh v hv).1 (hκ' m hm v hv), by simpa using (hh v hv).2⟩)
    obtain ⟨g, hg₁, hg₂, hg₃, hg₄⟩ := ih (fun j hj => hV j (hj.trans hm))
      (fun j hj => hκ j (hj.trans hm)) (fun j hj => hκ' j (hj.trans hm))
      (fun j hj => hf j (hj.trans hm)) (fun j hj => hglue j (hj.trans hm)) (κ m + e)
      (fun v hv => ⟨add_mem (hκ m hm v hv) (hV m hm (he v hv).1), (he v hv).2⟩)
      (fun v hv hv' => by simp [he₁ v hv hv'])
    refine ⟨g, fun v hv => ?_, hg₂, fun j hj v hv => ?_, hg₄⟩
    · rw [hg₁ v (hV m hm hv)]
      simp [he₂ v hv]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hg₃ j hj v hv
      · rw [hg₁ v hv]
        simpa using (he v hv).1

end OAG
