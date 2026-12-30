module

public import Formalized.P0102.PropertyU.Main
public import Formalized.P0102.V4.Countable
public import Formalized.P0102.V4.PropertyU
public import Formalized.Common.GaugedLogic.LowenheimSkolem

/-!
# Condition (S) implies existential closedness

* `P0102.GVFHeight.isExistentiallyClosed_of_hasS`: an algebraically closed globally valued field
  with an element of positive height and with condition (S) is existentially closed in every
  extension. This is the implication (3) ⇒ (1) of the linear criterion (Theorem 1.5 of the paper on
  P0102), and Proposition 6.2 of the paper for fields with (S). It has no other hypothesis.

Proof. Every finite subset of the field `K` lies in a countable algebraically closed subfield `K₀`
with (S) and with an element of positive height (`P0102.GVFHeight.exists_countable_isAlgClosed`).
The field `K₀` satisfies property (U) (`P0102.GVFHeight.propertyU`), and every globally valued field
has an algebraically closed extension with finite defects
(`P0102.GVFHeight.exists_extension_finiteDefects`). So `K₀` is existentially closed in every
extension (`P0102.GVFHeight.isExistentiallyClosed_of_propertyU`).
-/

@[expose] public section

open FirstOrder GaugedLogic

universe w

namespace P0102.GVFHeight

variable {e : ℝ}

/-- An algebraically closed globally valued field with an element of positive height and with
condition (S) is existentially closed in every extension. This is the implication (3) ⇒ (1) of the
linear criterion. -/
theorem isExistentiallyClosed_of_hasS {K : Type w} [Field K] [IsAlgClosed K] {H : GVFHeight e K}
    (hpos : ∃ x, 0 < H.ht x) (hS : H.HasS) {L : Type w} [Field L] (H' : GVFHeight e L)
    (f : K →+* L) (hf : ∀ {n : ℕ} (x : Fin n → K), H'.toFun (f ∘ x) = H.toFun x) :
    (H.toEmb H' f hf).IsExistentiallyClosed := by
  refine Emb.isExistentiallyClosed_of_forall_exists fun n b => ?_
  obtain ⟨x₀, hx₀⟩ := hpos
  obtain ⟨K₀, _, _, _, i, hi, hd⟩ := H.exists_countable_isAlgClosed
    (A := insert x₀ (Set.range b)) ((Set.countable_range b).insert x₀)
  have hS₀ : (H.comap i).HasS := by
    obtain ⟨C, hC⟩ := hS
    exact ⟨C, fun r hr => hd r _ (hC r hr)⟩
  have hpos₀ : ∃ x, 0 < (H.comap i).ht x := by
    obtain ⟨y, hy⟩ := hi (Set.mem_insert _ _)
    exact ⟨y, by rwa [GVFHeight.comap_ht, hy]⟩
  refine ⟨K₀, (H.comap i).toStructure, (H.comap i).toEmb H i fun _ => rfl,
    fun j => hi (Set.mem_insert_of_mem _ ⟨j, rfl⟩), ?_⟩
  exact isExistentiallyClosed_of_propertyU hpos₀ ((H.comap i).propertyU hpos₀ hS₀)
    (fun _ _ H' => H'.exists_extension_finiteDefects) H' (f.comp i) fun x => hf (i ∘ x)

end P0102.GVFHeight
