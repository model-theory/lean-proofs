module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Order.Hom.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Coherent subsequences

Let `v 0, v 1, …` be injective maps from a set `W` to a set `V`. There are long finite subsequences
in which two different maps never agree at two given different points. This is an application of
Ramsey's theorem to pairs of indices. The proof finds the subsequence directly, by means of a
nonprincipal ultrafilter on `ℕ`.
-/

public section

/-- **Coherent subsequences.** Let `v n : W → V` be injective maps, let `Φ` be a finite set of pairs
of elements of `W`, and let `K` be a natural number. There are `K` indices such that for any two
different ones, `i` and `j`, and for each pair `(w, w')` in `Φ` the equation `v i w = v j w'` holds
only if `w = w'`. -/
theorem exists_orderEmbedding_coherent {W V : Type*} (v : ℕ → W → V)
    (hv : ∀ n, Function.Injective (v n)) (Φ : Finset (W × W)) (K : ℕ) :
    ∃ e : Fin K ↪o ℕ, ∀ i j, i ≠ j → ∀ p ∈ Φ, v (e i) p.1 = v (e j) p.2 → p.1 = p.2 := by
  -- "almost all" refers to this ultrafilter
  let U := Filter.hyperfilter ℕ
  -- Suppose that `v i w = v j w'` for almost all `i` and almost all `j`. Then there are `i`, `j`
  -- and `k` with `v j w = v k w' = v i w = v j w'`, and so `w = w'`.
  have key {w w' : W} (hne : w ≠ w') : ∀ᶠ i in U, ∀ᶠ j in U, v i w ≠ v j w' := by
    by_contra h
    simp only [← Ultrafilter.eventually_not, not_not, ne_eq] at h
    obtain ⟨i, hi⟩ := h.exists
    obtain ⟨j, hj, hj'⟩ := (h.and hi).exists
    obtain ⟨k, hk, hk'⟩ := (hj.and hi).exists
    exact hne (hv j (hk.trans (hk'.symm.trans hj')))
  -- so almost all `i` and almost all `j` have the property that we want
  let r (i j : ℕ) : Prop := i < j ∧ ∀ p ∈ Φ, p.1 ≠ p.2 → v i p.1 ≠ v j p.2 ∧ v i p.2 ≠ v j p.1
  have hr : ∀ᶠ i in U, ∀ᶠ j in U, r i j := by
    simp only [r, Filter.eventually_and, Filter.eventually_all_finset,
      Filter.eventually_imp_distrib_left]
    exact ⟨.of_forall fun i => Nat.hyperfilter_le_atTop (Filter.eventually_gt_atTop i),
      fun p _ hne => ⟨key hne, key hne.symm⟩⟩
  -- and we can choose the indices one after the other
  obtain ⟨f, -, hf⟩ := exists_seq_of_forall_finset_exists (fun i => ∀ᶠ j in U, r i j) r
    fun s hs => (hr.and ((Filter.eventually_all_finset s).2 hs)).exists
  refine ⟨(Fin.valOrderEmb K).trans (OrderEmbedding.ofStrictMono f fun i j hij => (hf i j hij).1),
    fun i j hij p hp h => ?_⟩
  by_contra hne
  rcases hij.lt_or_gt with hij | hij
  · exact ((hf _ _ hij).2 p hp hne).1 h
  · exact ((hf _ _ hij).2 p hp hne).2 h.symm
