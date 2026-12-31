module

public import Formalized.P0091.OnePoint

/-!
# Extensions of frames by finitely many points

This file contains the main step of the construction. A finite part `Y` of a frame `F` is given, and
a copy of a smaller part `X` in another frame `E`. No arrow leads from `X` to a point of `Y` outside
of `X`. Then `E` can be extended by finitely many points such that the copy of `X` becomes part of a
copy of `Y`.

* `P0091.Frame.exists_extend`: the extension by finitely many points.
-/

@[expose] public section

namespace P0091

universe w

open Function Rounded

/-- **A copy of finitely many more points.** Let `X ⊆ Y` be finite parts of a frame `F` such that
every arrow from `X` into `Y` ends in `X`. Every sufficiently good copy of `X` in a frame `E` can be
extended to a copy of `Y` in an extension of `E`. How good the copy of `X` must be depends only on
`F`, `X`, `Y` and on the quality `J`, `K` that is wanted for the copy of `Y`. -/
theorem Frame.exists_extend {N : Type*} (F : Frame N) (X Y : Finset N) (hXY : X ⊆ Y)
    (hX : ∀ u ∈ X, ∀ n, F.mv n u ∈ Y → F.mv n u ∈ X) (J : Finset ℕ) (K : ℕ) :
    ∃ K' : ℕ, ∀ {M : Type w} (E : Frame M) (h : N → M),
      F.toLabelling.Copies E.toLabelling J K' X h →
        ∃ (M' : Type w) (E' : Frame M') (i : M → M') (h' : N → M'),
          E.toLabelling.Embeds E'.toLabelling i ∧ (∀ u ∈ X, h' u = i (h u)) ∧
            F.toLabelling.Copies E'.toLabelling J K Y h' := by
  classical
  induction hn : (Y \ X).card generalizing X with
  | zero =>
    obtain rfl : X = Y :=
      hXY.antisymm (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn))
    exact ⟨K, fun E h hc => ⟨_, E, id, h, .refl _, fun _ _ => rfl, hc⟩⟩
  | succ n ih =>
    -- a point outside of `X` all of whose arrows into `Y` end in `X`
    obtain ⟨v, hv, hsink⟩ := F.acyclic.exists_sink (V := Y \ X) (Finset.card_pos.1 (by omega))
    obtain ⟨hvY, hvX⟩ := Finset.mem_sdiff.1 hv
    have hv' : ∀ u ∈ X, ∀ n, F.mv n u ≠ v := fun u hu n e => hvX (e ▸ hX u hu n (e ▸ hvY))
    have hins : ∀ u ∈ insert v X, ∀ n, F.mv n u ∈ Y → F.mv n u ∈ insert v X := by
      intro u hu n huY
      rcases Finset.mem_insert.1 hu with rfl | hu
      · by_cases h : F.mv n u ∈ X
        · exact Finset.mem_insert_of_mem h
        · rw [hsink n (Finset.mem_sdiff.2 ⟨huY, h⟩)]
          exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hX u hu n huY)
    have hcard : (Y \ insert v X).card = n := by
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem hv, hn, Nat.add_sub_cancel]
    obtain ⟨K₁, h₁⟩ := ih (insert v X) (Finset.insert_subset hvY hXY) hins hcard
    obtain ⟨K₂, h₂⟩ := F.extend_one.{w} hvX hv' J K₁
    refine ⟨K₂, fun E h hc => ?_⟩
    obtain ⟨E₁, hemb, hc₁⟩ := h₂ E h hc
    obtain ⟨M', E', i, h', hi, hh, hc'⟩ := h₁ E₁ _ hc₁
    refine ⟨M', E', i ∘ some, h', hi.trans hemb, fun u hu => ?_, hc'⟩
    have huv : u ≠ v := fun e => hvX (e ▸ hu)
    rw [hh u (Finset.mem_insert_of_mem hu), optionMap_of_ne h huv, comp_apply]

end P0091
