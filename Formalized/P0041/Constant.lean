module

public import Formalized.P0041.Basic
public import Formalized.Common.Rounded.Simple

/-!
# Gluing along a coherent sequence

This file contains the step of the proof that replaces the independence theorem: if a closed set `Q`
is moved by a coherent sequence `ρ 0, ρ 1, …` of automorphisms over `S ∩ Q`, then the set `S` can be
moved in such a way that its new position relative to all `ρ n Q` is that of `S` relative to `Q`.

For the proof one copy of `S` is glued to all sets `ρ n Q` at the same time
(`Rounded.Rounding.Frame.exists_glue_copies`). This is possible because the sequence is coherent.
Then the glued frame is embedded into the monster model.
-/

@[expose] public noncomputable section

namespace P0041

open Cardinal FirstOrder Language Rounded

variable {P : Type} [NormedAddCommGroup P] [ProperSpace P] {G : ℕ → Type}
  [∀ k, AddCommGroup (G k)] {R : Rounding P G} {𝕄 : Type 1} [R.lang.Structure 𝕄]

/-- Let `S` and `Q` be small closed sets, and let `ρ n` be automorphisms that fix `S ∩ Q` and
preserve the positions. Suppose that the sequence is coherent: `ρ m x = ρ n y` for `m ≠ n` and
elements `x`, `y` of `Q` only if `x = y`. Then there are automorphisms `τ n` that agree with `ρ n`
on `Q` and with each other on `S`. -/
theorem exists_constant [Nonempty 𝕄] [𝕄 ⊨ R.theory] {F : R.Frame 𝕄} (hF : IsBig F) {S Q : Set 𝕄}
    [Small.{0} S] [Small.{0} Q] (hS : F.Closed S) (hQ : F.Closed Q) (ρ : ℕ → 𝕄 ≃[R.lang] 𝕄)
    (hρ : ∀ n, ρ n ∈ Fix F (S ∩ Q))
    (hcoh : ∀ m n, m ≠ n → ∀ x ∈ Q, ∀ y ∈ Q, ρ m x = ρ n y → x = y) :
    ∃ τ : ℕ → 𝕄 ≃[R.lang] 𝕄, (∀ n, ∀ x ∈ Q, τ n x = ρ n x) ∧ ∀ n, ∀ x ∈ S, τ n x = τ 0 x := by
  have hρF (n : ℕ) : F.Embeds F (ρ n) := hF.fits.embeds_equiv (ρ n)
  have hinj (m n : ℕ) (x y : 𝕄) (hx : x ∈ Q) (hy : y ∈ Q) (h : ρ m x = ρ n y) : x = y := by
    by_cases hmn : m = n
    · exact (ρ n).injective (hmn ▸ h)
    · exact hcoh m n hmn x hx y hy h
  -- a small closed set that contains everything that is given
  let V : Set 𝕄 := S ∪ Q ∪ ⋃ n, ρ n '' Q
  have hV : F.Closed V := (hS.union hQ).union (.iUnion fun n => hQ.image (hρF n))
  have hρV (n : ℕ) (x : 𝕄) (hx : x ∈ Q) : ρ n x ∈ V := .inr (Set.mem_iUnion.2 ⟨n, x, hx, rfl⟩)
  -- we glue one copy of `S` to all sets `ρ n '' Q`
  have hSV : (F.on hV).Closed ((↑) ⁻¹' S) := fun n x hx => hS n x hx
  have hQV : (F.on hV).Closed ((↑) ⁻¹' Q) := fun n x hx => hQ n x hx
  obtain ⟨D, j₀, hD, hϑ⟩ := (F.on hV).exists_glue_copies hSV hQV
    (fun n x => ⟨ρ n x, hρV n x x.2⟩)
    (fun n => ⟨fun x y h => Subtype.ext (Subtype.ext ((ρ n).injective (Subtype.mk.inj h))),
      fun k x => Subtype.ext ((hρF n).mv k x), fun x y => (hρF n).comp x y,
      fun k x y => (hρF n).col k x y⟩)
    (fun m n x y h => Subtype.ext (Subtype.ext (hinj m n x y x.2 y.2 (Subtype.mk.inj h))))
    (fun n x hx => Subtype.ext ((hρ n).1 x ⟨hx, x.2⟩))
    fun n x _ y _ => ⟨F.comp_of_conn hF.conn _ _, (hρ n).2 y⟩
  choose ϑ hϑ hϑS hϑQ using hϑ
  -- the glued frame embeds into the monster model over `V`
  obtain ⟨j, hj, hjV⟩ := Rounding.Frame.exists_embeds hF.isMonster.isSaturated aleph0_lt_univ.le
    hF.fits D (lift_mk_lt_lift_univ.{0} _) (lift_mk_lt_lift_univ.{0} V) (hD.alike (F.on_embeds hV))
  -- the inclusion of `S ∪ Q` and the map `j ∘ ϑ n` are two embeddings of the same frame
  choose τ hτ using fun n => (((F.on_embeds hV).trans ((F.on hV).on_embeds (hSV.union hQV))).alike
    (hj.trans (hϑ n))).exists_equiv hF.isMonster hF.fits (lift_mk_lt_lift_univ.{0} _)
  have hτS (n : ℕ) (x : 𝕄) (hx : x ∈ S) : τ n x = j (j₀ ⟨x, .inl (.inl hx)⟩) :=
    (hτ n ⟨⟨x, _⟩, .inl hx⟩).trans (congrArg j (hϑS n _ hx))
  have hτQ (n : ℕ) (x : 𝕄) (hx : x ∈ Q) : τ n x = ρ n x := by
    let x' : ↥((↑) ⁻¹' S ∪ (↑) ⁻¹' Q : Set V) := ⟨⟨x, .inl (.inr hx)⟩, .inr hx⟩
    exact (hτ n x').trans ((congrArg j (hϑQ n x' hx)).trans (hjV _))
  exact ⟨τ, hτQ, fun n x hx => (hτS n x hx).trans (hτS 0 x hx).symm⟩

end P0041
