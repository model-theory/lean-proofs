module

public import Formalized.P0158.Base
public import Formalized.P0158.Split

/-!
# Few patterns over a point, at almost all stages

Let `ρ(w; y)` be a formula, and let `a 0, a 1, …` be an enumeration of the tuples of fixed elements
of the length of `y`. The *pattern of level `h`* of a tuple `w` at a stage consists of the truth
values of `ρ(w; a i)` for `i < h`.

`P0158.eventually_not_exists_split` transfers the lemma on split types
(`P0158.exists_card_le_of_split`) to the stages: at almost all stages there are no `K` points of
the sample space with the same value of the random point `X` (or `Y`), for which the witness
`Z (false, false)` and a second witness agree on the first instances of `ρ` and `φ` over fixed
elements, and whose patterns of level `h` are pairwise different.

The proof realizes a counterexample in the limit, with a scenario whose sample spaces have one
point.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Filter Cardinal

namespace P0158

/-- A function with finitely many values is constant on a set of an ultrafilter. -/
theorem exists_eventually_eq_of_finite {α : Type*} [Finite α] (𝒰 : Ultrafilter ℕ) (f : ℕ → α) :
    ∃ a, ∀ᶠ j in (𝒰 : Filter ℕ), f j = a := by
  by_contra hcon
  have h1 : ∀ a, ∀ᶠ j in (𝒰 : Filter ℕ), f j ≠ a := fun a =>
    Ultrafilter.eventually_not.2 fun h => hcon ⟨a, h⟩
  obtain ⟨j, hj⟩ := (Filter.eventually_all.2 h1).exists
  exact hj (f j) rfl

/-- A choice at every stage. -/
theorem exists_eventually_of_eventually_exists {β : ℕ → Type*} [∀ j, Nonempty (β j)]
    {F : Filter ℕ} {Q : ∀ j, β j → Prop} (h : ∀ᶠ j in F, ∃ y, Q j y) :
    ∃ f : ∀ j, β j, ∀ᶠ j in F, Q j (f j) := by
  classical
  exact ⟨fun j => if hj : ∃ y, Q j y then hj.choose else Classical.arbitrary _,
    h.mono fun j hj => by simp only [hj, dite_true]; exact hj.choose_spec⟩

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type (max u v)} [L.Structure 𝕄] [Nonempty 𝕄]
  {κ : Cardinal.{max u v}} {l m : ℕ} {p : Set (L.Formula (Fin l))}
  {φ : L.Formula (Fin l ⊕ Fin m)} {lam C : ℝ} {st : Stages (𝕄 := 𝕄) p φ lam C}
  [Countable L.Symbols]

/-- **The lemma on split types at almost all stages.** -/
theorem eventually_not_exists_split (fr : Frame st) (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄)
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {k : ℕ} (ρ : L.Formula (Fin l ⊕ Fin k))
    {K : ℕ} {p₀ : Finset (L.Formula (Fin l))} (hp₀ : ↑p₀ ⊆ p)
    (hsplit : ∀ (M : Set 𝕄) [IsModelSet L M], #M < κ → ∀ (b : Fin m → 𝕄) (n : ℕ)
      (u₀ u₁ : Fin n → Fin l → 𝕄),
      (∀ j, ∀ χ ∈ p₀, χ.Realize (u₀ j)) → (∀ j, ∀ χ ∈ p₀, χ.Realize (u₁ j)) →
      (∀ j (a : Fin k → 𝕄), (∀ i, a i ∈ M) →
        (ρ.Realize (Sum.elim (u₀ j) a) ↔ ρ.Realize (Sum.elim (u₁ j) a))) →
      (∀ j (c : Fin m → 𝕄), (∀ i, c i ∈ M) →
        (φ.Realize (Sum.elim (u₀ j) c) ↔ φ.Realize (Sum.elim (u₁ j) c))) →
      (∀ j, ¬ φ.Realize (Sum.elim (u₀ j) b)) → (∀ j, φ.Realize (Sum.elim (u₁ j) b)) →
      (∀ j j', j ≠ j' → ∃ a : Fin k → 𝕄, (∀ i, a i ∈ M) ∧
        ¬ (ρ.Realize (Sum.elim (u₀ j) a) ↔ ρ.Realize (Sum.elim (u₀ j') a))) →
      n < K)
    (pnt : ∀ j, st.Ω j → Fin m → 𝕄) (s : Bool × Bool)
    (hpnt0 : ∀ j ω, ¬ φ.Realize (Sum.elim (st.Z j ω (false, false)) (pnt j ω)))
    (hpnt1 : ∀ j ω, φ.Realize (Sum.elim (st.Z j ω s) (pnt j ω)))
    (a : ℕ → Fin k → (opLang L l).Term Empty) (ha : Function.Surjective a)
    (c : ℕ → Fin m → (opLang L l).Term Empty) (hc : Function.Surjective c)
    (Nf : ℕ → ℕ) (hNf : ∀ G, ∀ᶠ j in atTop, G ≤ Nf j) (h : ℕ) :
    ∀ᶠ j in (𝒰 : Filter ℕ), ∀ (x : Fin m → 𝕄) (ω : Fin K → st.Ω j), (∀ n, pnt j (ω n) = x) →
      (∀ n, ∀ i < Nf j,
        (ρ.Realize (Sum.elim (st.Z j (ω n) (false, false)) fun c' => fr.fix j (a i c')) ↔
          ρ.Realize (Sum.elim (st.Z j (ω n) s) fun c' => fr.fix j (a i c'))) ∧
        (φ.Realize (Sum.elim (st.Z j (ω n) (false, false)) fun c' => fr.fix j (c i c')) ↔
          φ.Realize (Sum.elim (st.Z j (ω n) s) fun c' => fr.fix j (c i c')))) →
      ¬ ∀ n n', n ≠ n' → ∃ i < h,
        ¬ (ρ.Realize (Sum.elim (st.Z j (ω n) (false, false)) fun c' => fr.fix j (a i c')) ↔
          ρ.Realize (Sum.elim (st.Z j (ω n') (false, false)) fun c' => fr.fix j (a i c'))) := by
  classical
  by_contra hcon
  rw [← Ultrafilter.eventually_not] at hcon
  have hne : ∀ j, Nonempty ((Fin m → 𝕄) × (Fin K → st.Ω j)) := fun j => by
    have : Nonempty (st.Ω j) := by
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      have := st.sum_one j
      simp at this
    infer_instance
  obtain ⟨f, hf⟩ := exists_eventually_of_eventually_exists
    (β := fun j => (Fin m → 𝕄) × (Fin K → st.Ω j)) (Q := fun j y => (∀ n, pnt j (y.2 n) = y.1) ∧
      (∀ n, ∀ i < Nf j,
        (ρ.Realize (Sum.elim (st.Z j (y.2 n) (false, false)) fun c' => fr.fix j (a i c')) ↔
          ρ.Realize (Sum.elim (st.Z j (y.2 n) s) fun c' => fr.fix j (a i c'))) ∧
        (φ.Realize (Sum.elim (st.Z j (y.2 n) (false, false)) fun c' => fr.fix j (c i c')) ↔
          φ.Realize (Sum.elim (st.Z j (y.2 n) s) fun c' => fr.fix j (c i c')))) ∧
      ∀ n n', n ≠ n' → ∃ i < h,
        ¬ (ρ.Realize (Sum.elim (st.Z j (y.2 n) (false, false)) fun c' => fr.fix j (a i c')) ↔
          ρ.Realize (Sum.elim (st.Z j (y.2 n') (false, false)) fun c' => fr.fix j (a i c'))))
    (hcon.mono fun j hj => by
      by_contra hnot
      exact hj fun x ω h1 h2 h3 => hnot ⟨(x, ω), h1, h2, h3⟩)
  -- the scenario with one point at every stage
  let sc : Scenario 𝕄 l m Unit (Fin K × Bool) :=
    { Ω := fun _ => PUnit.{max u v + 1}
      fin := fun _ => inferInstance
      P := fun _ _ => 1
      nonneg := fun _ _ => zero_le_one
      sum_one := fun _ => by simp
      pt := fun j _ _ => (f j).1
      w := fun j _ nb =>
        cond nb.2 (st.Z j ((f j).2 nb.1) s) (st.Z j ((f j).2 nb.1) (false, false)) }
  obtain ⟨σ, -, hσ⟩ := (fr.sys sc).exists_realize_likely h𝕄 hκ 𝒰 (ι := Empty)
    (fun i _ => i.elim) (fun i => i.elim) (fun i => i.elim) (c := 0)
    (fun I => by rw [Finset.eq_empty_of_isEmpty I]; simp) zero_lt_one
  have hmod := fr.isModelSet_fixed sc hσ
  have hev := hf.and ((hNf 0).filter_mono h𝒰)
  refine lt_irrefl K (hsplit (fixedSet σ) (mk_fixedSet_lt σ hκ)
    (fun c' => σ (ptVar () (Term.var c'))) K (fun n c' => σ (wVar (n, false) c'))
    (fun n c' => σ (wVar (n, true) c')) ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · intro n χ hχ
    have := fr.realize_of_eventually sc hσ (ψ := χ.relabel (wVar (n, false)))
      (((st.realize_p χ (hp₀ hχ)).filter_mono h𝒰).mono fun j hj ω => by
        rw [Formula.realize_relabel]
        exact hj ((f j).2 n) (false, false))
    rwa [Formula.realize_relabel] at this
  · intro n χ hχ
    have := fr.realize_of_eventually sc hσ (ψ := χ.relabel (wVar (n, true)))
      (((st.realize_p χ (hp₀ hχ)).filter_mono h𝒰).mono fun j hj ω => by
        rw [Formula.realize_relabel]
        exact hj ((f j).2 n) s)
    rwa [Formula.realize_relabel] at this
  · intro n a' ha'
    choose ts hts using ha'
    obtain rfl : a' = fun i => σ (fixedVar (ts i)) := funext fun i => (hts i).symm
    obtain ⟨i₀, rfl⟩ := ha ts
    rw [← realize_instW, ← realize_instW, ← Formula.realize_iff]
    refine fr.realize_of_eventually sc hσ ?_
    filter_upwards [hf, (hNf (i₀ + 1)).filter_mono h𝒰] with j hj hN ω
    rw [Formula.realize_iff, fr.realize_instW_fixed sc, fr.realize_instW_fixed sc]
    exact (hj.2.1 n i₀ (by omega)).1
  · intro n c₀ hc₀
    choose ts hts using hc₀
    obtain rfl : c₀ = fun i => σ (fixedVar (ts i)) := funext fun i => (hts i).symm
    obtain ⟨i₀, rfl⟩ := hc ts
    rw [← realize_instW, ← realize_instW, ← Formula.realize_iff]
    refine fr.realize_of_eventually sc hσ ?_
    filter_upwards [hf, (hNf (i₀ + 1)).filter_mono h𝒰] with j hj hN ω
    rw [Formula.realize_iff, fr.realize_instW_fixed sc, fr.realize_instW_fixed sc]
    exact (hj.2.1 n i₀ (by omega)).2
  · intro n
    rw [← realize_instW]
    refine (fr.realize_iff_of_eventually sc hσ (Q := False) ?_).not.2 not_false
    filter_upwards [hf] with j hj ω
    rw [fr.realize_instW_pt sc, iff_false]
    have := hpnt0 j ((f j).2 n)
    rw [hj.1 n] at this
    exact this
  · intro n
    rw [← realize_instW]
    refine (fr.realize_iff_of_eventually sc hσ (Q := True) ?_).2 trivial
    filter_upwards [hf] with j hj ω
    rw [fr.realize_instW_pt sc, iff_true]
    have := hpnt1 j ((f j).2 n)
    rw [hj.1 n] at this
    exact this
  · intro n n' hnn'
    obtain ⟨g, hg⟩ := exists_eventually_of_eventually_exists (β := fun _ => ℕ)
      (Q := fun j i => i < h ∧ ¬ (ρ.Realize (Sum.elim (st.Z j ((f j).2 n) (false, false))
        fun c' => fr.fix j (a i c')) ↔ ρ.Realize (Sum.elim (st.Z j ((f j).2 n') (false, false))
        fun c' => fr.fix j (a i c')))) (hf.mono fun j hj => hj.2.2 n n' hnn')
    obtain ⟨i₀, hi₀⟩ := exists_eventually_eq_of_finite 𝒰
      fun j => (⟨min (g j) h, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (h + 1))
    refine ⟨fun c' => σ (fixedVar (a i₀.1 c')), fun i => ⟨_, rfl⟩, ?_⟩
    rw [← realize_instW, ← realize_instW, ← Formula.realize_iff]
    refine (fr.realize_iff_of_eventually sc hσ (Q := False) ?_).not.2 not_false
    filter_upwards [hg, hi₀] with j hj hi ω
    rw [Formula.realize_iff, fr.realize_instW_fixed sc, fr.realize_instW_fixed sc, iff_false]
    have e : g j = i₀.1 := by
      have := congrArg Fin.val hi
      simp only at this
      rw [← this, min_eq_left hj.1.le]
    rw [← e]
    exact hj.2

end P0158
