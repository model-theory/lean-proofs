module

public import Formalized.P0158.Lines

/-!
# A witness of dependence that realizes the type

Let `p` be a partial type of dp-rank at most one in a theory without the independence property.
Let `M ⊆ N` be small models, let `P` be a global type that is generically stable over `M` and
whose realizations over `M` satisfy `p`, and let `u` realize `P` over `M` but not over `N`.

`P0158.exists_formula_of_not_realizes`: there are a formula `D(w; v, z)` and a tuple `d` in `M`
such that no formula `D(w; c, d)` belongs to `P`, and such that for every finite part `p₀` of `p`
some realization `c` of `p₀` in `N` satisfies `D(u; c, d)`.

So `u` depends on a single tuple of `N` of the same length that realizes any given finite part
of `p`. The proof takes a Morley sequence `u = u₀, u₁, …` over `N` of a global type that is
finitely satisfiable in `N`. If `u₀` and `u₁` are dependent over `M`, then `u₁` can be replaced by
a tuple in `N`. Otherwise the sequence contradicts `P0158.not_exists_line`.
-/

@[expose] public section

universe u v

open Cardinal FirstOrder FirstOrder.Language

namespace P0158

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type (max u v)} [L.Structure 𝕄] [Nonempty 𝕄]
  [𝕄 ⊨ T] {κ : Cardinal.{max u v}} {l : ℕ} {p : Set (L.Formula (Fin l))}

/-- **A witness of dependence that realizes the type.** If `u` realizes a generically stable type
`P` over the model `M` but not over the model `N ⊇ M`, then `u` is related by a formula `D` over
`M`, no instance of which belongs to `P`, to realizations in `N` of every finite part of `p`. -/
theorem exists_formula_of_not_realizes (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄)
    (h : T.DpRankLE p 1) {M N : Set 𝕄} [IsModelSet L M] [hNm : IsModelSet L N] (hMN : M ⊆ N)
    (hN : #N < κ) {P : L.GlobalType 𝕄 (Fin l)} (hP : P.IsGenericallyStableOver M)
    (hNIP : ∀ (γ : Type) [Finite γ] (θ : L.Formula (γ ⊕ Fin l)),
      ∃ n, ¬ θ.HasIndependencePropertyAt 𝕄 n)
    (hpP : ∀ c : Fin l → 𝕄, P.Realizes M c → ∀ χ ∈ p, χ.Realize c) {u : Fin l → 𝕄}
    (hu : P.Realizes M u) (huN : ¬ P.Realizes N u) :
    ∃ (δ : Type) (_ : Finite δ) (D : L.Formula (Fin l ⊕ (Fin l ⊕ δ))) (d : δ → 𝕄),
      (∀ i, d i ∈ M) ∧ (∀ c : Fin l → 𝕄, ¬ P.Contains D (Sum.elim c d)) ∧
      ∀ p₀ : Finset (L.Formula (Fin l)), ↑p₀ ⊆ p → ∃ c : Fin l → 𝕄, (∀ i, c i ∈ N) ∧
        (∀ χ ∈ p₀, χ.Realize c) ∧ D.Realize (Sum.elim u (Sum.elim c d)) := by
  classical
  have hM : #M < κ := (mk_le_mk_of_subset hMN).trans_lt hN
  obtain ⟨S, rfl⟩ := hNm.exists_eq
  -- a global type that is finitely satisfiable in `N` and a Morley sequence that begins with `u`
  obtain ⟨q, hqfs, hq⟩ : ∃ q : L.GlobalType 𝕄 (Fin l),
      q.IsFinitelySatisfiableIn (S : Set 𝕄) ∧ q.Realizes (S : Set 𝕄) u := by
    obtain ⟨ι, 𝒰, a₀, ha₀, hq⟩ := GlobalType.exists_limit_realizes S u
    exact ⟨_, GlobalType.isFinitelySatisfiableIn_limit ha₀, hq⟩
  obtain ⟨sq, hsq, hsq0⟩ := GlobalType.exists_isMorleySequence_zero h𝕄 hκ hN hq
  have hsqI : L.IsIndiscernibleSeq (S : Set 𝕄) sq := hqfs.isInvariant.isIndiscernibleSeq_over hsq
  have hsame : ∀ i, L.SameTypeOver (S : Set 𝕄) (sq 0) (sq i) := by
    intro i
    have := hsqI.sameTypeOver (e := fun _ : Unit => 0) (e' := fun _ : Unit => i) (by simp)
    exact sameTypeOver_comp this fun k : Fin l => ((), k)
  have hsM : ∀ i, P.Realizes M (sq i) := fun i =>
    realizes_of_sameTypeOver (hsq0.symm ▸ hu) ((hsame i).mono hMN)
  -- a formula over `N` that belongs to `P` and is false for all members
  obtain ⟨φ, hφP, hφu⟩ : ∃ φ : L.Formula (Fin l ⊕ (S : Set 𝕄)),
      P.Contains φ (fun c => (c : 𝕄)) ∧ ¬ φ.Realize (Sum.elim u fun c => (c : 𝕄)) := by
    by_contra hcon
    refine huN fun φ hφ => ?_
    by_contra hne
    exact hcon ⟨φ, hφ, hne⟩
  obtain ⟨n, χ, c, hc, hχ⟩ := exists_formula_fin φ
  have hχP : P.Contains χ c := (GlobalType.contains_congr hχ).2 hφP
  have hχs : ∀ i, ¬ χ.Realize (Sum.elim (sq i) c) := by
    intro i hR
    have h0 : χ.Realize (Sum.elim (sq 0) c) := ((hsame i).realize_iff χ c hc).2 hR
    rw [hsq0, hχ] at h0
    exact hφu h0
  by_cases hdep : P.Realizes (M ∪ Set.range (sq 1)) (sq 0)
  · exfalso
    have hmor2 : P.IsIndepOn M sq {i | i < 2} := by
      have h1 : P.IsIndepOn M sq {1} := by
        intro i hi F hF hiF
        rw [Set.mem_singleton_iff] at hi
        subst hi
        refine (hsM 1).mono ?_
        rintro x (hx | ⟨j, hj, -⟩)
        · exact hx
        · exact absurd ((Set.mem_singleton_iff.1 (hF hj)) ▸ hj) hiF
      refine (h1.insert_of_realizes hP (i := 0) (hdep.mono ?_) (by simp)).mono_set ?_
      · rw [entries_singleton]
      · intro i hi
        have hi' : i < 2 := hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
    have hex : ∃ n, ¬ P.IsIndepOn M sq {i | i < n} := by
      by_contra hall
      push Not at hall
      have hmorley : P.IsMorleySequence M sq := by
        intro i
        refine ((hall (i + 1)).realizes_entries (i := i) (Nat.lt_succ_self i) (X := {j | j < i})
          (fun j hj => Nat.lt_succ_of_lt hj) (lt_irrefl i)).mono ?_
        rintro x (hx | ⟨j, hj, k, rfl⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨j, hj, k, rfl⟩
      obtain ⟨i, hi⟩ := ((hP.contains_iff_eventually h𝕄 hκ hM hNIP hmorley χ c).1 hχP).exists
      exact hχs i hi
    have ht : ¬ P.IsIndepOn M sq {i | i < Nat.find hex} := Nat.find_spec hex
    have ht3 : 3 ≤ Nat.find hex := by
      by_contra hlt
      exact ht (hmor2.mono_set fun i hi => by
        have hi' : i < Nat.find hex := hi
        exact (by omega : i < 2))
    obtain ⟨s, hs⟩ : ∃ s, Nat.find hex = s + 3 := ⟨Nat.find hex - 3, by omega⟩
    have hmor : P.IsIndepOn M sq {i | i < s + 2} :=
      not_not.1 (Nat.find_min hex (show s + 2 < Nat.find hex by omega))
    have hnr : ¬ P.Realizes (M ∪ entries sq {i | i < s + 2}) (sq (s + 2)) := by
      intro hr
      refine ht ((hmor.insert_of_realizes hP hr (fun hz => lt_irrefl (s + 2) hz)).mono_set ?_)
      intro i hi
      have hi' : i < Nat.find hex := hi
      rcases (by omega : i = s + 2 ∨ i < s + 2) with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr h'
    obtain ⟨δ, hδ, ρ, m, hm, hρP, hρ⟩ : ∃ (δ : Type) (_ : Finite δ)
        (ρ : L.Formula (Fin l ⊕ (Fin (s + 2) × Fin l ⊕ δ))) (m : δ → 𝕄), (∀ i, m i ∈ M) ∧
        P.Contains ρ (Sum.elim (fun x : Fin (s + 2) × Fin l => sq x.1 x.2) m) ∧
        ¬ ρ.Realize (Sum.elim (sq (s + 2))
          (Sum.elim (fun x : Fin (s + 2) × Fin l => sq x.1 x.2) m)) := by
      by_contra hcon
      refine hnr ((GlobalType.realizes_union_range_of_forall (A := M)
        (b := fun x : Fin (s + 2) × Fin l => sq x.1 x.2) fun δ _ θ d hd hθ => ?_).mono ?_)
      · by_contra hne
        exact hcon ⟨δ, inferInstance, θ, d, hd, hθ, hne⟩
      · rintro x (hx | ⟨j, hj, k, rfl⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨(⟨j, hj⟩, k), rfl⟩
    exact not_exists_line hκ h𝕄 h hM hP hNIP hpP (hsqI.mono hMN) hmor ρ hm hρP hρ
  · -- `sq 0` and `sq 1` are dependent: a formula shows it, and `sq 1` can be replaced by a tuple
    -- in `N`
    obtain ⟨δ, hδ, θ, d, hd, hθP, hθ⟩ : ∃ (δ : Type) (_ : Finite δ)
        (θ : L.Formula (Fin l ⊕ (Fin l ⊕ δ))) (d : δ → 𝕄), (∀ i, d i ∈ M) ∧
        P.Contains θ (Sum.elim (sq 1) d) ∧
        ¬ θ.Realize (Sum.elim (sq 0) (Sum.elim (sq 1) d)) := by
      by_contra hcon
      refine hdep (GlobalType.realizes_union_range_of_forall fun δ _ θ d hd hθ => ?_)
      by_contra hne
      exact hcon ⟨δ, inferInstance, θ, d, hd, hθ, hne⟩
    obtain ⟨m', ψ, e', he', hψ⟩ := hP.1.exists_formula θ
    let D : L.Formula (Fin l ⊕ (Fin l ⊕ (δ ⊕ Fin m'))) :=
      (θ.relabel (Sum.elim .inl (Sum.elim (fun x => .inr (.inl x))
        fun z => .inr (.inr (.inl z))))).not ⊓
      ψ.relabel (Sum.elim (Sum.elim (fun x => .inr (.inl x)) fun z => .inr (.inr (.inl z)))
        fun z => .inr (.inr (.inr z)))
    have hD : ∀ x c : Fin l → 𝕄, D.Realize (Sum.elim x (Sum.elim c (Sum.elim d e'))) ↔
        ¬ θ.Realize (Sum.elim x (Sum.elim c d)) ∧ ψ.Realize (Sum.elim (Sum.elim c d) e') := by
      intro x c
      simp only [D, Formula.realize_inf, Formula.realize_not, Formula.realize_relabel]
      refine and_congr (not_congr (iff_of_eq (congrArg _ ?_))) (iff_of_eq (congrArg _ ?_))
      · funext z
        rcases z with z | z | z <;> rfl
      · funext z
        rcases z with (z | z) | z <;> rfl
    refine ⟨δ ⊕ Fin m', inferInstance, D, Sum.elim d e', ?_, ?_, ?_⟩
    · rintro (i | i)
      · exact hd i
      · exact he' i
    · intro c hDc
      have h1 : ψ.Realize (Sum.elim (Sum.elim c d) e') := by
        by_contra hne
        have := GlobalType.contains_of_and hDc hDc (χ := D.not)
          (e := Sum.elim c (Sum.elim d e')) fun x hx _ => absurd ((hD x c).1 hx).2 hne
        exact (GlobalType.contains_not.1 this) hDc
      have h2 : P.Contains θ (Sum.elim c d) := (hψ _).2 h1
      have h3 := GlobalType.contains_of_and hDc h2 (χ := θ.not) (e := Sum.elim c d)
        fun x hx hx' => absurd hx' ((hD x c).1 hx).1
      exact (GlobalType.contains_not.1 h3) h2
    · intro p₀ hp₀
      let ξ : L.Formula (Fin l ⊕ (Fin l ⊕ (δ ⊕ Fin m'))) :=
        (Formula.iInf fun χ' : p₀ => (χ' : L.Formula (Fin l)).relabel Sum.inl) ⊓
        D.relabel (Sum.elim (fun x => .inr (.inl x)) (Sum.elim .inl fun z => .inr (.inr z)))
      have hξ : ∀ v x : Fin l → 𝕄, ξ.Realize (Sum.elim v (Sum.elim x (Sum.elim d e'))) ↔
          (∀ χ' ∈ p₀, χ'.Realize v) ∧ D.Realize (Sum.elim x (Sum.elim v (Sum.elim d e'))) := by
        intro v x
        simp only [ξ, Formula.realize_inf, Formula.realize_iInf, Formula.realize_relabel,
          Sum.elim_comp_inl, Subtype.forall]
        refine and_congr Iff.rfl (iff_of_eq (congrArg _ ?_))
        funext z
        rcases z with z | z | z <;> rfl
      have h1 : ξ.Realize (Sum.elim (sq 1) (Sum.elim (sq 0) (Sum.elim d e'))) :=
        (hξ _ _).2 ⟨fun χ' hχ' => hpP _ (hsM 1) χ' (hp₀ hχ'),
          (hD _ _).2 ⟨hθ, (hψ _).1 hθP⟩⟩
      have hq1 : q.Realizes ((S : Set 𝕄) ∪ Set.range (sq 0)) (sq 1) := by
        refine (hsq 1).mono ?_
        rintro x (hx | ⟨k, rfl⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨0, Nat.zero_lt_one, k, rfl⟩
      have hq2 : q.Contains ξ (Sum.elim (sq 0) (Sum.elim d e')) :=
        (hq1.realize_iff ξ _ (by
          rintro (i | i | i)
          · exact Or.inr ⟨i, rfl⟩
          · exact Or.inl (hMN (hd i))
          · exact Or.inl (hMN (he' i)))).2 h1
      obtain ⟨c, hc, hcξ⟩ := hqfs.exists_realize hq2
      obtain ⟨h3, h4⟩ := (hξ _ _).1 hcξ
      exact ⟨c, hc, h3, hsq0 ▸ h4⟩

end P0158
