module

public import Formalized.P0046.Conjugates
import Formalized.Common.NTP2
import Mathlib.Basic.Finite.Sigma

/-!
# Forking and dividing over models in NTP₂ theories

Let `T` be an NTP₂ theory, `𝕄` a monster model of `T`, and `M` a small elementary submodel. This
file proves two theorems of A. Chernikov and I. Kaplan, *Forking and dividing in NTP₂ theories*,
J. Symb. Log. 77 (2012), 1–20.

* `FirstOrder.Language.Formula.Forks.divides`: a formula that forks over `M` divides over `M`. See
  Theorem 1.1 in the paper.
* `FirstOrder.Language.ForkIndep.exists_fixes_left`: nonforking over `M` has the *left extension
  property*.

As in the paper, the proofs use sequences that witness the dividing of all formulas. Here they are
the limit sequences of a *strict* ultrafilter.

* `FirstOrder.Language.IsStrictOver`: an ultrafilter on tuples is strict over `M` if it is
  concentrated on tuples from `M`, and the type of a small set `D` over `M` and a tuple that
  realizes the limit over `M ∪ D` does not fork over `M`.
* `FirstOrder.Language.exists_isStrictOver`: every type over `M` is the limit of a strict
  ultrafilter. The main step is `FirstOrder.Language.Formula.Forks.exists_not_realize`: if
  `θ(z; b)` forks over `M`, then for every tuple `d` each formula in the type of `b` over `M` has a
  solution `x` in `M` such that `θ(d; x)` is false. This is where the inconsistent conjugates of
  `Formalized.P0046.Conjugates` are used.
* `FirstOrder.Language.IsStrictOver.not_exists_realize_of_divides`: **Kim's lemma**. If `φ(x; b₀)`
  divides over `M`, then the formulas `φ(x; bᵢ)` are inconsistent for the limit sequences `(bᵢ)` of
  a strict ultrafilter.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal Set Filter

namespace FirstOrder.Language

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type w} [L.Structure 𝕄] {κ : Cardinal.{w}}
  {M : Set 𝕄} {γ : Type u₁}

/-! ### Strict ultrafilters -/

variable (L κ) in
/-- The ultrafilter `𝒰` on tuples is **strict** over the set `M`: almost all tuples lie in `M`, and
if `D` is a small set and `c` realizes the limit type of `𝒰` over `M ∪ D`, then the type of `D` over
`M` and `c` does not fork over `M`. -/
structure IsStrictOver (𝒰 : Ultrafilter (γ → 𝕄)) (M : Set 𝕄) : Prop where
  eventually_mem : ∀ᶠ x : γ → 𝕄 in 𝒰, ∀ i, x i ∈ M
  forkIndep (D : Set 𝕄) (hD : SmallerThan κ D) (c : γ → 𝕄) (hc : L.RealizesLimit 𝒰 (M ∪ D) c) :
    L.ForkIndep M D (range c)

/-- An automorphism over `M` maps a tuple of elements of `M` and members of `a` to the tuple of the
same elements of `M` and the corresponding members of `σ a`. -/
theorem Equiv.Fixes.comp_sumElim_comp {σ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes M) (a : γ → 𝕄) {ι : Type*}
    (g : ι → M ⊕ γ) : σ ∘ Sum.elim (↑) a ∘ g = Sum.elim (↑) (σ ∘ a) ∘ g := by
  rw [← Function.comp_assoc, Sum.comp_elim, hσ.comp_eq fun i : M => i.2]

variable [BigMonster L κ 𝕄] [RegularUncountable κ] [IsModelSet L M] [SmallerThan κ M]

include κ

/-- Let `T` be an NTP₂ theory, let `θ(z; m, b)` be a formula with parameters from the model `M` and
the tuple `b` that forks over `M`, and let `d` be any tuple. Then every formula over `M` that is
true for `b` has a solution `x` in `M` such that `θ(d; m, x)` is false. -/
theorem Formula.Forks.exists_not_realize (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T] {b : γ → 𝕄}
    {n m : ℕ} {θ : L.Formula (Fin n ⊕ Fin m)} {g : Fin m → M ⊕ γ}
    (h : θ.Forks (Sum.elim (↑) b ∘ g) M) (d : Fin n → 𝕄) {χ : L.Formula (γ ⊕ M)}
    (hχ : χ.Realize (Sum.elim b (↑))) :
    ∃ x : γ → 𝕄, (∀ i, x i ∈ M) ∧ χ.Realize (Sum.elim x (↑)) ∧
      ¬ θ.Realize (Sum.elim d (Sum.elim (↑) x ∘ g)) := by
  -- finitely many conjugates `σ j ∘ b` of `b` for which the formulas have no common solution
  obtain ⟨r, c, hc, hinc⟩ := h.exists_conjOver_not_exists_realize hT
  choose σ hσ hσc using hc
  -- an ultrafilter that is concentrated on `M` and has the type of these conjugates as its limit
  obtain ⟨𝒱, h𝒱, hB⟩ := exists_ultrafilter_of_isModelSet L M fun p : Fin r × γ => σ p.1 (b p.2)
  -- the formula that says that there is no common solution
  let ψ : L.Formula ((Fin r × γ) ⊕ M) := ((θ.commonSolution (Fin r)).relabel fun p =>
    Sum.elim Sum.inr (fun i => Sum.inl (p.1, i)) (g p.2)).not
  have hψ (x : Fin r × γ → 𝕄) : ψ.Realize (Sum.elim x (↑)) ↔
      ¬ ∃ a : Fin n → 𝕄, ∀ j, θ.Realize (Sum.elim a (Sum.elim (↑) (fun i => x (j, i)) ∘ g)) := by
    have hx (j : Fin r) : (fun i => (Sum.elim x ((↑) : M → 𝕄) ∘ fun p : Fin r × Fin m =>
        Sum.elim Sum.inr (fun i => Sum.inl (p.1, i)) (g p.2)) (j, i)) =
          Sum.elim (↑) (fun i => x (j, i)) ∘ g := by
      funext i
      simp only [Function.comp_apply]
      rcases g i with y | y <;> rfl
    simp only [ψ, Formula.realize_not, Formula.realize_relabel, Formula.realize_commonSolution, hx]
  have h₁ : ∀ᶠ x : Fin r × γ → 𝕄 in 𝒱, ψ.Realize (Sum.elim x (↑)) := by
    refine (hB.realize_iff ψ fun i => i.2).1 ((hψ _).2 ?_)
    rintro ⟨a, ha⟩
    refine hinc ⟨a, fun j => ?_⟩
    rw [← hσc j, (hσ j).comp_sumElim_comp]
    exact ha j
  have h₂ (j : Fin r) : ∀ᶠ x : Fin r × γ → 𝕄 in 𝒱, χ.Realize (Sum.elim (x ∘ (j, ·)) (↑)) := by
    refine ((hB.comp (j, ·)).realize_iff χ fun i => i.2).1 ?_
    exact (ConjOver.realize_iff ⟨σ j, hσ j, rfl⟩ χ fun i => i.2).1 hχ
  -- a tuple in `M` with these properties
  obtain ⟨x, hxM, hxψ, hxχ⟩ := (h𝒱.and (h₁.and (eventually_all.2 h₂))).exists
  by_contra! H
  exact (hψ x).1 hxψ ⟨d, fun j => H (x ∘ (j, ·)) (fun i => hxM _) (hxχ j)⟩

/-- The statement of `Formula.Forks.exists_not_realize` for finitely many formulas that fork over
`M`. -/
theorem exists_forall_not_realize_of_forks (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T] {b : γ → 𝕄}
    {R : Type*} [Finite R] {N K : R → ℕ} (θ : ∀ l, L.Formula (Fin (N l) ⊕ Fin (K l)))
    (d : ∀ l, Fin (N l) → 𝕄) (g : ∀ l, Fin (K l) → M ⊕ γ)
    (h : ∀ l, (θ l).Forks (Sum.elim (↑) b ∘ g l) M) {χ : L.Formula (γ ⊕ M)}
    (hχ : χ.Realize (Sum.elim b (↑))) :
    ∃ x : γ → 𝕄, (∀ i, x i ∈ M) ∧ χ.Realize (Sum.elim x (↑)) ∧
      ∀ l, ¬ (θ l).Realize (Sum.elim (d l) (Sum.elim (↑) x ∘ g l)) := by
  -- the disjunction of the formulas, in disjoint variables
  obtain ⟨n, ⟨e₁⟩⟩ := Finite.exists_equiv_fin (Σ l, Fin (N l))
  obtain ⟨m, ⟨e₂⟩⟩ := Finite.exists_equiv_fin (Σ l, Fin (K l))
  let Θ : L.Formula (Fin n ⊕ Fin m) :=
    Formula.iSup fun l => (θ l).relabel (Sum.map (fun i => e₁ ⟨l, i⟩) fun i => e₂ ⟨l, i⟩)
  have hΘ (a : Fin n → 𝕄) (b : Fin m → 𝕄) : Θ.Realize (Sum.elim a b) ↔
      ∃ l, (θ l).Realize (Sum.elim (fun i => a (e₁ ⟨l, i⟩)) fun i => b (e₂ ⟨l, i⟩)) := by
    simp only [Θ, Formula.realize_iSup, Formula.realize_relabel, Sum.elim_comp_map]
    rfl
  let g' := (fun p : Σ l, Fin (K l) => g p.1 p.2) ∘ e₂.symm
  have hg' (x : γ → 𝕄) (l : R) : (fun i => (Sum.elim ((↑) : M → 𝕄) x ∘ g') (e₂ ⟨l, i⟩)) =
      Sum.elim (↑) x ∘ g l := funext fun i => congrArg
    (fun p : Σ l, Fin (K l) => Sum.elim ((↑) : M → 𝕄) x (g p.1 p.2)) (e₂.symm_apply_apply ⟨l, i⟩)
  let d' := (fun p : Σ l, Fin (N l) => d p.1 p.2) ∘ e₁.symm
  have hd' (l : R) : (fun i => d' (e₁ ⟨l, i⟩)) = d l := funext fun i =>
    congrArg (fun p : Σ l, Fin (N l) => d p.1 p.2) (e₁.symm_apply_apply ⟨l, i⟩)
  have hf : Θ.Forks (Sum.elim (↑) b ∘ g') M := (forkSmall_isIdealAt M).of_finite Θ _ θ
    (fun l i => e₁ ⟨l, i⟩) (fun l => Sum.elim ((↑) : M → 𝕄) b ∘ g l) h fun a ha => by
      obtain ⟨l, hl⟩ := (hΘ _ _).1 ha
      rw [hg'] at hl
      exact ⟨l, hl⟩
  obtain ⟨x, hx, hxχ, hxΘ⟩ := hf.exists_not_realize hT d' hχ
  exact ⟨x, hx, hxχ, fun l hl => hxΘ ((hΘ _ _).2 ⟨l, by rwa [hg', hd']⟩)⟩

variable [SmallerThan κ γ]

/-- **Strict ultrafilters exist.** Let `T` be an NTP₂ theory. The type of every small tuple `b` over
the model `M` is the limit of an ultrafilter that is strict over `M`. -/
theorem exists_isStrictOver (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T] (b : γ → 𝕄) :
    ∃ 𝒰 : Ultrafilter (γ → 𝕄), IsStrictOver L κ 𝒰 M ∧ L.RealizesLimit 𝒰 M b := by
  -- the sets that must belong to the ultrafilter: if `θ(z; m, b)` forks over `M`, then `θ(d; m, x)`
  -- must be false for almost all `x`
  let 𝒢 : Set (Set (γ → 𝕄)) := {S | ∃ (n m : ℕ) (θ : L.Formula (Fin n ⊕ Fin m)) (d : Fin n → 𝕄)
    (g : Fin m → M ⊕ γ), θ.Forks (Sum.elim (↑) b ∘ g) M ∧
      {x | ¬ θ.Realize (Sum.elim d (Sum.elim (↑) x ∘ g))} = S}
  obtain ⟨𝒰, h𝒰, hb⟩ := exists_ultrafilter_realizesLimit (L := L) (B := M) (a := b)
    (𝓕 := generate 𝒢 ⊓ 𝓟 {x | ∀ i, x i ∈ M}) fun χ hχ H => by
      rw [eventually_inf_principal] at H
      obtain ⟨t, ht, hfin, hsub⟩ := mem_generate_iff.1 H
      have : Finite t := hfin
      choose N K θ d g hθ hS using fun S : t => ht S.2
      obtain ⟨x, hx, hxχ, hxθ⟩ := exists_forall_not_realize_of_forks hT θ d g hθ hχ
      exact hsub (mem_sInter.2 fun S hSt => (hS ⟨S, hSt⟩).subset (hxθ ⟨S, hSt⟩)) hx hxχ
  refine ⟨𝒰, ⟨h𝒰 (mem_inf_of_right (mem_principal_self _)), ?_⟩, hb⟩
  rintro D hD c hc n m φ a e ha he hφ hfork
  obtain ⟨g, rfl⟩ := exists_sumElim_comp_eq he
  -- the formula forks also for `b`, because `b` and `c` are conjugate over `M`
  obtain ⟨σ, hσ, rfl⟩ := (hc.mono subset_union_left).conjOver hb
  have hfork' : φ.Forks (Sum.elim (↑) (σ ∘ c) ∘ g) M := by
    have := hfork.equiv σ
    rwa [hσ.image_eq, hσ.comp_sumElim_comp] at this
  have hmem : ∀ᶠ x in 𝒰, ¬ φ.Realize (Sum.elim a (Sum.elim (↑) x ∘ g)) :=
    h𝒰 (mem_inf_of_left (mem_generate_of_mem ⟨n, m, φ, a, g, hfork', rfl⟩))
  -- but the formula `φ(a; m, x)` is true for `x = c`
  let φ' : L.Formula (γ ⊕ (Fin n ⊕ M)) := φ.relabel
    (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim (Sum.inr ∘ Sum.inr) Sum.inl ∘ g))
  have hφ' (x : γ → 𝕄) : φ'.Realize (Sum.elim x (Sum.elim a (↑))) ↔
      φ.Realize (Sum.elim a (Sum.elim (↑) x ∘ g)) := by
    rw [Formula.realize_relabel, Sum.comp_elim]
    refine iff_of_eq (congrArg φ.Realize (congrArg₂ _ rfl (funext fun i => ?_)))
    simp only [Function.comp_apply]
    rcases g i with y | y <;> rfl
  have hφc := (hc.realize_iff φ' (b := Sum.elim a (↑)) (by
    rintro (i | i)
    exacts [.inr (ha i), .inl i.2])).1 ((hφ' c).2 hφ)
  obtain ⟨x, hx, hx'⟩ := (hφc.and hmem).exists
  exact hx' ((hφ' x).1 hx)

omit [IsModelSet L M] in
/-- **Kim's lemma for strict ultrafilters.** Let `T` be an NTP₂ theory, let `(bᵢ)` be a limit
sequence over the small set `M` of an ultrafilter that is strict over `M`, and let `φ(x; m, b₀)` be
a formula with parameters from `M` and `b₀` that divides over `M`. Then the formulas `φ(x; m, bᵢ)`
have no common solution. -/
theorem IsStrictOver.not_exists_realize_of_divides (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T]
    {𝒰 : Ultrafilter (γ → 𝕄)} (h𝒰 : IsStrictOver L κ 𝒰 M) {b : ℕ → γ → 𝕄}
    (hb : L.IsLimitSeq 𝒰 M b) {n m : ℕ} {φ : L.Formula (Fin n ⊕ Fin m)} {f : Fin m → M ⊕ γ}
    (h : φ.Divides (Sum.elim (↑) (b 0) ∘ f) M) :
    ¬ ∃ a : Fin n → 𝕄, ∀ i, φ.Realize (Sum.elim a (Sum.elim (↑) (b i) ∘ f)) := by
  -- an indiscernible sequence `I` that starts with the parameters of `φ` for `b 0`
  obtain ⟨I, hI, hI₀, hIφ⟩ := divides_iff_exists_isIndiscernibleSeq.1 h
  obtain ⟨k, hk⟩ := hI.exists_card hIφ
  -- we choose new members `c` of the limit sequence together with conjugates `J` of `I` that start
  -- with the parameters for `c` and are indiscernible over the choices before
  obtain ⟨z, hz⟩ := exists_seq_of_forall_smallerThan (κ := κ) (Z := (γ → 𝕄) × (ℕ → Fin m → 𝕄))
    (fun z => range z.1 ∪ entries z.2 univ) (fun z => inferInstance)
    (Q := fun _ D z => L.RealizesLimit 𝒰 (M ∪ D) z.1 ∧ z.2 0 = Sum.elim (↑) z.1 ∘ f ∧
      L.IsIndiscernibleSeq (M ∪ D) z.2 ∧ ∀ s : Finset ℕ, s.card = k →
        ¬ ∃ a : Fin n → 𝕄, ∀ i ∈ s, φ.Realize (Sum.elim a (z.2 i))) fun _ D hD => by
      obtain ⟨c, hc⟩ := exists_realizesLimit L 𝒰 (M ∪ D)
      obtain ⟨σ, hσ, hσc⟩ := ((hb 0).mono subset_union_left).conjOver (hc.mono subset_union_left)
      have h₀ : σ ∘ I 0 = Sum.elim (↑) c ∘ f := by rw [hI₀, hσ.comp_sumElim_comp, hσc]
      -- `D` is independent from `c` over `M`, because `𝒰` is strict
      obtain ⟨τ, hτ, hτI⟩ := ForkIndep.exists_fixes_isIndiscernibleSeq (b := fun i => σ ∘ I i)
        ((h𝒰.forkIndep D hD c hc).mono Subset.rfl (by
          rw [h₀, range_subset_iff]
          intro i
          simp only [Function.comp_apply]
          rcases f i with y | y
          exacts [.inl y.2, .inr (mem_range_self y)]))
        (by simpa only [hσ.image_eq] using hI.image σ)
      refine ⟨(c, fun i => τ ∘ σ ∘ I i), hc, ?_, hτI, ?_⟩
      · exact (hτ.comp_eq fun i => .inr (mem_range_self i)).trans h₀
      · rintro s hs ⟨a, ha⟩
        exact hk s hs ⟨(τ.comp σ).symm ∘ a, fun i hi =>
          ((τ.comp σ).realize_sumElim_symm a _).2 (ha i hi)⟩
  let D (j : ℕ) : Set 𝕄 := ⋃ i ∈ Iio j, (range (z i).1 ∪ entries (z i).2 univ)
  have hD (j : ℕ) : SmallerThan κ (D j) := by
    simp only [D]
    rw [biUnion_eq_iUnion]
    infer_instance
  have hsub {i j : ℕ} (hij : i < j) : range (z i).1 ∪ entries (z i).2 univ ⊆ D j :=
    subset_biUnion_of_mem (u := fun i => range (z i).1 ∪ entries (z i).2 univ) hij
  -- the first members form a limit sequence, which is conjugate to `b` over `M`
  have hlim : L.IsLimitSeq 𝒰 M fun j => (z j).1 := fun j => (hz j).1.mono
    (union_subset_union_right _ fun x ⟨i, hi, l, hl⟩ => hsub hi (.inl ⟨l, hl⟩))
  obtain ⟨σ, hσ, hσz⟩ := conjOver_prod_iff.1 (hb.conjOver hlim h𝒰.eventually_mem)
  -- the sequences `J` are the rows of a system of rows
  obtain ⟨N, hN⟩ := hT.exists_forall_isRowSystem (κ := κ) (𝕄 := 𝕄) φ k
  rintro ⟨a, ha⟩
  refine hN M inferInstance (fun j => (z j).2) D ⟨hD, fun i j hij t => ?_,
    fun j t => (hz j).2.2.1.conjOver 0 t, fun j => ?_⟩ (fun j => (hz j).2.2.2)
    ⟨σ ∘ a, fun j _ => ?_⟩
  · exact (range_subset_entries (mem_univ t)).trans (subset_union_right.trans (hsub hij))
  · refine ((hz j).1.coheirIndep h𝒰.eventually_mem).union_base_left.mono_left ?_
    rw [(hz j).2.1, range_subset_iff]
    exact fun i => sumElim_comp_mem f i
  · rw [(hz j).2.1, ← hσz j, ← hσ.comp_sumElim_comp, ← σ.realize_sumElim_symm,
      Equiv.symm_comp_comp]
    exact ha j

/-! ### Forking and dividing -/

/-- **Forking is dividing** over models of NTP₂ theories. See A. Chernikov and I. Kaplan, *Forking
and dividing in NTP₂ theories*, J. Symb. Log. 77 (2012), 1–20, Theorem 1.1. -/
theorem Formula.Forks.divides (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T] {n m : ℕ}
    {φ : L.Formula (Fin n ⊕ Fin m)} {b : Fin m → 𝕄} (h : φ.Forks b M) : φ.Divides b M := by
  obtain ⟨r, K, ψ, d, hd, hφ⟩ := forks_iff_exists_divides.1 h
  -- a limit sequence of a strict ultrafilter that starts with the tuple of all parameters
  obtain ⟨𝒰, h𝒰, he⟩ := exists_isStrictOver (M := M) hT
    (Sum.elim b fun p : Σ l, Fin (K l) => d p.1 p.2)
  obtain ⟨c, hc, hc₀⟩ := exists_isLimitSeq L 𝒰 M he
  have hci := hc.isIndiscernibleSeq h𝒰.eventually_mem
  refine divides_iff_exists_isIndiscernibleSeq.2 ⟨fun i => c i ∘ Sum.inl, hci.comp_right Sum.inl,
    by simp only [hc₀, Sum.elim_comp_inl], ?_⟩
  -- a common solution `a` satisfies one of the dividing formulas for infinitely many members
  rintro ⟨a, ha⟩
  have h₁ (i : ℕ) : ∃ l, (ψ l).Realize (Sum.elim a fun x => c i (.inr ⟨l, x⟩)) := by
    obtain ⟨σ, -, hσ⟩ := hci.conjOver 0 i
    have hai : φ.Realize (Sum.elim a (c i ∘ Sum.inl)) := ha i
    rw [← hσ, hc₀] at hai
    obtain ⟨l, hl⟩ := hφ (σ.symm ∘ a) ((σ.realize_sumElim_symm a b).2 hai)
    refine ⟨l, ?_⟩
    rw [← hσ, hc₀]
    exact (σ.realize_sumElim_symm a _).1 hl
  have h₂ : ∃ l, ∃ᶠ i in atTop, (ψ l).Realize (Sum.elim a fun x => c i (.inr ⟨l, x⟩)) := by
    by_contra H
    simp only [not_exists, not_frequently] at H
    obtain ⟨i, hi⟩ := (eventually_all.2 H).exists
    obtain ⟨l, hl⟩ := h₁ i
    exact hi l hl
  obtain ⟨l, hl⟩ := h₂
  obtain ⟨g, hg, hgl⟩ := extraction_of_frequently_atTop hl
  -- this contradicts Kim's lemma
  refine h𝒰.not_exists_realize_of_divides hT (hc.comp_strictMono hg) (φ := ψ l)
    (f := fun x => .inr (.inr ⟨l, x⟩)) ?_ ⟨a, hgl⟩
  obtain ⟨σ, hσ, hσc⟩ := hci.conjOver 0 (g 0)
  have := (hd l).equiv σ
  rw [hσ.image_eq] at this
  convert this using 1
  rw [← hσc, hc₀]
  rfl

/-- **Left extension** for nonforking over a model `M` of an NTP₂ theory. If the type of `A` over
`M ∪ B` does not fork over `M`, then every small set `C` has a conjugate `C'` over `M ∪ A` such that
the type of `A ∪ C'` over `M ∪ B` does not fork over `M`. -/
theorem ForkIndep.exists_fixes_left (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T] {A B : Set 𝕄}
    [SmallerThan κ A] [SmallerThan κ B] (h : L.ForkIndep M A B) (C : Set 𝕄) [SmallerThan κ C] :
    ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes (M ∪ A) ∧ L.ForkIndep M (A ∪ σ '' C) B := by
  -- a limit sequence of a strict ultrafilter that starts with `B` and is indiscernible over `M ∪ A`
  obtain ⟨𝒰, h𝒰, hB⟩ := exists_isStrictOver (M := M) hT ((↑) : B → 𝕄)
  obtain ⟨b, hb, hb₀⟩ := exists_isLimitSeq L 𝒰 M hB
  obtain ⟨ρ, hρ, hρb⟩ := ForkIndep.exists_fixes_isIndiscernibleSeq (b := b)
    (by rwa [hb₀, Subtype.range_coe]) (hb.isIndiscernibleSeq h𝒰.eventually_mem)
  have hlim : L.IsLimitSeq 𝒰 M fun i => ρ ∘ b i :=
    hb.image_of_fixes h𝒰.eventually_mem (hρ.mono subset_union_left)
  have hρ₀ : ρ ∘ b 0 = (↑) := (hρ.comp_eq fun i => .inr (mem_range_self i)).trans hb₀
  -- a conjugate of the sequence over `M ∪ A` that is indiscernible also over `C`
  obtain ⟨c, hc⟩ := exists_isExtraction L (fun i => ρ ∘ b i) (M ∪ A ∪ C)
  obtain ⟨τ, hτ, hτc⟩ := hc.exists_fixes hρb subset_union_left
  refine ⟨τ.symm, hτ.symm, ?_⟩
  have hi : L.IsIndiscernibleSeq (M ∪ A ∪ τ.symm '' C) fun i => ρ ∘ b i := by
    have := hc.isIndiscernibleSeq.image τ.symm
    simpa only [← hτc, Equiv.symm_comp_comp, image_union (f := τ.symm) (s := M ∪ A),
      hτ.symm.image_eq] using this
  -- a formula that forks over `M` is not true for a tuple `d` from `A` and the conjugate of `C`
  rintro n m φ d e hd he hφ hfork
  obtain ⟨f, rfl⟩ := exists_sumElim_comp_eq (b := ((↑) : B → 𝕄)) (by rwa [Subtype.range_coe])
  refine h𝒰.not_exists_realize_of_divides hT hlim (φ := φ) (f := f) ?_ ⟨d, fun i => ?_⟩
  · rw [hρ₀]
    exact Formula.Forks.divides hT hfork
  · obtain ⟨θ, hθ, hθb⟩ := hi.conjOver 0 i
    have hθd : θ ∘ d = d := hθ.comp_eq fun i => (hd i).elim (fun h => .inl (.inr h)) .inr
    rw [← hθb, ← (hθ.mono (subset_union_left.trans subset_union_left)).comp_sumElim_comp,
      ← θ.realize_sumElim_symm, ← hθd, Equiv.symm_comp_comp, hρ₀]
    exact hφ

end FirstOrder.Language
