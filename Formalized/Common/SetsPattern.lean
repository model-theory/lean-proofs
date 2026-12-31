module

public import Formalized.Common.IndiscernibleRows
import Formalized.Common.FiniteArrays
import Formalized.Common.IndiscernibleLimits

/-!
# Patterns with a parameter for every set of indices

Let `φ(x; y)` be a formula and `k` a number. We consider tuples `a₀, …, aᵣ₋₁` and, for every set `K`
of indices, a tuple `b K` such that `φ(aⱼ; b K)` is true for all `j ∈ K`, and the formula
`φ(x; b K)` `k`-divides over the tuples `aⱼ` with `j ∉ K`. In a theory with NTP₂ the size `r` of
such patterns is bounded. This is a finite form of Corollary 4.7 in I. Kaplan and P. Simon, *Some
NIP-like phenomena in NTP₂*, Münster Lectures in Mathematics 5, EMS Press, 2026, 171–191
(arXiv:1707.05087v2). They assume in addition that the theory is `ω`-resilient. The proof follows
their proofs of Theorem 4.4 and Corollary 4.6.

For the proof, suppose that there are patterns of all sizes. By compactness there are an
indiscernible family of tuples `d (i, z)`, indexed by the lexicographic product of `ℕ` and `ℤ`, and
a tuple `b` such that `φ(d (i, 0); b)` is true for all `i`, and `φ(x; b)` `k`-divides over all
`d (i, z)` with `z ≠ 0`. For every `z ∈ ℤ` the tuples `d (i, z)`, for `i ∈ ℕ`, form a column. The
sequence of the columns is indiscernible, and we apply the theorem on many rows to it. So there are
a number `q` and, for every number `N`, tuples `b' z`, for `z < N`, such that `φ(d (i, z); b' z)` is
true for all `i` and `z`, and no `q` of the formulas `φ(x; b' z)` have a common solution.

Now consider arrays with `N` rows and `N` columns. We assign a number `i(η)` to every path `η`
through such an array, and different numbers to different paths. As the family `d` is indiscernible,
for every row `r` there is an automorphism that maps `d (i(η), η r)` to `d (i(η), 0)` for all paths
`η`. The images of the tuples `b' z` under this automorphism form the row `r` of our array. Then no
`q` formulas in one row have a common solution, and `d (i(η), 0)` is a common solution of the
formulas on the path `η`. For large `N` this is a contradiction to NTP₂.

* `FirstOrder.Language.IsSetsPattern`: the patterns.
* `FirstOrder.Language.IsIndiscernibleSeq.columns`: the columns of an indiscernible family that is
  indexed by a lexicographic product form an indiscernible sequence.
* `FirstOrder.Language.Formula.DividesWith.exists_isIndiscernibleSeq_sumElim`: if `φ(x; b)`
  `k`-divides over `C`, then an additional tuple `c` can be put into the sequence that shows this.
* `FirstOrder.Language.exists_isIndiscernibleSeq_of_isSetsPattern`: from patterns of all finite
  sizes we get infinite indiscernible patterns.
* `FirstOrder.Language.Theory.IsNTP2.exists_forall_not_isSetsPattern`: **the bound**.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type w} [L.Structure 𝕄] {κ : Cardinal.{w}}
  {n m : ℕ} {φ : L.Formula (Fin n ⊕ Fin m)} {k : ℕ}

variable (φ k) in
/-- The tuples `a j`, for `j < r`, and `b K`, for all sets `K` of indices, are a **pattern** for the
formula `φ(x; y)` and the number `k`: the formula `φ(a j; b K)` is true for all `j ∈ K`, and
`φ(x; b K)` `k`-divides over the entries of the tuples `a j` with `j ∉ K`. -/
def IsSetsPattern {r : ℕ} (a : Fin r → Fin n → 𝕄) (b : Set (Fin r) → Fin m → 𝕄) : Prop :=
  ∀ K : Set (Fin r), (∀ j ∈ K, φ.Realize (Sum.elim (a j) (b K))) ∧
    φ.DividesWith k (b K) (entries a Kᶜ)

/-- **Columns.** Let `a` be an indiscernible family of tuples that is indexed by the lexicographic
product of `I` and `J`. Then the columns `(a (i, j))`, for `i ∈ I`, form an indiscernible sequence
that is indexed by `J`. -/
theorem IsIndiscernibleSeq.columns {I : Type u₁} {J : Type u₂} [LinearOrder I] [LinearOrder J]
    {γ : Type*} {C : Set 𝕄} {a : I ×ₗ J → γ → 𝕄} (h : L.IsIndiscernibleSeq C a) :
    L.IsIndiscernibleSeq C fun (j : J) (p : I × γ) => a (toLex (p.1, j)) p.2 := by
  refine isIndiscernibleSeq_iff_sameTypeOver.2 fun r f f' hf hf' => ?_
  refine (h.sameTypeOver (J := Fin r × I) (e := fun q => toLex (q.2, f q.1))
    (e' := fun q => toLex (q.2, f' q.1)) fun p q => ?_).of_forall_exists
      (fun x => .inl ⟨((x.1, x.2.1), x.2.2), rfl, rfl⟩) fun _ => .inr
  simp only [Prod.Lex.toLex_lt_toLex, hf.lt_iff_lt, hf'.lt_iff_lt]

variable [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

/-- **Dividing with an additional tuple.** Suppose that `φ(x; b)` `k`-divides over the small set
`C`, and let `c` be a small tuple. Then there is a sequence of pairs `(c' j, b' j)` that starts with
`(c, b)` and is indiscernible over `C`, such that no `k` of the formulas `φ(x; b' j)` have a common
solution. -/
theorem Formula.DividesWith.exists_isIndiscernibleSeq_sumElim {γ : Type u₁} [SmallerThan κ γ]
    {C : Set 𝕄} [SmallerThan κ C] {b : Fin m → 𝕄} (h : φ.DividesWith k b C) (c : γ → 𝕄) :
    ∃ (c' : ℕ → γ → 𝕄) (b' : ℕ → Fin m → 𝕄),
      L.IsIndiscernibleSeq C (fun j => Sum.elim (c' j) (b' j)) ∧ c' 0 = c ∧ b' 0 = b ∧
      ∀ s : Finset ℕ, s.card = k →
        ¬ ∃ a : Fin n → 𝕄, ∀ j ∈ s, φ.Realize (Sum.elim a (b' j)) := by
  obtain ⟨b₁, hb₁, hk⟩ := h
  choose σ hσ hσb using hb₁
  obtain ⟨z, hz⟩ := exists_isExtraction L (fun j => σ j ∘ Sum.elim c b) C
  obtain ⟨τ, hτ, hτz⟩ :=
    (hz.conjOver (c := Sum.elim c b) (fun j => ⟨σ j, hσ j, rfl⟩) Subset.rfl 0).symm
  refine ⟨fun j => τ ∘ z j ∘ Sum.inl, fun j => τ ∘ z j ∘ Sum.inr, ?_, congrArg (· ∘ Sum.inl) hτz,
    congrArg (· ∘ Sum.inr) hτz, fun s hs => ?_⟩
  · have := hz.isIndiscernibleSeq.image τ
    rw [hτ.image_eq] at this
    convert this using 2 with j
    exact Sum.elim_comp_inl_inr (τ ∘ z j)
  · rintro ⟨a, ha⟩
    -- the formula that says that the formulas with numbers in `s` have a common solution
    obtain ⟨g, hg, h₁⟩ := hz.exists_strictMono_realize (δ := Fin 0) (d := Fin.elim0)
      ((φ.commonSolution s).relabel fun p => Sum.inr ((p.1 : ℕ), Sum.inr p.2))
      (fun i => i.elim0) (by
        rw [Formula.realize_relabel, Formula.realize_commonSolution]
        exact ⟨τ.symm ∘ a, fun i => (τ.realize_sumElim_symm a _).2 (ha i i.2)⟩)
    rw [Formula.realize_relabel, Formula.realize_commonSolution] at h₁
    obtain ⟨a', ha'⟩ := h₁
    refine hk (s.map ⟨g, hg.injective⟩) (by simpa using hs) ⟨a', fun i hi => ?_⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    rw [← hσb]
    exact ha' ⟨j, hj⟩

/-- **Infinite patterns.** Suppose that there are patterns of all finite sizes. Let `I` be a small
linear order and `K` a subset of `I`. Then there are an indiscernible family `(d i)`, for `i ∈ I`,
and a tuple `b` such that `φ(d i; b)` is true for all `i ∈ K`, and `φ(x; b)` `k`-divides over the
entries of all `d i` with `i ∉ K`. This is true in every theory. -/
theorem exists_isIndiscernibleSeq_of_isSetsPattern [Nonempty 𝕄]
    (h : ∀ r : ℕ, ∃ (a : Fin r → Fin n → 𝕄) (b : Set (Fin r) → Fin m → 𝕄),
      IsSetsPattern φ k a b) (I : Type u₁) [LinearOrder I] [SmallerThan κ I] (K : Set I) :
    ∃ (d : I → Fin n → 𝕄) (b : Fin m → 𝕄), L.IsIndiscernibleSeq ∅ d ∧
      (∀ i ∈ K, φ.Realize (Sum.elim (d i) b)) ∧ φ.DividesWith k b (entries d Kᶜ) := by
  classical
  choose a b h using h
  -- the given sequences, continued in an arbitrary way, and an indiscernible limit of them
  let x (r j : ℕ) : Fin n → 𝕄 := if h : j < r then a r ⟨j, h⟩ else fun _ => Classical.arbitrary 𝕄
  have hx {r j : ℕ} (h : j < r) : x r j = a r ⟨j, h⟩ := dite_eq_left h
  obtain ⟨d, 𝒱, hd, h𝒱, hlim⟩ := exists_isIndiscernibleSeq_realizesLimit (L := L) x I
  -- the limit of the parameters that belong to the images of the finite parts of `K`
  let J (p : Finset I × ℕ × (I → ℕ)) : Set (Fin p.2.1) := {j | ∃ i ∈ K, i ∈ p.1 ∧ p.2.2 i = j}
  obtain ⟨c, hc⟩ := hlim.exists_sumElim fun p => b p.2.1 (J p)
  refine ⟨d, c, hd, fun i hi => ?_, Formula.dividesWith_of_forall_finite fun C₀ hC₀ hfin => ?_⟩
  · have := (hc.realize_formula_iff (φ.relabel (Sum.elim (fun l => .inl (i, l)) .inr))).2 (by
      refine Filter.eventually_map.2 ((h𝒱 {i}).mono fun p hp => ?_)
      have hi' : i ∈ p.1 := hp.1 (Finset.mem_singleton_self i)
      have := (h p.2.1 (J p)).1 ⟨_, hp.2.2 i hi'⟩ ⟨i, hi, hi', rfl⟩
      rw [← hx] at this
      rwa [Formula.realize_relabel, Sum.comp_elim])
    rwa [Formula.realize_relabel, Sum.comp_elim] at this
  · -- a finite set of parameters is contained in the entries of finitely many tuples
    obtain ⟨t, ht, htfin, hC₀t⟩ := exists_finite_subset_entries hC₀ hfin
    refine (Formula.DividesWith.of_realizesLimit hc (f := .inr)
      (s := {q | ∃ i ∈ t, ∃ l, .inl (i, l) = q}) (Filter.eventually_map.2 ?_)).mono ?_
    · refine (h𝒱 htfin.toFinset).mono fun p hp => (h p.2.1 (J p)).2.mono ?_
      rintro _ ⟨_, ⟨i, hi, l, rfl⟩, rfl⟩
      have hi' : i ∈ p.1 := hp.1 (htfin.mem_toFinset.2 hi)
      refine ⟨⟨_, hp.2.2 i hi'⟩, ?_, l, (congr_fun (hx _) l).symm⟩
      rintro ⟨i₁, hi₁, hi₁', h₁⟩
      exact ht hi (hp.2.1.injOn hi₁' hi' h₁ ▸ hi₁)
    · intro z hz
      obtain ⟨i, hi, l, rfl⟩ := hC₀t hz
      exact ⟨_, ⟨i, hi, l, rfl⟩, rfl⟩

variable (φ k) in
/-- **The size of patterns is bounded.** Let `𝕄` be a monster model of the NTP₂ theory `T`. For
every formula `φ(x; y)` and every number `k` there is a number `r` such that there is no pattern of
size `r` for `φ(x; y)` and `k`. -/
theorem Theory.IsNTP2.exists_forall_not_isSetsPattern (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T] :
    ∃ r : ℕ, ∀ (a : Fin r → Fin n → 𝕄) (b : Set (Fin r) → Fin m → 𝕄), ¬ IsSetsPattern φ k a b := by
  by_contra! h
  -- an indiscernible family that is indexed by `ℕ × ℤ`, and its columns
  have : Countable (ℕ ×ₗ ℤ) := inferInstanceAs (Countable (ℕ × ℤ))
  obtain ⟨d, b, hd, hdb, hdiv⟩ :=
    exists_isIndiscernibleSeq_of_isSetsPattern (κ := κ) h (ℕ ×ₗ ℤ) {p | (ofLex p).2 = 0}
  let e (z : ℤ) (p : ℕ × Fin n) : 𝕄 := d (toLex (p.1, z)) p.2
  -- the formula divides over the columns with numbers different from `0`
  have hsub : entries e {0}ᶜ ⊆ entries d {p | (ofLex p).2 = 0}ᶜ := by
    rintro _ ⟨z, hz, p, rfl⟩
    exact ⟨toLex (p.1, z), hz, p.2, rfl⟩
  obtain ⟨f, b₁, hf, hf₀, hb₁, hk⟩ := (hdiv.mono hsub).exists_isIndiscernibleSeq_sumElim (e 0)
  obtain ⟨q, hq⟩ := exists_forall_exists_not_exists_realize hT hf₀ hd.columns hf hk
  obtain ⟨M, hM⟩ := hT.exists_forall_not_isArray φ q
  obtain ⟨b₂, hb₂, hq⟩ := hq M
  have h₁ (i : ℕ) (l : Fin M) : φ.Realize (Sum.elim (d (toLex (i, ((l : ℕ) : ℤ)))) (b₂ l)) := by
    obtain ⟨σ, hσ, hσb⟩ := hb₂ l
    have := (σ.sameType _ φ).1 (hdb (toLex (i, 0)) rfl)
    rw [hf₀] at hσ
    rw [hb₁] at hσb
    rwa [Sum.comp_elim, hσb, show σ ∘ d (toLex (i, 0)) = d (toLex (i, ((l : ℕ) : ℤ))) from
      funext fun y => congr_fun hσ (i, y)] at this
  -- different paths use tuples with different first coordinates
  obtain ⟨ι, hι⟩ := exists_injective_nat (Fin M → Fin M)
  have h₂ (r : Fin M) : ∃ τ : 𝕄 ≃[L] 𝕄, ∀ η : Fin M → Fin M,
      τ ∘ d (toLex (ι η, ((η r : ℕ) : ℤ))) = d (toLex (ι η, 0)) := by
    obtain ⟨τ, -, hτ⟩ := hd.exists_fixes (e := fun η => toLex (ι η, ((η r : ℕ) : ℤ)))
      (e' := fun η => toLex (ι η, 0)) fun η η' => by
        simp only [Prod.Lex.toLex_lt_toLex]
        refine or_congr_right ⟨fun h => ?_, fun h => absurd h.2 (lt_irrefl _)⟩
        rw [hι h.1] at h
        exact absurd h.2 (lt_irrefl _)
    exact ⟨τ, hτ⟩
  choose τ hτ using h₂
  refine hM 𝕄 (fun r j => τ r ∘ b₂ j) ⟨fun r s hs => ?_, fun η => ⟨d (toLex (ι η, 0)), fun r => ?_⟩⟩
  · rintro ⟨x, hx⟩
    exact hq s hs ⟨(τ r).symm ∘ x, fun j hj => ((τ r).realize_sumElim_symm x _).2 (hx j hj)⟩
  · have := ((τ r).sameType _ φ).1 (h₁ (ι η) (η r))
    rwa [Sum.comp_elim, hτ] at this

end FirstOrder.Language
