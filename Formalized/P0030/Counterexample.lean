module

public import Formalized.Common.CorrelatedArrays.Arithmetic
public import Formalized.Common.PeanoCoding
public import Formalized.Common.PeanoMathlib.SetLang
public import Formalized.P0027.Protected
public import Formalized.P0030.ArithScott
public import Formalized.P0030.Combinatorics
public import Formalized.P0030.StandardSystem

/-!
# P0030: Scott sets that are not standard systems

Let `κ` be a cardinal with `ℵ₂ ≤ κ ≤ 2 ^ ℵ₀`. We show that there is an arithmetically closed Scott
set of cardinality `κ` that is not the standard system of any nonstandard model of Peano arithmetic
(`P0030.exists_isScottSet_forall_standardSystem_ne`).

Let `I` be a subset of the Cantor space of cardinality `κ`, and let `X` be the family over `I` of
`Formalized.Common.CorrelatedArrays.Arithmetic`, with arrays `G i`, for `i` in `I`, and finite
supports. Suppose that `X` is the standard system of a nonstandard model `M`. Then `M` has an
element `g i` that codes the array `G i`. For every nonstandard `h` in `M` let `q i h` be the set of
all natural numbers `s` such that `g i` has the entry `1` at the place `(s, h)`. This set belongs to
the standard system of `M`, so it has a finite support.

* **Overspill** (`P0030.exists_forall_le_agree`). For `i ≠ j` there is a nonstandard `c i j` such
  that for all nonstandard `h ≤ c i j` and for all common rows `s` of the arrays `i` and `j`, the
  sum of the entries of `g i` and `g j` at the place `(s, h)` is the constant value that the sum of
  these rows has in `ℕ` from some place on. One element `c i j` is enough for the infinitely many
  common rows: the statement with the number of the row, and the place from which on the sum is
  constant, bounded by `h` is true for all natural numbers `h`.
* By the property of `X`, it follows that `j` belongs to the support of `q i h`, or `i` belongs to
  the support of `q j h`, for all nonstandard `h ≤ c i j` (`P0030.exists_codes`). This is impossible
  if `κ ≥ ℵ₂` (`P0030.exists_notMem_supports`).

Let `K` be a submodel of `M` that has codes of the two arrays and whose standard system is
arithmetically closed. Then `c i j` can be found in `K`. This is not needed here, but in
`Formalized.P0030.Extension`.
-/

@[expose] public section

open Filter Cardinal
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open CorrelatedArrays (IsCorrelated exists_cantorFamily)
open P0027 (ArithClosed In Submodel PredOver)

namespace P0030

section

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {K : Submodel M}

theorem standardSystem_top : (⊤ : Submodel M).standardSystem = P0027.standardSystem M :=
  Set.ext fun _ => exists_congr fun _ => and_iff_right trivial

/-- **Agreement in all common rows.** Let `K` be a submodel of `M` that has a nonstandard element,
and let `g` and `g'` be elements of `K` that code two arrays `G` and `G'` of zeros and ones. Let `E`
be a set and `R` a relation of natural numbers in the standard system of `K`, such that `R s r`
implies that the entries of `G` and `G'` at the places `(s, k)` with `k ≥ r` are the same if and
only if `s ∈ E`. Then there is a nonstandard `c` in `K` such that for all nonstandard `h ≤ c` in `M`
and all `s` with `R s r` for some `r`, the entries of `g` and `g'` at the place `(s, h)` are the
same if and only if `s ∈ E`. -/
theorem exists_forall_le_agree (hK : ∃ e ∈ K, IsNonstandardElement e) {G G' R : ℕ → ℕ → Prop}
    {E : Set ℕ} {g g' a b : M} (hgK : g ∈ K) (hgK' : g' ∈ K) (haK : a ∈ K) (hbK : b ∈ K)
    (hg : ∀ s k : ℕ, (⟪(s : M), (k : M)⟫ : M) ∈ g ↔ G s k)
    (hg' : ∀ s k : ℕ, (⟪(s : M), (k : M)⟫ : M) ∈ g' ↔ G' s k)
    (ha : ∀ s r : ℕ, (⟪(s : M), (r : M)⟫ : M) ∈ a ↔ R s r) (hb : ∀ s : ℕ, (s : M) ∈ b ↔ s ∈ E)
    (hR : ∀ s r k, R s r → r ≤ k → ((G s k ↔ G' s k) ↔ s ∈ E)) :
    ∃ c ∈ K, IsNonstandardElement c ∧ ∀ h ≤ c, IsNonstandardElement h → ∀ s r : ℕ, R s r →
      ((⟪(s : M), h⟫ ∈ g ↔ ⟪(s : M), h⟫ ∈ g') ↔ s ∈ E) := by
  obtain ⟨c, hcK, hc, hcP⟩ := P0027.exists_nonstandard_mem (H := K)
    (P := fun h => ∀ s ≤ h, ∀ r ≤ h, ⟪s, r⟫ ∈ a → ((⟪s, h⟫ ∈ g ↔ ⟪s, h⟫ ∈ g') ↔ s ∈ b))
    (by show_over) (fun h s hs r hr hsr => by
      obtain ⟨s, rfl⟩ := eq_nat_of_le_nat hs
      obtain ⟨r, rfl⟩ := eq_nat_of_le_nat hr
      have hr : r ≤ h := by simpa using hr
      rw [hg, hg', hb]
      exact hR s r h ((ha s r).1 hsr) hr) hK
  refine ⟨c, hcK, hc, fun h hh hn s r hsr => ?_⟩
  rw [← hb]
  exact hcP h hh s (hn s).le r (hn r).le ((ha s r).2 hsr)

variable {I : Type*} {X : Set (Set ℕ)} {A : I → Set ℕ} {G : I → ℕ → ℕ → Prop}
  {F : Set ℕ → Finset I}

/-- **Two arrays in the standard system.** Let `X` be a family with correlated arrays `G i`, for `i`
in `I`, and finite supports, and suppose that `X` is the standard system of `M`. Let `K` be a
submodel with a nonstandard element whose standard system is arithmetically closed and contains the
sets `A i` and `A j`, and let `g` and `g'` be elements of `K` that code the arrays `G i` and `G j`,
where `i ≠ j`. For every `h` let `q h` and `q' h` be the sets of all natural numbers `s` such that
`g` and `g'` have the entry `1` at the place `(s, h)`. Then there is a nonstandard `c` in `K` such
that, for every nonstandard `h ≤ c` in `M`, the element `j` belongs to the support of `q h`, or `i`
belongs to the support of `q' h`. -/
theorem exists_forall_le_mem_or_mem (hG : IsCorrelated X A G F) (hM : P0027.standardSystem M = X)
    (hK : ∃ e ∈ K, IsNonstandardElement e) (hKX : ArithClosed K.standardSystem) {i j : I}
    (hij : i ≠ j) (hi : A i ∈ K.standardSystem) (hj : A j ∈ K.standardSystem) {g g' : M}
    (hgK : g ∈ K) (hgK' : g' ∈ K) (hg : ∀ s k : ℕ, (⟪(s : M), (k : M)⟫ : M) ∈ g ↔ G i s k)
    (hg' : ∀ s k : ℕ, (⟪(s : M), (k : M)⟫ : M) ∈ g' ↔ G j s k) :
    ∃ c ∈ K, IsNonstandardElement c ∧ ∀ h ≤ c, IsNonstandardElement h →
      j ∈ F {s : ℕ | ⟪(s : M), h⟫ ∈ g} ∨ i ∈ F {s : ℕ | ⟪(s : M), h⟫ ∈ g'} := by
  have := hKX.primrecClosed
  -- the two arrays belong to the standard system of `K`
  have hin {i : I} {g : M} (hgK : g ∈ K)
      (hg : ∀ s k : ℕ, (⟪(s : M), (k : M)⟫ : M) ∈ g ↔ G i s k) :
      In K.standardSystem fun p : ℕ × ℕ => G i p.1 p.2 := by
    have h : {n : ℕ | (n : M) ∈ g} ∈ K.standardSystem := ⟨g, hgK, rfl⟩
    exact ((P0027.in_mem.2 h).comp (f := fun p : ℕ × ℕ => Nat.pair p.1 p.2)
      Primrec₂.natPair).congr fun p => by simpa [coe_pair_eq_pair_coe] using (hg p.1 p.2).symm
  have h1 := hin hgK hg
  have h2 := hin hgK' hg'
  -- the rows in which they agree from some place on, and the places from which on this is so
  let E : Set ℕ := {s | ∃ r, ∀ k, r ≤ k → (G i s k ↔ G j s k)}
  let R : ℕ → ℕ → Prop := fun s r =>
    (s ∈ A i ∧ s ∈ A j) ∧ ∀ k, r ≤ k → ((G i s k ↔ G j s k) ↔ s ∈ E)
  have hE : E ∈ K.standardSystem := P0027.in_mem.1
    (show In _ fun s : ℕ => ∃ r, ∀ k, r ≤ k → (G i s k ↔ G j s k) by belongs)
  have hR : {m : ℕ | R m.unpair.1 m.unpair.2} ∈ K.standardSystem := by
    have h5 : In K.standardSystem fun p : ℕ × ℕ => R p.1 p.2 := by
      change In K.standardSystem fun p : ℕ × ℕ => (p.1 ∈ A i ∧ p.1 ∈ A j) ∧
        ∀ k, p.2 ≤ k → ((G i p.1 k ↔ G j p.1 k) ↔ p.1 ∈ E)
      belongs
    exact P0027.in_mem.1 (h5.comp Primrec.unpair)
  have hAR (s : ℕ) (hi : s ∈ A i) (hj : s ∈ A j) : ∃ r, R s r := by
    obtain h | h := hG.eventually_const i j s hi hj
    · obtain ⟨r, hr⟩ := eventually_atTop.1 h
      exact ⟨r, ⟨hi, hj⟩, fun k hk => iff_of_true (hr k hk) ⟨r, hr⟩⟩
    · obtain ⟨r, hr⟩ := eventually_atTop.1 h
      have hsE : s ∉ E := by
        rintro ⟨r', hr'⟩
        exact hr _ (le_max_left r r') (hr' _ (le_max_right r r'))
      exact ⟨r, ⟨hi, hj⟩, fun k hk => iff_of_false (hr k hk) hsE⟩
  obtain ⟨b, hbK, hb⟩ := hE
  obtain ⟨a, haK, ha⟩ := hR
  have ha' (s r : ℕ) : (⟪(s : M), (r : M)⟫ : M) ∈ a ↔ R s r := by
    have h := Set.ext_iff.1 ha (Nat.pair s r)
    simpa [coe_pair_eq_pair_coe] using h.symm
  obtain ⟨c, hcK, hc, hcR⟩ := exists_forall_le_agree hK hgK hgK' haK hbK hg hg' ha'
    (fun s => (Set.ext_iff.1 hb s).symm) fun s r k h hk => h.2 k hk
  -- two columns agree exactly in those common rows in which the arrays agree from some place on
  have hq (g h : M) (hn : IsNonstandardElement h) : {s : ℕ | ⟪(s : M), h⟫ ∈ g} ∈ X :=
    hM ▸ setOf_mem_standardSystem hn (P := fun x => ⟪x, h⟫ ∈ g)
      (definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability))
  refine ⟨c, hcK, hc, fun h hhc hn =>
    hG.mem_or_mem i j hij _ (hq g h hn) _ (hq g' h hn) fun s hi hj => ?_⟩
  obtain ⟨r, hr⟩ := hAR s hi hj
  filter_upwards [eventually_ge_atTop r] with k hk
  exact (hcR h hhc hn s r hr).trans (hr.2 k hk).symm

/-- **Codes and bounds.** Let `X` be an arithmetically closed family with correlated arrays `G i`,
for `i` in `I`, and finite supports, and suppose that `X` is the standard system of `M`. Let `K` be
a submodel with a nonstandard element whose standard system is arithmetically closed, and let `D` be
a subset of `I` such that the sets `A i` and the arrays `G i` with `i` in `D` belong to the standard
system of `K`. Then there are codes `g i` of the arrays `G i` in `M` and nonstandard elements
`c i j`, such that `g i` and `c i j` belong to `K` for all `i` and `j` in `D`, and the following is
true. For every `h` let `q i h` be the set of all natural numbers `s` such that `g i` has the entry
`1` at the place `(s, h)`. If `i ≠ j` and `h ≤ c i j` is nonstandard, then `j` belongs to the
support of `q i h`, or `i` belongs to the support of `q j h`. -/
theorem exists_codes (hG : IsCorrelated X A G F) (hX : ArithClosed X)
    (hM : P0027.standardSystem M = X) (hK : ∃ e ∈ K, IsNonstandardElement e)
    (hKX : ArithClosed K.standardSystem) {D : Set I} (hA : ∀ i ∈ D, A i ∈ K.standardSystem)
    (hGK : ∀ i ∈ D, {m : ℕ | G i m.unpair.1 m.unpair.2} ∈ K.standardSystem) :
    ∃ (g : I → M) (c : I → I → {c : M // IsNonstandardElement c}),
      (∀ i ∈ D, g i ∈ K) ∧ (∀ i ∈ D, ∀ j ∈ D, (c i j : M) ∈ K) ∧
        ∀ i j, i ≠ j → ∀ h ≤ c i j, j ∈ F {s : ℕ | ⟪(s : M), (h : M)⟫ ∈ g i} ∨
          i ∈ F {s : ℕ | ⟪(s : M), (h : M)⟫ ∈ g j} := by
  have hcode (i : I) : ∃ g : M, (∀ s k : ℕ, (⟪(s : M), (k : M)⟫ : M) ∈ g ↔ G i s k) ∧
      (i ∈ D → g ∈ K) := by
    obtain ⟨g, hg, hgK⟩ : ∃ g : M, {m : ℕ | G i m.unpair.1 m.unpair.2} = {n : ℕ | (n : M) ∈ g} ∧
        (i ∈ D → g ∈ K) := by
      by_cases hi : i ∈ D
      · obtain ⟨g, hgK, hg⟩ := hGK i hi
        exact ⟨g, hg, fun _ => hgK⟩
      · obtain ⟨g, hg⟩ := hM ▸ hG.array_mem i
        exact ⟨g, hg, fun h => absurd h hi⟩
    refine ⟨g, fun s k => ?_, hgK⟩
    have h := Set.ext_iff.1 hg (Nat.pair s k)
    simpa [coe_pair_eq_pair_coe] using h.symm
  choose g hg hgK using hcode
  have hc (i j : I) : ∃ c : {c : M // IsNonstandardElement c}, (i ∈ D → j ∈ D → (c : M) ∈ K) ∧
      (i ≠ j → ∀ h ≤ c, j ∈ F {s : ℕ | ⟪(s : M), (h : M)⟫ ∈ g i} ∨
        i ∈ F {s : ℕ | ⟪(s : M), (h : M)⟫ ∈ g j}) := by
    by_cases hij : i = j
    · obtain ⟨e, heK, he⟩ := hK
      exact ⟨⟨e, he⟩, fun _ _ => heK, fun h => absurd hij h⟩
    by_cases hD : i ∈ D ∧ j ∈ D
    · obtain ⟨c, hcK, hc, h⟩ := exists_forall_le_mem_or_mem hG hM hK hKX hij (hA i hD.1)
        (hA j hD.2) (hgK i hD.1) (hgK j hD.2) (hg i) (hg j)
      exact ⟨⟨c, hc⟩, fun _ _ => hcK, fun _ h' hh => h _ hh h'.2⟩
    · have htop : (⊤ : Submodel M).standardSystem = X := standardSystem_top.trans hM
      obtain ⟨c, -, hc, h⟩ := exists_forall_le_mem_or_mem (K := ⊤) hG hM
        (hK.imp fun _ h => ⟨trivial, h.2⟩) (htop ▸ hX) hij (htop ▸ hG.rows_mem i)
        (htop ▸ hG.rows_mem j) trivial trivial (hg i) (hg j)
      exact ⟨⟨c, hc⟩, fun hi hj => absurd ⟨hi, hj⟩ hD, fun _ h' hh => h _ hh h'.2⟩
  choose c hcK hc using hc
  exact ⟨g, c, hgK, fun i hi j hj => hcK i j hi hj, hc⟩

/-- **Correlated arrays are not the arrays of a standard system.** Let `X` be an arithmetically
closed family with correlated arrays `G i`, for `i` in `I`, and finite supports. If the cardinality
of `I` is at least `ℵ₂`, then `X` is not the standard system of a nonstandard model. -/
theorem standardSystem_ne_of_isCorrelated {I : Type} (hI : ℵ_ 2 ≤ #I) {A : I → Set ℕ}
    {G : I → ℕ → ℕ → Prop} {F : Set ℕ → Finset I} (hG : IsCorrelated X A G F)
    (hX : ArithClosed X) {e : M} (he : IsNonstandardElement e) :
    P0027.standardSystem M ≠ X := by
  intro hM
  obtain ⟨g, c, -, -, hc⟩ := exists_codes (K := ⊤) (D := ∅) hG hX hM ⟨e, trivial, he⟩
    (by rwa [standardSystem_top, hM]) (by simp) (by simp)
  obtain ⟨i, j, hij, h, hh, h1, h2⟩ := exists_notMem_supports hI
    (fun i (h : {c : M // IsNonstandardElement c}) => F {s : ℕ | ⟪(s : M), (h : M)⟫ ∈ g i}) c
  exact (hc i j hij h hh).elim h1 h2

end

/-- The same for the models of Peano arithmetic in the sense of Mathlib. -/
theorem standardSystem_ne_of_isCorrelated' {I : Type} (hI : ℵ_ 2 ≤ #I) {X : Set (Set ℕ)}
    {A : I → Set ℕ} {G : I → ℕ → ℕ → Prop} {F : Set ℕ → Finset I} (hG : IsCorrelated X A G F)
    (hX : ArithClosed X) {M : Type*} [PA.Model M] (hM : PA.IsNonstandard M) :
    PA.standardSystem M ≠ X := by
  have := PA.models_peano M
  obtain ⟨e, he⟩ := id hM
  rw [standardSystem_eq M hM]
  exact standardSystem_ne_of_isCorrelated hI hG hX ((PA.isNonstandardElement_iff e).2 he)

universe u

/-- **Scott sets that are not standard systems.** Let `κ` be a cardinal with `ℵ₂ ≤ κ ≤ 2 ^ ℵ₀`, and
let countably many Borel functions `φ k` be given, where `φ k` is a function of `n k` sets of
natural numbers. Then there is a Scott set of cardinality `κ` that is arithmetically closed and
closed under all functions `φ k`, and that is not the standard system of any nonstandard model of
Peano arithmetic. -/
theorem exists_isScottSet_forall_standardSystem_ne {κ : Cardinal.{0}} (h₂ : ℵ_ 2 ≤ κ)
    (hκ : κ ≤ 𝔠) {K : Type} [Countable K] {n : K → ℕ} {φ : ∀ k, (Fin (n k) → Set ℕ) → Set ℕ}
    (hφ : ∀ k, Measurable (φ k)) :
    ∃ X : Set (Set ℕ), IsScottSet X ∧ PA.ArithmeticallyClosed X ∧
      (∀ k (x : Fin (n k) → Set ℕ), (∀ i, x i ∈ X) → φ k x ∈ X) ∧ #X = κ ∧
        ∀ (M : Type u) [PA.Model M], PA.IsNonstandard M → PA.standardSystem M ≠ X := by
  obtain ⟨z, A, G, X, -, -, -, hX⟩ := exists_cantorFamily hφ
  obtain ⟨D, rfl⟩ : ∃ D : Set (ℕ → Bool), #D = κ := le_mk_iff_exists_set.1 (by simpa using hκ)
  have hD : D.Infinite := Set.infinite_coe_iff.1 (infinite_iff.2 ((aleph0_le_aleph 2).trans h₂))
  obtain ⟨⟨⟨-, hXD, hXφ⟩, -⟩, hcard, hF⟩ := hX D hD.nonempty
  obtain ⟨F, hG, -⟩ := hF D subset_rfl
  refine ⟨X D, isScottSet_of_arithClosed hXD, PA.arithmeticallyClosed_iff.2 hXD, hXφ, hcard hD,
    fun M _ hM => standardSystem_ne_of_isCorrelated' h₂ hG hXD hM⟩

end P0030
