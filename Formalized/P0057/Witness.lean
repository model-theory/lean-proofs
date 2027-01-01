module

public import Formalized.P0057.GenericType

/-!
# P0057: a type on the externally definable subsets of `X(M)`

Let `X` be a group that is definable over the small elementary substructure `M` of the monster model
`U` of an NIP theory, and let `p` be a type on `X` that is invariant over `M`. Let `a 0, a 1, …` be
a Morley sequence of `p` over `M` (`P0057.IsMorley`): each `a n` realizes `p` over `M` and
`a 0, …, a (n - 1)`. Then `a` is indiscernible over `M` (`P0057.IsMorley.isIndiscernibleOver`).

The type `p` does not say which externally definable subsets of `X(M)` are large. But there is a
type on these sets that belongs to `p`. A **witness** for a subset `B` of `X`
(`P0057.HasWitness`) consists of a number `n` and an `M`-definable set `θ` that contains
`(a 0, …, a n)`, such that frequently for `z ∈ X(M)ⁿ` close to the type of `(a 0, …, a (n - 1))`
over `M`, all `y ∈ X(M)` with `(z, y) ∈ θ` belong to `B`. Here *frequently* means that every
`M`-definable set that contains `(a 0, …, a (n - 1))` contains such a tuple `z`.

* `P0057.HasWitness.exists_mem_inter`: three sets with witnesses have a common point in `X(M)`.
* `P0057.hasWitness_or_compl`: if `B` is definable with parameters from `U`, then `B` or its
  complement has a witness. Consider the sequences `z` in `X(M)` of length `n` in which the property
  of belonging to `B` changes at every step. By NIP they are not frequent if `n` is large. Take the
  greatest `n` for which they are frequent, and frequently the last entry is in `B`, or frequently
  it is not. Then the next entry has to be on the same side.

So the externally definable sets with a witness are a complete type. This type is known: it is the
image of `p` under the canonical retraction of P. Simon from the types that are invariant over `M`
to the types that are finitely satisfiable in `M` (*Invariant types in NIP theories*, J. Math. Log.
15 (2015), arXiv:1401.6715v2, Section 3.1). There it is defined with a saturated elementary
extension of a pair of models, and the proof there also uses the finite alternation on Morley
sequences of `p`. Here the witnesses take the place of this extension.
-/

@[expose] public section

universe u v w

open Cardinal Filter FirstOrder FirstOrder.Language Set

namespace P0057

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {n : ℕ} {X : Set (Fin n → U)} [Group X]

/-! ### Morley sequences -/

/-- The sequence `a` is a **Morley sequence** of `p` over `M`: each `a n` realizes `p` over `M` and
`a 0, …, a (n - 1)`. -/
def IsMorley (M : L.ElementarySubstructure U) (p : Ultrafilter X) (a : ℕ → X) : Prop :=
  ∀ (n : ℕ) (R : Set ((Fin n → X) × X)), L.IsDefinableSetOver (M : Set U) R →
    ((fun i : Fin n => a i, a n) ∈ R ↔ {x | ((fun i : Fin n => a i), x) ∈ R} ∈ p)

variable {M : L.ElementarySubstructure U} [hX : Fact (IsDefinableGroup L X (M : Set U))]
  {p : Ultrafilter X} {a : ℕ → X}

variable (p) in
theorem exists_isMorley (hs : L.SaturatedOver (M : Set U)) : ∃ a : ℕ → X, IsMorley M p a := by
  choose F hF using fun (n : ℕ) (y : Fin n → X) => exists_realization hs p y
  let a : ℕ → X := fun n =>
    Nat.strongRec (motive := fun _ => X) (fun n ih => F n fun i => ih i i.2) n
  have ha (n : ℕ) : a n = F n fun i => a i := by
    change Nat.strongRec (motive := fun _ => X) _ n = _
    rw [Nat.strongRec_eq]
  exact ⟨a, fun n R hR => by rw [ha n]; exact hF n _ R hR⟩

omit [Group X] in
theorem snoc_eq (a : ℕ → X) (k : ℕ) :
    (Fin.snoc (fun i : Fin k => a i) (a k) : Fin (k + 1) → X) = fun i : Fin (k + 1) => a i := by
  ext1 i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp

namespace IsMorley

/-- A Morley sequence of an invariant type is indiscernible. -/
theorem isIndiscernibleOver (ha : IsMorley M p a) (hp : IsInvariantType M p) :
    L.IsIndiscernibleOver (M : Set U) a := by
  intro k
  induction k with
  | zero =>
    intro f _
    rw [show (fun i : Fin 0 => a i) = fun i => a (f i) from funext fun i => i.elim0]
    exact .refl _
  | succ k ih =>
    intro f hf R hR
    have hlt (i : Fin k) : f i.castSucc < f (Fin.last k) := hf (Fin.castSucc_lt_last i)
    have hR' : L.IsDefinableSetOver (M : Set U)
        {q : (Fin k → X) × X | (Fin.snoc q.1 q.2 : Fin (k + 1) → X) ∈ R} :=
      hR.preimage (by fun_prop)
    have h₁ := ha k _ hR'
    have h₂ := hp.mem_iff hR' 1 (ih (fun i => f i.castSucc)
      (hf.comp (Fin.strictMono_castSucc (n := k))))
    have h₃ := ha (f (Fin.last k)) {q : (Fin (f (Fin.last k)) → X) × X |
      ((fun i : Fin k => q.1 ⟨f i.castSucc, hlt i⟩), q.2) ∈
        {q : (Fin k → X) × X | (Fin.snoc q.1 q.2 : Fin (k + 1) → X) ∈ R}}
      (hR'.preimage (by fun_prop))
    simp only [one_mul, mem_ofPred_eq] at h₁ h₂ h₃
    rw [snoc_eq] at h₁
    have h₄ : (Fin.snoc (fun i : Fin k => a (f i.castSucc)) (a (f (Fin.last k))) :
        Fin (k + 1) → X) = fun i => a (f i) := by
      ext1 i
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simp
    rw [h₄] at h₃
    exact h₁.trans (h₂.trans h₃.symm)

/-- Let `θ` be `M`-definable and contain `(a 0, …, a n)`. If `x` has the same type over `M` as
`(a 0, …, a (n - 1))`, then the set of all `y` with `(x, y) ∈ θ` belongs to `p`. -/
theorem mem_of_sameTypePt (ha : IsMorley M p a) (hp : IsInvariantType M p) {k : ℕ}
    {θ : Set ((Fin k → X) × X)} (hθ : L.IsDefinableSetOver (M : Set U) θ)
    (h : ((fun i : Fin k => a i), a k) ∈ θ) {x : Fin k → X}
    (hx : L.SameTypePt (M : Set U) (fun i : Fin k => a i) x) : {y | (x, y) ∈ θ} ∈ p := by
  simpa using (hp.mem_iff hθ 1 hx).1 (by simpa using (ha k θ hθ).1 h)

end IsMorley

/-! ### Witnesses -/

variable (M a) in
/-- The type of `(a 0, …, a (n - 1))` over `M`, as a filter. -/
abbrev tailFilter (k : ℕ) : Filter (Fin k → X) := L.typeFilter (M : Set U) fun i : Fin k => a i

variable (M a) in
/-- A **witness** for the subset `B` of `X`: a number `k` and an `M`-definable set `θ` that contains
`(a 0, …, a k)`, such that frequently for `z ∈ X(M)ᵏ` close to the type of `(a 0, …, a (k - 1))`,
all `y ∈ X(M)` with `(z, y) ∈ θ` belong to `B`. -/
def HasWitness (B : Set X) : Prop :=
  ∃ (k : ℕ) (θ : Set ((Fin k → X) × X)), L.IsDefinableSetOver (M : Set U) θ ∧
    ((fun i : Fin k => a i), a k) ∈ θ ∧
      ∃ᶠ z in tailFilter M a k, L.IsPointOver (M : Set U) z ∧
        ∀ y, L.IsPointOver (M : Set U) y → (z, y) ∈ θ → y ∈ B

omit [Group X] hX in
/-- Only the points over `M` matter. -/
theorem HasWitness.mono {B B' : Set X} (h : HasWitness M a B)
    (hB : ∀ y, L.IsPointOver (M : Set U) y → y ∈ B → y ∈ B') : HasWitness M a B' := by
  obtain ⟨k, θ, hθ, ha, hz⟩ := h
  exact ⟨k, θ, hθ, ha, hz.mono fun z hz => ⟨hz.1, fun y hy hyθ => hB y hy (hz.2 y hy hyθ)⟩⟩

/-- **Three sets with witnesses have a common point in `X(M)`.** -/
theorem HasWitness.exists_mem_inter (hs : L.SaturatedOver (M : Set U)) (hp : IsInvariantType M p)
    (ha : IsMorley M p a) {B₁ B₂ B₃ : Set X} (h₁ : HasWitness M a B₁) (h₂ : HasWitness M a B₂)
    (h₃ : HasWitness M a B₃) :
    ∃ y, L.IsPointOver (M : Set U) y ∧ y ∈ B₁ ∧ y ∈ B₂ ∧ y ∈ B₃ := by
  obtain ⟨k₁, θ₁, hθ₁, ha₁, hz₁⟩ := h₁
  obtain ⟨k₂, θ₂, hθ₂, ha₂, hz₂⟩ := h₂
  obtain ⟨k₃, θ₃, hθ₃, ha₃, hz₃⟩ := h₃
  have hdef : L.IsDefinableSetOver (M : Set U)
      {q : ((Fin k₁ → X) × (Fin k₂ → X) × (Fin k₃ → X)) × X |
        (q.1.1, q.2) ∈ θ₁ ∧ (q.1.2.1, q.2) ∈ θ₂ ∧ (q.1.2.2, q.2) ∈ θ₃} :=
    (hθ₁.preimage (by fun_prop)).and ((hθ₂.preimage (by fun_prop)).and (hθ₃.preimage (by fun_prop)))
  -- for almost all triples of tuples there is a common solution
  have hev : ∀ᶠ q in tailFilter M a k₁ ×ˢ tailFilter M a k₂ ×ˢ tailFilter M a k₃,
      ∃ y, (q.1, y) ∈ θ₁ ∧ (q.2.1, y) ∈ θ₂ ∧ (q.2.2, y) ∈ θ₃ := by
    refine hs.mem_of_forall (DefinableOver.exists_point hdef) fun q hq => ?_
    have hq₁ : L.SameTypePt (M : Set U) (fun i : Fin k₁ => a i) q.1 := .of_mem_typeFilter
      fun R hR hRd => hq _ (prod_mem_prod hR univ_mem) (hRd.prod .univ) |>.1
    have hq₂ : L.SameTypePt (M : Set U) (fun i : Fin k₂ => a i) q.2.1 := .of_mem_typeFilter
      fun R hR hRd => (hq _ (prod_mem_prod univ_mem (prod_mem_prod hR univ_mem))
        (.prod .univ (hRd.prod .univ))).2.1
    have hq₃ : L.SameTypePt (M : Set U) (fun i : Fin k₃ => a i) q.2.2 := .of_mem_typeFilter
      fun R hR hRd => (hq _ (prod_mem_prod univ_mem (prod_mem_prod univ_mem hR))
        (.prod .univ (.prod .univ hRd))).2.2
    exact p.nonempty_of_mem (inter_mem (ha.mem_of_sameTypePt hp hθ₁ ha₁ hq₁)
      (inter_mem (ha.mem_of_sameTypePt hp hθ₂ ha₂ hq₂) (ha.mem_of_sameTypePt hp hθ₃ ha₃ hq₃)))
  have hfr := (frequently_prod_and.2 ⟨hz₁, frequently_prod_and.2 ⟨hz₂, hz₃⟩⟩).and_eventually hev
  obtain ⟨q, ⟨⟨hqM₁, hq₁⟩, ⟨hqM₂, hq₂⟩, hqM₃, hq₃⟩, y, hy⟩ := hfr.exists
  obtain ⟨y, hy, hyM⟩ := exists_isPointOver_mem M
    (hdef.preimage (f := fun y : X => ((q.1, q.2.1, q.2.2), y))
      ((hqM₁.const.prodMk (hqM₂.const.prodMk hqM₃.const)).prodMk .id)) ⟨y, hy⟩
  exact ⟨y, hyM, hq₁ y hyM hy.1, hq₂ y hyM hy.2.1, hq₃ y hyM hy.2.2⟩

/-- **The sets with a witness are a complete type.** If `B` is definable with parameters from `U`,
then `B` or its complement has a witness. -/
theorem hasWitness_or_compl {T : L.Theory} (hT : T.IsNIP) [Nonempty U] [U ⊨ T]
    (hp : IsInvariantType M p) (ha : IsMorley M p a) {B : Set X}
    (hB : IsDefinableSubset L univ B) : HasWitness M a B ∨ HasWitness M a Bᶜ := by
  classical
  obtain ⟨m, c, R, hR, rfl⟩ := exists_fiber M hB
  set B : Set X := {x | (c, x) ∈ R} with hBdef
  let P (k : ℕ) : Prop :=
    ∃ᶠ z in tailFilter M a k, L.IsPointOver (M : Set U) z ∧ Alternates B z
  -- long sequences are not frequent
  have hP : ∃ k, ¬ P k := by
    obtain ⟨k, hk⟩ := (ha.isIndiscernibleOver hp).exists_forall_not_alternates hT hR
    have hdef : L.IsDefinableSetOver (M : Set U)
        {z : Fin k → X | ∀ c, ¬ Alternates {x | (c, x) ∈ R} z} :=
      .forall_point (((DefinableOver.alternates hR k).comp
        (g := fun q : (Fin k → X) × (Fin m → U) => (q.2, q.1)) (by fun_prop)).not)
    refine ⟨k, not_frequently.2 ?_⟩
    filter_upwards [hdef.mem_typeFilter_iff.2 hk] with z hz hz'
    exact hz c hz'.2
  have hsmall (k : ℕ) (hk : k ≤ 1) : P k := by
    refine ((definablyBased_typeFilter _).frequently_isPointOver M).mono fun z hz => ⟨hz, ?_⟩
    intro i hi
    omega
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hP = k + 1 + 1 := by
    have h₁ : 1 < Nat.find hP := by
      by_contra hle
      exact Nat.find_spec hP (hsmall _ (not_lt.1 hle))
    exact ⟨Nat.find hP - 2, by omega⟩
  have hPk : P (k + 1) := not_not.1 (Nat.find_min hP (by omega))
  have hPk' : ¬ P (k + 1 + 1) := hk ▸ Nat.find_spec hP
  -- the set `θ`
  obtain ⟨θ', hθ', haθ', hθ'P⟩ := mem_typeFilter_iff.1 (not_frequently.1 hPk')
  let θ : Set ((Fin (k + 1) → X) × X) := {q | (Fin.snoc q.1 q.2 : Fin (k + 1 + 1) → X) ∈ θ'}
  have hθ : L.IsDefinableSetOver (M : Set U) θ := hθ'.preimage (by fun_prop)
  have haθ : ((fun i : Fin (k + 1) => a i), a (k + 1)) ∈ θ := by
    change (Fin.snoc _ _ : Fin (k + 1 + 1) → X) ∈ θ'
    rwa [snoc_eq]
  have key {z : Fin (k + 1) → X} (hz : L.IsPointOver (M : Set U) z) (hzB : Alternates B z) {y : X}
      (hy : L.IsPointOver (M : Set U) y) (hyθ : (z, y) ∈ θ) : ¬ (z (Fin.last k) ∈ B ↔ y ∉ B) :=
    fun h => hθ'P hyθ ⟨(hz.prodMk hy).map
      (f := fun q : (Fin (k + 1) → X) × X => (Fin.snoc q.1 q.2 : Fin (k + 1 + 1) → X))
        (by fun_prop), hzB.snoc h⟩
  have hor : (∃ᶠ z in tailFilter M a (k + 1), (L.IsPointOver (M : Set U) z ∧ Alternates B z) ∧
      z (Fin.last k) ∈ B) ∨ ∃ᶠ z in tailFilter M a (k + 1),
        (L.IsPointOver (M : Set U) z ∧ Alternates B z) ∧ z (Fin.last k) ∉ B := by
    rw [← frequently_or_distrib]
    exact hPk.mono fun z hz => by tauto
  refine hor.imp (fun h => ?_) fun h => ?_
  · refine ⟨k + 1, θ, hθ, haθ, h.mono fun z hz => ⟨hz.1.1, fun y hy hyθ => ?_⟩⟩
    by_contra hyB
    exact key hz.1.1 hz.1.2 hy hyθ (iff_of_true hz.2 hyB)
  · refine ⟨k + 1, θ, hθ, haθ, h.mono fun z hz => ⟨hz.1.1, fun y hy hyθ hyB => ?_⟩⟩
    exact key hz.1.1 hz.1.2 hy hyθ (iff_of_false hz.2 (not_not.2 hyB))

end P0057
