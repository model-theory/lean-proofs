module

public import Formalized.P0046.ChainCondition

/-!
# Amalgamation of nonforking types over models of NTP₂ theories

Let `T` be an NTP₂ theory, `𝕄` a monster model of `T`, and `M` a small elementary submodel. Let `a`,
`b`, `b'` and `c` be finite tuples such that `b` and `b'` have the same type over `M`, the type of
`b'` over `M` and `a` does not fork over `M`, and the type of `c` over `M`, `a` and `b` does not
fork over `M`. Then there is a tuple `c'` with
* `tp(c' / M a) = tp(c / M a)` and `tp(c' b' / M) = tp(c b / M)`;
* the type of `c'` over `M`, `a` and `b'` does not fork over `M`.

This is a theorem of P. Simon, *On amalgamation in NTP₂ theories and generically simple generics*,
Notre Dame J. Form. Log. 61 (2020), 233–243, Corollary 2.3, for models as base sets. The proof
follows that paper, except that one Morley sequence is replaced by a pair of tuples over a larger
model (`FirstOrder.Language.ForkIndep.exists_isModelSet_coheirIndep`).

* `FirstOrder.Language.exists_realize_of_isIndiscernibleSeq`,
  `FirstOrder.Language.exists_realize_of_forkIndep_left`: we may replace the parameters `b` in a
  nonforking formula `φ(x; a) ∧ ψ(x; b)` by conjugates `b'` if the type of `a` over `M`, `b` and
  `b'` does not fork over `M`. The second theorem is the independence theorem of I. Ben Yaacov and
  A. Chernikov (*An independence theorem for NTP₂ theories*, J. Symb. Log. 79 (2014), 135–153,
  Theorem 3.3), for models and for formulas.
* `FirstOrder.Language.exists_realize_of_conjOver`: if `φ(x; a)` does not fork over `M`, and `b` is
  a conjugate of `a` over `M` whose type over `M` and `a` does not fork over `M`, then
  `φ(x; a) ∧ φ(x; b)` does not fork over `M`. This is Proposition 2.1 in the paper of Simon.
* `FirstOrder.Language.exists_realize_of_forkIndep_right`: the statement of
  `FirstOrder.Language.exists_realize_of_forkIndep_left` if, instead, the type of `b'` over `M` and
  `a` does not fork over `M`. This is a case of Theorem 2.2 there.
* `FirstOrder.Language.ForkIndep.exists_conjOver`: **the amalgamation theorem**.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type w} [L.Structure 𝕄] {κ : Cardinal.{w}}
  [BigMonster L κ 𝕄] [RegularUncountable κ] {M : Set 𝕄} [IsModelSet L M] [SmallerThan κ M]
  {α : Type u₁} {β : Type u₂} {γ : Type u₃}

include κ

omit [IsModelSet L M] in
/-- **A pair of tuples over a larger model.** Let the type of `b` over `M` and `a` not fork over
`M`. Then there are a small model `N` that contains `M` and `a`, a conjugate `c` of `b` over `M` and
`a`, and a tuple `b₀` such that
* `b₀` and `c` have the same type over `N`;
* the type of `b₀` over `N` and `c` is finitely satisfiable in `N`;
* the type of `c` over `N` and `b₀` does not fork over `M`.
This is true in every theory and for every small set `M`. -/
theorem ForkIndep.exists_isModelSet_coheirIndep [SmallerThan κ α] [SmallerThan κ β] {a : α → 𝕄}
    {b : β → 𝕄} (h : L.ForkIndep M (range b) (range a)) :
    ∃ (N : Set 𝕄) (c b₀ : β → 𝕄), IsModelSet L N ∧ SmallerThan κ N ∧ M ∪ range a ⊆ N ∧
      L.ConjOver (M ∪ range a) b c ∧ L.ConjOver N c b₀ ∧ L.CoheirIndep N (range b₀) (range c) ∧
      L.ForkIndep M (range c) (N ∪ range b₀) := by
  -- We build an increasing sequence of models `N n` that contain `M` and `a`, and conjugates `c n`
  -- of `b` such that `c n` belongs to `N (n + 1)`, the tuples `c n` and `c (n + 1)` have the same
  -- type over `N n`, and the type of `c n` over `N n` does not fork over `M`.
  let X := {p : Set 𝕄 × (β → 𝕄) // IsModelSet L p.1 ∧ SmallerThan κ p.1 ∧ M ⊆ p.1 ∧
    L.ForkIndep M (range p.2) p.1}
  have step {A : Set 𝕄} [SmallerThan κ A] {d : β → 𝕄} (hd : L.ForkIndep M (range d) A) :
      ∃ q : X, M ∪ A ∪ range d ⊆ q.1.1 ∧ L.ConjOver (M ∪ A) d q.1.2 := by
    obtain ⟨N, hN, hNκ, hsub⟩ := exists_isModelSet_superset (L := L) (κ := κ) (M ∪ A ∪ range d)
    obtain ⟨σ, hσ, hi⟩ := hd.exists_fixes (forkSmall_isIdealAt M) N
    rw [← range_comp] at hi
    exact ⟨⟨(N, σ ∘ d), hN, hNκ, subset_union_left.trans (subset_union_left.trans hsub),
      hi.mono_right subset_union_right⟩, hsub, σ, hσ, rfl⟩
  obtain ⟨p₀, hp₀, hbp₀⟩ := step h
  have step' (p : X) : ∃ q : X, p.1.1 ∪ range p.1.2 ⊆ q.1.1 ∧ L.ConjOver p.1.1 p.1.2 q.1.2 := by
    have := p.2.2.1
    obtain ⟨q, hq, hpq⟩ := step p.2.2.2.2
    exact ⟨q, (union_subset_union_left _ subset_union_right).trans hq, hpq.mono subset_union_right⟩
  choose f hf using step'
  let p : ℕ → X := fun n => Nat.rec p₀ (fun _ q => f q) n
  let N : ℕ → Set 𝕄 := fun n => (p n).1.1
  let c : ℕ → β → 𝕄 := fun n => (p n).1.2
  have hN (n : ℕ) : IsModelSet L (N n) := (p n).2.1
  have hNκ (n : ℕ) : SmallerThan κ (N n) := (p n).2.2.1
  have hMN (n : ℕ) : M ⊆ N n := (p n).2.2.2.1
  have hfork (n : ℕ) : L.ForkIndep M (range (c n)) (N n) := (p n).2.2.2.2
  have hsucc (n : ℕ) : N n ∪ range (c n) ⊆ N (n + 1) := (hf (p n)).1
  have hmono : Monotone N := monotone_nat_of_le_succ fun n => subset_union_left.trans (hsucc n)
  have hconj {n k : ℕ} (hnk : n ≤ k) : L.ConjOver (N n) (c n) (c k) := by
    induction k, hnk using Nat.le_induction with
    | base => exact .refl _ _
    | succ k hk ih => exact ih.trans ((hf (p k)).2.mono (hmono hk))
  have hcN (n : ℕ) : range (c n) ⊆ ⋃ n, N n :=
    (subset_union_right.trans (hsucc n)).trans (subset_iUnion N (n + 1))
  -- the limit of the sequence `c`
  have h𝒱 : ∀ᶠ x : β → 𝕄 in seqLimit c, ∀ i, x i ∈ ⋃ n, N n :=
    eventually_seqLimit 0 fun n _ i => hcN n (mem_range_self i)
  obtain ⟨c', hc'⟩ := exists_realizesLimit L (seqLimit c) (⋃ n, N n)
  obtain ⟨b₀, hb₀⟩ := exists_realizesLimit L (seqLimit c) ((⋃ n, N n) ∪ range c')
  have hc'n (n : ℕ) : L.ConjOver (N n) (c n) c' :=
    hc'.conjOver_of_eventually (subset_iUnion N n) (eventually_seqLimit n fun _ hk => hconj hk)
  have hb₀n (n : ℕ) : L.ConjOver (N n) (c n) b₀ := hb₀.conjOver_of_eventually
    ((subset_iUnion N n).trans subset_union_left) (eventually_seqLimit n fun _ hk => hconj hk)
  have hc'N : L.ForkIndep M (range c') (⋃ n, N n) := by
    refine IndepOf.iUnion_right hmono.directed_le fun n => ?_
    obtain ⟨σ, hσ, hσc⟩ := hc'n n
    have := (hfork n).image_left forkSmall_isInvariant (hσ.mono (union_subset (hMN n) Subset.rfl))
    rwa [← range_comp, hσc] at this
  refine ⟨⋃ n, N n, c', b₀, .iUnion_of_monotone hmono, inferInstance, ?_, ?_,
    hc'.conjOver (hb₀.mono subset_union_left), hb₀.coheirIndep h𝒱, ?_⟩
  · exact (subset_union_left.trans hp₀).trans (subset_iUnion N 0)
  · exact hbp₀.trans ((hc'n 0).mono (subset_union_left.trans hp₀))
  · rw [iUnion_union]
    refine IndepOf.iUnion_right
      (Monotone.directed_le fun _ _ h => union_subset_union_left _ (hmono h)) fun n => ?_
    refine hb₀.indepOf_right forkSmall_isInvariant (((hMN 0).trans (subset_iUnion N 0)).trans
      subset_union_left) subset_union_right ((subset_iUnion N n).trans subset_union_left)
      (eventually_seqLimit n fun k hk => ?_) fun X₀ hX₀ _ => eventually_seqLimit 0 fun k _ => ?_
    · rw [union_eq_self_of_subset_left (hMN n)]
      exact (hconj hk).symm.trans (hb₀n n)
    · exact (hc'N.mono_left hX₀).mono_right (union_subset (subset_iUnion N n) (hcN k))

omit [IsModelSet L M] in
/-- Suppose that the sequence `a'` is extracted from the sequence `a` over a set that contains `M`.
If for all subsequences of `a` certain entries form a tuple that is conjugate to `e` over `M`, then
the same entries of `a'` form such a tuple. -/
theorem IsExtraction.conjOver_of_forall [SmallerThan κ α] {D : Set 𝕄} {a a' : ℕ → γ → 𝕄}
    (h : L.IsExtraction D a a') (hMD : M ⊆ D) (q : α → ℕ × γ) {e : α → 𝕄}
    (he : ∀ g : ℕ → ℕ, StrictMono g → L.ConjOver M (fun i => a (g (q i).1) (q i).2) e) :
    L.ConjOver M (fun i => a' (q i).1 (q i).2) e := by
  refine conjOver_of_forall_realize fun n m φ f d hd hφ => ?_
  obtain ⟨g, hg, hφg⟩ := h.exists_strictMono_realize
    (φ.relabel (Sum.elim (Sum.inr ∘ q ∘ f) Sum.inl)) (fun i => hMD (hd i)) (by
      rw [Formula.realize_relabel, Sum.comp_elim]
      exact hφ)
  rw [Formula.realize_relabel, Sum.comp_elim] at hφg
  exact (((he g hg).comp f).realize_iff φ hd).1 hφg

omit [IsModelSet L M] in
/-- The first two members of an indiscernible sequence are also the first two members of an
indiscernible sequence in the reverse order. -/
theorem IsIndiscernibleSeq.exists_swap [SmallerThan κ γ] {a : ℕ → γ → 𝕄}
    (ha : L.IsIndiscernibleSeq M a) :
    ∃ a' : ℕ → γ → 𝕄, L.IsIndiscernibleSeq M a' ∧ a' 0 = a 1 ∧ a' 1 = a 0 := by
  -- we extend the sequence to the integers and reverse the order
  obtain ⟨e, he, hea⟩ := ha.exists_extend (I := ℤ) (g := Nat.cast) Nat.strictMono_cast
  refine ⟨fun i => e (1 - i), isIndiscernibleSeq_iff_sameTypeOver.2 fun n f f' hf hf' => ?_,
    by simpa using hea 1, by simpa using hea 0⟩
  obtain ⟨σ, hσ, h⟩ := he.exists_fixes (e := fun i : Fin n => (1 - f i : ℤ))
    (e' := fun i => (1 - f' i : ℤ)) fun i j => by
      have h₁ := hf.lt_iff_lt (a := j) (b := i)
      have h₂ := hf'.lt_iff_lt (a := j) (b := i)
      omega
  exact ConjOver.sameTypeOver ⟨σ, hσ, funext fun x => congrFun (h x.1) x.2⟩

omit κ [BigMonster L κ 𝕄] [RegularUncountable κ] [IsModelSet L M] [SmallerThan κ M] in
/-- For formulas `φ(x; y)` and `ψ(x; z)`, the formula `φ(x; y) ∧ ψ(x; z)`. -/
theorem Formula.exists_inf_sum (φ : L.Formula (γ ⊕ α)) (ψ : L.Formula (γ ⊕ β)) :
    ∃ θ : L.Formula (γ ⊕ (α ⊕ β)), ∀ (x : γ → 𝕄) (y : α → 𝕄) (z : β → 𝕄),
      θ.Realize (Sum.elim x (Sum.elim y z)) ↔
        φ.Realize (Sum.elim x y) ∧ ψ.Realize (Sum.elim x z) :=
  ⟨φ.relabel (Sum.map id Sum.inl) ⊓ ψ.relabel (Sum.map id Sum.inr), fun x y z => by
    simp only [Formula.realize_inf, Formula.realize_relabel, Sum.elim_comp_map, Sum.elim_comp_inl,
      Sum.elim_comp_inr, Function.comp_id]⟩

variable [Finite α] [Finite β] [Finite γ]

/-- Let `(bᵢ)` be a sequence that is indiscernible over the model `M` of an NTP₂ theory, and let the
type of `a` over `M`, `b₀` and `b₁` not fork over `M`. If `φ(x; a) ∧ ψ(x; b₀)` has a solution whose
type over `M` and the parameters does not fork over `M`, then so has `φ(x; a) ∧ ψ(x; b₁)`. -/
theorem exists_realize_of_isIndiscernibleSeq (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T]
    {φ : L.Formula (γ ⊕ α)} {ψ : L.Formula (γ ⊕ β)} {a : α → 𝕄} {b : ℕ → β → 𝕄}
    (hb : L.IsIndiscernibleSeq M b) (ha : L.ForkIndep M (range a) (range (b 0) ∪ range (b 1)))
    {x : γ → 𝕄} (h₁ : φ.Realize (Sum.elim x a)) (h₂ : ψ.Realize (Sum.elim x (b 0)))
    (hx : L.ForkIndep M (range x) (range a ∪ range (b 0))) :
    ∃ y : γ → 𝕄, φ.Realize (Sum.elim y a) ∧ ψ.Realize (Sum.elim y (b 1)) ∧
      L.ForkIndep M (range y) (range a ∪ range (b 1)) := by
  -- we may assume that the sequence without `b 0` is indiscernible over `M`, `b 0` and `a`
  obtain ⟨b', hb', hb'₀, hb'₁, hb'a⟩ : ∃ b' : ℕ → β → 𝕄, L.IsIndiscernibleSeq M b' ∧ b' 0 = b 0 ∧
      b' 1 = b 1 ∧ L.IsIndiscernibleSeq (M ∪ range (b 0) ∪ range a) fun i => b' (1 + i) := by
    have h := hb.tail 1
    rw [show Iio 1 = {0} from by ext; simp, entries_singleton] at h
    obtain ⟨σ, hσ, hσb⟩ := ForkIndep.exists_fixes_isIndiscernibleSeq (A := range a)
      ((ha.mono_base subset_union_left
        (union_subset_union_right _ subset_union_left)).mono_right subset_union_right) h
    refine ⟨fun i => σ ∘ b i, ?_, ?_, ?_, hσb⟩
    · have hσM : σ.Fixes M := hσ.mono (subset_union_left.trans subset_union_left)
      simpa only [hσM.image_eq] using hb.image σ
    · exact hσ.comp_eq fun i => .inl (.inr (mem_range_self i))
    · exact hσ.comp_eq fun i => .inr (mem_range_self i)
  rw [← hb'₀] at h₂ hx hb'a
  rw [← hb'₁]
  -- conjugates `a i` of `a` such that `a i, b' i, b' j` is conjugate to `a, b' 0, b' 1` for `i < j`
  have hσ (i : ℕ) : ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes M ∧ ∀ j, σ ∘ b' j = b' (i + j) :=
    hb'.exists_fixes fun j j' => (Nat.add_lt_add_iff_left).symm
  choose σ hσM hσb using hσ
  let d : ℕ → α ⊕ β → 𝕄 := fun i => Sum.elim (σ i ∘ a) (b' i)
  let q : (α ⊕ β) ⊕ β → ℕ × (α ⊕ β) := Sum.elim (fun i => (0, i)) fun i => (1, .inr i)
  have hd (g : ℕ → ℕ) (hg : StrictMono g) : L.ConjOver M (fun i => d (g (q i).1) (q i).2)
      (Sum.elim (Sum.elim a (b' 0)) (b' 1)) := by
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_lt (hg Nat.zero_lt_one)
    obtain ⟨τ, hτ, hτb⟩ := hb'a.conjOver 0 l
    have h₃ : τ ∘ a = a := hτ.comp_eq fun i => .inr (mem_range_self i)
    have h₄ : τ ∘ b' 0 = b' 0 := hτ.comp_eq fun i => .inl (.inr (mem_range_self i))
    have h₅ : σ (g 0) ∘ τ ∘ b' 1 = b' (g 1) := by
      rw [show τ ∘ b' 1 = b' (1 + l) from hτb, hσb, hl]
      congr 1
      omega
    refine ConjOver.symm ⟨(σ (g 0)).comp τ,
      (hσM _).comp (hτ.mono (subset_union_left.trans subset_union_left)), ?_⟩
    simp only [Equiv.comp_comp, Sum.comp_elim, h₃, h₄, h₅, hσb, Nat.add_zero]
    funext i
    rcases i with (i | i) | i <;> rfl
  -- an extracted sequence, moved such that it starts with `a, b' 0` and continues with `b' 1`
  obtain ⟨d', hd'⟩ := exists_isExtraction L d M
  obtain ⟨τ, hτ, hτd⟩ := hd'.conjOver_of_forall Subset.rfl q hd
  have hd'₀ : τ ∘ d' 0 = Sum.elim a (b' 0) := funext fun i => congrFun hτd (.inl i)
  have hd'₁ : τ ∘ d' 1 = Sum.elim (τ ∘ d' 1 ∘ Sum.inl) (b' 1) := funext fun i => by
    rcases i with i | i
    · rfl
    · exact congrFun hτd (.inr i)
  have hind : L.IsIndiscernibleSeq M fun i => τ ∘ d' i := by
    simpa only [hτ.image_eq] using hd'.isIndiscernibleSeq.image τ
  -- the chain condition for the formula `φ(x; y) ∧ ψ(x; z)`
  obtain ⟨θ, hθ⟩ := Formula.exists_inf_sum (𝕄 := 𝕄) φ ψ
  obtain ⟨y, hy₀, hy₁, hy⟩ := hind.exists_realize_forkIndep hT (φ := θ) (x₀ := x)
    (by rw [hd'₀]; exact (hθ _ _ _).2 ⟨h₁, h₂⟩) (by rw [hd'₀, Sum.elim_range]; exact hx)
  rw [hd'₀] at hy₀ hy
  rw [hd'₁] at hy₁ hy
  rw [Sum.elim_range, Sum.elim_range] at hy
  exact ⟨y, ((hθ _ _ _).1 hy₀).1, ((hθ _ _ _).1 hy₁).2,
    hy.mono_right (union_subset_union subset_union_left subset_union_right)⟩

/-- Let `b` and `b'` be conjugate over the model `M` of an NTP₂ theory, and let the type of `a` over
`M`, `b` and `b'` not fork over `M`. If `φ(x; a) ∧ ψ(x; b)` has a solution whose type over `M` and
the parameters does not fork over `M`, then so has `φ(x; a) ∧ ψ(x; b')`. -/
theorem exists_realize_of_forkIndep_left (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T]
    {φ : L.Formula (γ ⊕ α)} {ψ : L.Formula (γ ⊕ β)} {a : α → 𝕄} {b b' : β → 𝕄}
    (hb : L.ConjOver M b b') (ha : L.ForkIndep M (range a) (range b ∪ range b')) {x : γ → 𝕄}
    (h₁ : φ.Realize (Sum.elim x a)) (h₂ : ψ.Realize (Sum.elim x b))
    (hx : L.ForkIndep M (range x) (range a ∪ range b)) :
    ∃ y : γ → 𝕄, φ.Realize (Sum.elim y a) ∧ ψ.Realize (Sum.elim y b') ∧
      L.ForkIndep M (range y) (range a ∪ range b') := by
  -- a conjugate `b₁` of `b` whose type over `M`, `b` and `b'` is finitely satisfiable in `M`, such
  -- that the type of `a` over `M`, `b`, `b'` and `b₁` does not fork over `M`
  obtain ⟨ρ, hρ, hρi⟩ := IndepOf.exists_fixes (coheirSmall_isIdealAt M)
    (coheirIndep_empty (L := L) M (range b)) (range b ∪ range b')
  obtain ⟨σ, hσ, hσi⟩ := ha.exists_fixes (forkSmall_isIdealAt M) (ρ '' range b)
  have hσM : σ.Fixes M := hσ.mono subset_union_left
  have hσb : σ.Fixes (range b ∪ range b') := hσ.mono subset_union_right
  let b₁ : β → 𝕄 := σ.symm ∘ ρ ∘ b
  have hb₁ : L.ConjOver M b b₁ :=
    ⟨σ.symm.comp ρ, hσM.symm.comp (hρ.mono subset_union_left), Equiv.comp_comp _ _ _⟩
  have hi : L.CoheirIndep M (range b₁) (range b ∪ range b') := by
    have := hρi.image_of_fixes coheirSmall_isInvariant hσM.symm
    rwa [empty_union, hσb.symm.image_eq, ← range_comp, ← range_comp] at this
  have hai : L.ForkIndep M (range a) (range b ∪ range b' ∪ range b₁) := by
    have := hσi.image_of_fixes forkSmall_isInvariant hσM.symm
    rwa [Equiv.symm_image_image, image_union, hσb.symm.image_eq, ← range_comp, ← range_comp]
      at this
  -- we replace `b` by `b₁`, and then `b₁` by `b'`
  obtain ⟨s, hs, hs₀, hs₁⟩ :=
    CoheirIndep.exists_isCoheirSeq (hi.mono_right subset_union_left) hb₁
  obtain ⟨t, ht, ht₀, ht₁⟩ :=
    CoheirIndep.exists_isCoheirSeq (hi.mono_right subset_union_right) (hb.symm.trans hb₁)
  obtain ⟨t', ht', ht'₀, ht'₁⟩ := ht.isIndiscernibleSeq.exists_swap
  rw [ht₁] at ht'₀
  rw [ht₀] at ht'₁
  obtain ⟨y, hy₁, hy₂, hy⟩ := exists_realize_of_isIndiscernibleSeq hT hs.isIndiscernibleSeq
    (by
      rw [hs₀, hs₁]
      exact hai.mono_right (union_subset_union_left _ subset_union_left))
    h₁ (by rwa [hs₀]) (by rwa [hs₀])
  rw [hs₁] at hy₂ hy
  obtain ⟨y', hy'₁, hy'₂, hy'⟩ := exists_realize_of_isIndiscernibleSeq hT ht'
    (by
      rw [ht'₀, ht'₁, union_comm]
      exact hai.mono_right (union_subset_union_left _ subset_union_right))
    hy₁ (by rwa [ht'₀]) (by rwa [ht'₀])
  rw [ht'₁] at hy'₂ hy'
  exact ⟨y', hy'₁, hy'₂, hy'⟩

omit [Finite β] in
/-- Let `a` and `b` be conjugate over the model `M` of an NTP₂ theory, and let the type of `b` over
`M` and `a` not fork over `M`. If `φ(x; a)` has a solution whose type over `M` and `a` does not fork
over `M`, then `φ(x; a) ∧ φ(x; b)` has a solution whose type over `M`, `a` and `b` does not fork
over `M`. See P. Simon, *On amalgamation in NTP₂ theories and generically simple generics*, Notre
Dame J. Form. Log. 61 (2020), 233–243, Proposition 2.1. -/
theorem exists_realize_of_conjOver (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T] {φ : L.Formula (γ ⊕ α)}
    {a b : α → 𝕄} (hab : L.ConjOver M a b) (hb : L.ForkIndep M (range b) (range a)) {x : γ → 𝕄}
    (h : φ.Realize (Sum.elim x a)) (hx : L.ForkIndep M (range x) (range a)) :
    ∃ y : γ → 𝕄, φ.Realize (Sum.elim y a) ∧ φ.Realize (Sum.elim y b) ∧
      L.ForkIndep M (range y) (range a ∪ range b) := by
  -- a model `N` that contains `M` and `a`, a conjugate `c` of `b` over `M` and `a`, and a tuple
  -- `b₀` as in the lemma above
  obtain ⟨N, c, b₀, hN, hNκ, hMN, ⟨τ, hτ, hτc⟩, hcb₀, hcoh, hfork⟩ :=
    hb.exists_isModelSet_coheirIndep
  have hMN' : M ⊆ N := subset_union_left.trans hMN
  have hτM : τ.Fixes M := hτ.mono subset_union_left
  have hτa : τ ∘ a = a := hτ.comp_eq fun i => .inr (mem_range_self i)
  obtain ⟨ρ, hρ, hρc⟩ := hab.trans ⟨τ, hτM, hτc⟩
  -- the pair `c, b₀` starts an indiscernible sequence, so that we can use the chain condition
  obtain ⟨s, hs, hs₀, hs₁⟩ := CoheirIndep.exists_isCoheirSeq hcoh hcb₀
  obtain ⟨y₁, h₁, h₂, hy₁⟩ := (hs.isIndiscernibleSeq.mono hMN').exists_realize_forkIndep hT
    (φ := φ) (x₀ := ρ ∘ x)
    (by
      rw [hs₀, ← hρc, ← ρ.realize_sumElim_symm, Equiv.symm_comp_comp]
      exact h)
    (by
      rw [hs₀, ← hρc, range_comp, range_comp]
      exact hx.image_of_fixes forkSmall_isInvariant hρ)
  rw [hs₀] at h₁ hy₁
  rw [hs₁] at h₂ hy₁
  -- we replace `b₀` by `a`
  obtain ⟨y₂, h₃, h₄, hy₂⟩ := exists_realize_of_forkIndep_left hT (b' := a)
    ((hcb₀.mono hMN').symm.trans (ConjOver.symm ⟨ρ, hρ, hρc⟩))
    (hfork.mono_right (union_subset subset_union_right
      ((subset_union_right.trans hMN).trans subset_union_left))) h₁ h₂ hy₁
  -- and we move `c` back to `b`
  refine ⟨τ.symm ∘ y₂, ?_, ?_, ?_⟩
  · rwa [τ.realize_sumElim_symm, hτa]
  · rwa [τ.realize_sumElim_symm, hτc]
  · have := hy₂.image_of_fixes forkSmall_isInvariant hτM.symm
    rwa [← hτc, ← hτa, ← union_comm, image_union, ← range_comp, ← range_comp, ← range_comp,
      Equiv.symm_comp_comp, Equiv.symm_comp_comp] at this

/-- Let `b` and `b'` be conjugate over the model `M` of an NTP₂ theory, and let the type of `b'`
over `M` and `a` not fork over `M`. If `φ(x; a) ∧ ψ(x; b)` has a solution whose type over `M` and
the parameters does not fork over `M`, then so has `φ(x; a) ∧ ψ(x; b')`. See P. Simon, *On
amalgamation in NTP₂ theories and generically simple generics*, Notre Dame J. Form. Log. 61 (2020),
233–243, Theorem 2.2. -/
theorem exists_realize_of_forkIndep_right (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T]
    {φ : L.Formula (γ ⊕ α)} {ψ : L.Formula (γ ⊕ β)} {a : α → 𝕄} {b b' : β → 𝕄}
    (hb : L.ConjOver M b b') (hb' : L.ForkIndep M (range b') (range a)) {x : γ → 𝕄}
    (h₁ : φ.Realize (Sum.elim x a)) (h₂ : ψ.Realize (Sum.elim x b))
    (hx : L.ForkIndep M (range x) (range a ∪ range b)) :
    ∃ y : γ → 𝕄, φ.Realize (Sum.elim y a) ∧ ψ.Realize (Sum.elim y b') ∧
      L.ForkIndep M (range y) (range a ∪ range b') := by
  -- a conjugate `b₁` of `b'` over `M` and `a` whose type over `M`, `a` and `b` does not fork
  obtain ⟨σ, hσ, hσi⟩ := hb'.exists_fixes (forkSmall_isIdealAt M) (range b)
  have hσM : σ.Fixes M := hσ.mono subset_union_left
  have hσa : σ ∘ a = a := hσ.comp_eq fun i => .inr (mem_range_self i)
  rw [← range_comp] at hσi
  -- left extension: a tuple `a₁` such that `a₁, b₁` is conjugate to `a, b` over `M`, and the type
  -- of both over `M`, `a` and `b` does not fork
  obtain ⟨ρ, hρ, hρb⟩ := hb.trans ⟨σ, hσM, rfl⟩
  obtain ⟨τ, hτ, hτi⟩ := ForkIndep.exists_fixes_left hT hσi (range (ρ ∘ a))
  rw [← range_comp] at hτi
  -- the lemma for conjugate tuples, for the formula `φ(x; y) ∧ ψ(x; z)`
  obtain ⟨θ, hθ⟩ := Formula.exists_inf_sum (𝕄 := 𝕄) φ ψ
  obtain ⟨y, hy₁, hy₂, hy⟩ := exists_realize_of_conjOver hT (φ := θ) (a := Sum.elim a b)
    (b := Sum.elim (τ ∘ ρ ∘ a) (σ ∘ b'))
    ⟨τ.comp ρ, (hτ.mono subset_union_left).comp hρ, by
      rw [Equiv.comp_comp, Sum.comp_elim, Sum.comp_elim, hρb,
        hτ.comp_eq fun i => .inr (mem_range_self i)]⟩
    (by rwa [Sum.elim_range, Sum.elim_range, union_comm])
    ((hθ _ _ _).2 ⟨h₁, h₂⟩) (by rwa [Sum.elim_range])
  -- we move `b₁` back to `b'`
  refine ⟨σ.symm ∘ y, ?_, ?_, ?_⟩
  · rw [σ.realize_sumElim_symm, hσa]
    exact ((hθ _ _ _).1 hy₁).1
  · rw [σ.realize_sumElim_symm]
    exact ((hθ _ _ _).1 hy₂).2
  · rw [Sum.elim_range, Sum.elim_range] at hy
    have := (hy.mono_right (union_subset_union subset_union_left subset_union_right)
      ).image_of_fixes forkSmall_isInvariant hσM.symm
    rwa [← hσa, image_union, ← range_comp, ← range_comp, ← range_comp, Equiv.symm_comp_comp,
      Equiv.symm_comp_comp] at this

omit κ [BigMonster L κ 𝕄] [RegularUncountable κ] [IsModelSet L M] [SmallerThan κ M]
  [Finite α] [Finite β] [Finite γ] in
/-- A formula `φ(x; y)` contains only finitely many of the variables `y`. -/
private theorem exists_fin_right (φ : L.Formula (γ ⊕ β)) :
    ∃ (k : ℕ) (g : Fin k → β) (φ' : L.Formula (γ ⊕ Fin k)), ∀ (x : γ → 𝕄) (d : β → 𝕄),
      φ'.Realize (Sum.elim x (d ∘ g)) ↔ φ.Realize (Sum.elim x d) := by
  obtain ⟨n, k, f, g, φ', -, -, h⟩ := φ.exists_fin_sum
  refine ⟨k, g, φ'.relabel (Sum.map f id), fun x d => ?_⟩
  rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]
  exact (h 𝕄 x d).symm

omit [IsModelSet L M] [Finite α] in
/-- Suppose that every formula with parameters from `M` and `b` that is true for `c` is also true
for `c'` if we replace `b` by `b'`. Then `b, c` and `b', c'` are conjugate over `M`. -/
private theorem conjOver_sumElim_of_forall_realize {b b' : β → 𝕄} {c c' : γ → 𝕄}
    (h : ∀ ψ : L.Formula (γ ⊕ (M ⊕ β)), ψ.Realize (Sum.elim c (Sum.elim (↑) b)) →
      ψ.Realize (Sum.elim c' (Sum.elim (↑) b'))) :
    L.ConjOver M (Sum.elim b c) (Sum.elim b' c') := by
  refine conjOver_of_forall_realize fun n m φ f d hd hφ => ?_
  let ψ : L.Formula (γ ⊕ (M ⊕ β)) := φ.relabel (Sum.elim
    (fun i => Sum.elim (fun j => Sum.inr (Sum.inr j)) Sum.inl (f i))
    fun i => Sum.inr (Sum.inl ⟨d i, hd i⟩))
  have hψ (x : γ → 𝕄) (y : β → 𝕄) : ψ.Realize (Sum.elim x (Sum.elim (↑) y)) ↔
      φ.Realize (Sum.elim (Sum.elim y x ∘ f) d) := by
    rw [Formula.realize_relabel, Sum.comp_elim]
    refine iff_of_eq (congrArg φ.Realize (congrArg₂ _ (funext fun i => ?_) rfl))
    simp only [Function.comp_apply]
    rcases f i with j | j <;> rfl
  exact (hψ _ _).1 (h ψ ((hψ _ _).2 hφ))

/-- **Amalgamation of nonforking types** over a model `M` of an NTP₂ theory. Let `b` and `b'` be
conjugate over `M`, let the type of `b'` over `M` and `a` not fork over `M`, and let the type of `c`
over `M`, `a` and `b` not fork over `M`. Then there is a tuple `c'` that is conjugate to `c` over
`M` and `a` such that `b'`, `c'` and `b`, `c` are conjugate over `M`, and the type of `c'` over `M`,
`a` and `b'` does not fork over `M`. See P. Simon, *On amalgamation in NTP₂ theories and generically
simple generics*, Notre Dame J. Form. Log. 61 (2020), 233–243, Corollary 2.3. -/
theorem ForkIndep.exists_conjOver (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T] {a : α → 𝕄} {b b' : β → 𝕄}
    {c : γ → 𝕄} (hc : L.ForkIndep M (range c) (range a ∪ range b)) (hb : L.ConjOver M b b')
    (hb' : L.ForkIndep M (range b') (range a)) :
    ∃ c' : γ → 𝕄, L.ForkIndep M (range c') (range a ∪ range b') ∧
      L.ConjOver M (Sum.elim a c) (Sum.elim a c') ∧
      L.ConjOver M (Sum.elim b c) (Sum.elim b' c') := by
  -- for one formula in each of the two types there is a solution
  have key (φ : L.Formula (γ ⊕ (M ⊕ α))) (ψ : L.Formula (γ ⊕ (M ⊕ β)))
      (hφ : φ.Realize (Sum.elim c (Sum.elim (↑) a)))
      (hψ : ψ.Realize (Sum.elim c (Sum.elim (↑) b))) :
      ∃ y : γ → 𝕄, φ.Realize (Sum.elim y (Sum.elim (↑) a)) ∧
        ψ.Realize (Sum.elim y (Sum.elim (↑) b')) ∧
        L.ForkIndep M (range y) (range a ∪ range b') := by
    -- we replace the parameters by finite tuples
    obtain ⟨k₁, g₁, φ', hφ'⟩ := exists_fin_right (𝕄 := 𝕄) φ
    obtain ⟨k₂, g₂, ψ', hψ'⟩ := exists_fin_right (𝕄 := 𝕄) ψ
    let pa : Fin k₁ ⊕ α → 𝕄 := Sum.elim (Sum.elim (↑) a ∘ g₁) a
    let pb (u : β → 𝕄) : Fin k₂ ⊕ β → 𝕄 := Sum.elim (Sum.elim (↑) u ∘ g₂) u
    have hφr (y : γ → 𝕄) : (φ'.relabel (Sum.map id Sum.inl)).Realize (Sum.elim y pa) ↔
        φ.Realize (Sum.elim y (Sum.elim (↑) a)) := by
      rw [Formula.realize_relabel, Sum.elim_comp_map, Sum.elim_comp_inl, Function.comp_id]
      exact hφ' _ _
    have hψr (y : γ → 𝕄) (u : β → 𝕄) :
        (ψ'.relabel (Sum.map id Sum.inl)).Realize (Sum.elim y (pb u)) ↔
          ψ.Realize (Sum.elim y (Sum.elim (↑) u)) := by
      rw [Formula.realize_relabel, Sum.elim_comp_map, Sum.elim_comp_inl, Function.comp_id]
      exact hψ' _ _
    have hpa : range pa = range (Sum.elim (↑) a ∘ g₁) ∪ range a := Sum.elim_range _ _
    have hpb (u : β → 𝕄) : range (pb u) = range (Sum.elim (↑) u ∘ g₂) ∪ range u :=
      Sum.elim_range _ _
    have hpa' : range pa ⊆ M ∪ range a :=
      hpa ▸ union_subset (range_subset_iff.2 (sumElim_comp_mem g₁)) subset_union_right
    have hpb' (u : β → 𝕄) : range (pb u) ⊆ M ∪ range u :=
      hpb u ▸ union_subset (range_subset_iff.2 (sumElim_comp_mem g₂)) subset_union_right
    obtain ⟨σ, hσ, hσb⟩ := hb
    have hb'a : L.ForkIndep M (M ∪ range b') (range a) :=
      ForkIndep.trans_left (forkIndep_of_subset Subset.rfl _) (by rwa [union_self])
    obtain ⟨y, hy₁, hy₂, hy⟩ := exists_realize_of_forkIndep_right hT (a := pa) (b := pb b)
      (b' := pb b') (x := c)
      ⟨σ, hσ, by rw [Sum.comp_elim, hσ.comp_sumElim_comp, hσb]⟩ (hb'a.mono (hpb' b') hpa')
      ((hφr c).2 hφ) ((hψr c b).2 hψ) (hc.mono Subset.rfl (union_subset
        (hpa'.trans (union_subset_union_right _ subset_union_left))
        ((hpb' b).trans (union_subset_union_right _ subset_union_right))))
    exact ⟨y, (hφr y).1 hy₁, (hψr y b').1 hy₂, hy.mono_right (union_subset_union
      (hpa ▸ subset_union_right) (hpb b' ▸ subset_union_right))⟩
  -- so there is an ultrafilter such that all formulas in the two types are true for almost all
  -- tuples, and the types of almost all tuples do not fork over `M`
  let 𝓕 : Filter (γ → 𝕄) :=
    { sets := {S | ∃ (φ : L.Formula (γ ⊕ (M ⊕ α))) (ψ : L.Formula (γ ⊕ (M ⊕ β))),
        φ.Realize (Sum.elim c (Sum.elim (↑) a)) ∧ ψ.Realize (Sum.elim c (Sum.elim (↑) b)) ∧
        ∀ y : γ → 𝕄, φ.Realize (Sum.elim y (Sum.elim (↑) a)) →
          ψ.Realize (Sum.elim y (Sum.elim (↑) b')) →
          L.ForkIndep M (range y) (range a ∪ range b') → y ∈ S}
      univ_sets := ⟨⊤, ⊤, Formula.realize_top.2 trivial, Formula.realize_top.2 trivial,
        fun _ _ _ _ => mem_univ _⟩
      sets_of_superset := fun ⟨φ, ψ, h₁, h₂, h⟩ hST =>
        ⟨φ, ψ, h₁, h₂, fun y hy hy' hi => hST (h y hy hy' hi)⟩
      inter_sets := fun ⟨φ, ψ, h₁, h₂, h⟩ ⟨φ', ψ', h₁', h₂', h'⟩ =>
        ⟨φ ⊓ φ', ψ ⊓ ψ', Formula.realize_inf.2 ⟨h₁, h₁'⟩, Formula.realize_inf.2 ⟨h₂, h₂'⟩,
          fun y hy hy' hi => ⟨h y (Formula.realize_inf.1 hy).1 (Formula.realize_inf.1 hy').1 hi,
            h' y (Formula.realize_inf.1 hy).2 (Formula.realize_inf.1 hy').2 hi⟩⟩ }
  have hne : 𝓕.NeBot := ⟨fun h => by
    obtain ⟨φ, ψ, h₁, h₂, h⟩ := Filter.empty_mem_iff_bot.2 h
    obtain ⟨y, hy, hy', hi⟩ := key φ ψ h₁ h₂
    exact h y hy hy' hi⟩
  have hle : (Ultrafilter.of 𝓕 : Filter (γ → 𝕄)) ≤ 𝓕 := Ultrafilter.of_le 𝓕
  -- a tuple that realizes the limit type
  obtain ⟨c', hc'⟩ := exists_realizesLimit L (Ultrafilter.of 𝓕) (M ∪ (range a ∪ range b'))
  refine ⟨c', ?_, conjOver_sumElim_of_forall_realize fun φ hφ => ?_,
    conjOver_sumElim_of_forall_realize fun ψ hψ => ?_⟩
  · rw [← empty_union (range c')]
    refine hc'.indepOf_left subset_union_left (empty_subset _) subset_union_right
      fun X₀ hX₀ _ => hle ⟨⊤, ⊤, Formula.realize_top.2 trivial, Formula.realize_top.2 trivial,
        fun y _ _ hi => ?_⟩
    obtain rfl := subset_empty_iff.1 hX₀
    change L.ForkIndep M (∅ ∪ range y) _
    rwa [empty_union]
  · refine (hc'.realize_iff φ ?_).2 (hle ⟨φ, ⊤, hφ, Formula.realize_top.2 trivial,
      fun y hy _ _ => hy⟩)
    rintro (i | i)
    exacts [.inl i.2, .inr (.inl (mem_range_self i))]
  · refine (hc'.realize_iff ψ ?_).2 (hle ⟨⊤, ψ, Formula.realize_top.2 trivial, hψ,
      fun y _ hy _ => hy⟩)
    rintro (i | i)
    exacts [.inl i.2, .inr (.inr (mem_range_self i))]

end FirstOrder.Language
