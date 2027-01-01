module

public import Formalized.P0054.Commute
import Formalized.Common.FiniteBlock
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Morley sequences paired with convergent sequences

Let `p` be generically stable over the small set `A`, and let `b₀, b₁, …` be tuples whose types over
`U` converge to a global type `q`. Let `a₀, a₁, …` be a Morley sequence of `p` over `A` and all
entries of the `bᵢ`.

* `FirstOrder.Language.GlobalType.IsGenericallyStable.eventually_not_realize`: let `D(x, y, z)` be a
  formula over `A` and `n` a number such that, for a Morley sequence `e₀, e₁, …` of `p` over `A`, no
  `x`, `y`, `z` satisfy `D(x, y, z)` and `D(e₀, y, z), …, D(eₙ₋₁, y, z)`. Then, for every `c`, the
  formula `D(aᵢ, bᵢ, c)` is true for only finitely many `i`.
* `FirstOrder.Language.GlobalType.IsMorleyProduct.eventually_realize`: the types of the pairs
  `(aᵢ, bᵢ)` converge to the Morley product `p ⊗ q`.

The second theorem is Lemma 5.2 of G. Conant, K. Gannon and J. E. Hanson, *Generically stable
Keisler measures*, arXiv:2608.24605v2, for classical logic, and the first one is the claim in its
proof. The proof by induction on `n` is the one of the source in a slightly different form; it is
described in `Formalized.P0054`.
-/

public section

universe u v w

open Cardinal Filter P0054

namespace FirstOrder.Language

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {κ : Cardinal.{w}} {α β : Type}

/-- The truth value of a formula whose variables have been renamed. -/
private theorem realize_relabel_iff {ι ι' : Type*} {φ : L.Formula ι} {f : ι → ι'} {v : ι' → U}
    {w : ι → U} (h : ∀ x, v (f x) = w x) : (φ.relabel f).Realize v ↔ φ.Realize w := by
  rw [Formula.realize_relabel]
  exact iff_of_eq (congrArg _ (funext h))

namespace GlobalType

variable {p : L.GlobalType U α} {q : L.GlobalType U β} {A : Set U}

/-- Let `p` be generically stable over `A`. Let `D(x, y, z)` be a formula over `A` such that no `x`,
`y`, `z` satisfy `D(x, y, z)` and `D(e₀, y, z), …, D(eₙ₋₁, y, z)`, if `e₀, e₁, …` is a Morley
sequence of `p` over `A`. Let the types of the tuples `b₀, b₁, …` converge to `q`, and let
`a₀, a₁, …` be a Morley sequence of `p` over `A` and all entries of the `bᵢ`. Then `D(aᵢ, bᵢ, c)` is
true for only finitely many `i`, for every tuple `c`. In the formal statement `w` stands for the
pair `y, z`. -/
theorem IsGenericallyStable.eventually_not_realize [Finite α] [Finite β] (hU : L.IsSaturated κ U)
    (hκ : ℵ₀ < κ) (hA : #A < κ) (hp : p.IsGenericallyStable A) (n : ℕ) :
    ∀ {γ : Type} [Finite γ] (D : L.Formula (α ⊕ ((β ⊕ γ) ⊕ A))),
      (∀ e : ℕ → α → U, p.IsMorleySequence A e → ∀ (x : α → U) (w : β ⊕ γ → U),
        D.Realize (Sum.elim x (Sum.elim w fun c => (c : U))) →
          ∃ j < n, ¬ D.Realize (Sum.elim (e j) (Sum.elim w fun c => (c : U)))) →
      ∀ (a : ℕ → α → U) (b : ℕ → β → U),
        p.IsMorleySequence (A ∪ Set.range (Function.uncurry b)) a →
        (∀ φ ∈ q.formulas, ∀ᶠ i in atTop, φ.Realize (Sum.elim (b i) id)) →
        ∀ c : γ → U, ∀ᶠ i in atTop,
          ¬ D.Realize (Sum.elim (a i) (Sum.elim (Sum.elim (b i) c) fun c => (c : U))) := by
  induction n with
  | zero =>
    intro γ _ D hD a b ha hb c
    refine .of_forall fun i hi => ?_
    obtain ⟨j, hj, -⟩ := hD a (isMorleySequence_mono ha Set.subset_union_left) _ _ hi
    exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    intro γ _ D hD a₀ b₀ ha₀ hb₀ c
    by_contra hcon
    -- pass to a subsequence
    obtain ⟨a, b, ha, hb, hab⟩ : ∃ (a : ℕ → α → U) (b : ℕ → β → U),
        p.IsMorleySequence (A ∪ Set.range (Function.uncurry b)) a ∧
        (∀ φ ∈ q.formulas, ∀ᶠ i in atTop, φ.Realize (Sum.elim (b i) id)) ∧
        ∀ i, D.Realize (Sum.elim (a i) (Sum.elim (Sum.elim (b i) c) fun c => (c : U))) := by
      obtain ⟨g, hg, hgD⟩ := extraction_of_frequently_atTop (P := fun i =>
        D.Realize (Sum.elim (a₀ i) (Sum.elim (Sum.elim (b₀ i) c) fun c => (c : U)))) hcon
      refine ⟨a₀ ∘ g, b₀ ∘ g, isMorleySequence_mono (isMorleySequence_comp ha₀ hg)
        (Set.union_subset_union_right _ ?_),
        fun φ hφ => hg.tendsto_atTop.eventually (hb₀ φ hφ), hgD⟩
      rintro _ ⟨⟨i, k⟩, rfl⟩
      exact ⟨(g i, k), rfl⟩
    have haA : p.IsMorleySequence A a :=
      isMorleySequence_mono ha Set.subset_union_left
    -- the formula `ψ(x; x̄)`: some `w` satisfies `D(x, w)` and all `D(x̄ⱼ, w)`
    let ψ : L.Formula (α ⊕ ((Fin n × α) ⊕ A)) := Formula.iExs (β ⊕ γ)
      (D.relabel (Sum.elim (fun k => .inl (.inl k))
          (Sum.elim .inr fun m => .inl (.inr (.inr m)))) ⊓
        Formula.iInf fun j : Fin n => D.relabel (Sum.elim (fun k => .inl (.inr (.inl (j, k))))
          (Sum.elim .inr fun m => .inl (.inr (.inr m)))))
    have hψ (x : α → U) (y : Fin n × α → U) :
        ψ.Realize (Sum.elim x (Sum.elim y fun c => (c : U))) ↔ ∃ w : β ⊕ γ → U,
          D.Realize (Sum.elim x (Sum.elim w fun c => (c : U))) ∧
          ∀ j, D.Realize (Sum.elim (fun k => y (j, k)) (Sum.elim w fun c => (c : U))) := by
      rw [Formula.realize_iExs]
      refine exists_congr fun w => ?_
      rw [Formula.realize_inf, Formula.realize_iInf]
      exact and_congr (realize_relabel_iff (by rintro (x | x | x) <;> rfl))
        (forall_congr' fun j => realize_relabel_iff (by rintro (x | x | x) <;> rfl))
    have hd : ¬ p.Contains ψ (Sum.elim (fun z : Fin n × α => a z.1 z.2) fun c => (c : U)) := by
      rw [(haA n).realize_iff ψ _ (by
        rintro (⟨j, k⟩ | m)
        · exact Or.inr ⟨j, j.2, k, rfl⟩
        · exact Or.inl m.2), hψ]
      rintro ⟨w, h0, h⟩
      obtain ⟨j, hj, hj'⟩ := hD a haA _ _ h0
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hj' (h ⟨j, hj⟩)
      · exact hj' h0
    obtain ⟨H, N, hHd, hH⟩ := hp.exists_formula_bound hU hκ hA ψ hd
    -- copies `c' t` of `c`
    let ρ : Fin N → ℕ → ℕ := fun t i => (N + 1) * i + if Even i then 0 else (t : ℕ)
    have hρ (t : Fin N) : StrictMono (ρ t) := by
      refine strictMono_nat_of_lt_succ fun i => ?_
      have := t.2
      simp only [ρ, mul_add, mul_one]
      split_ifs <;> omega
    have hc (t : Fin N) : ∃ c' : γ → U, ∀ i, D.Realize
        (Sum.elim (a (ρ t i)) (Sum.elim (Sum.elim (b i) c') fun c => (c : U))) := by
      have hB : #(A ∪ Set.range (Function.uncurry b) : Set U) < κ :=
        (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le hA
          ((Set.countable_range _).le_aleph0.trans_lt hκ))
      obtain ⟨c', hc'⟩ := hU.exists_sameType_sumElim hκ.le
        (lift_mk_sum_lt hκ.le (lift_mk_lt_of_countable hκ) (lift_lt.2 hB))
        (lift_mk_lt_of_finite hκ.le)
        ((isInvariant_mono hp.1 Set.subset_union_left).sameTypeOver_of_isMorleySequence ha
          (isMorleySequence_comp ha (hρ t))) c
      refine ⟨c', fun i => ?_⟩
      have key := hc' (D.relabel (Sum.elim (fun k => .inl (.inl (i, k)))
        (Sum.elim (Sum.elim (fun k => .inl (.inr ⟨b i k, Or.inr ⟨(i, k), rfl⟩⟩)) .inr)
          fun m : A => .inl (.inr ⟨m, Or.inl m.2⟩))))
      rw [realize_relabel_iff (w := Sum.elim (a i)
          (Sum.elim (Sum.elim (b i) c) fun m : A => (m : U)))
          (by rintro (x | (x | x) | x) <;> rfl),
        realize_relabel_iff (w := Sum.elim (a (ρ t i))
          (Sum.elim (Sum.elim (b i) c') fun m : A => (m : U)))
          (by rintro (x | (x | x) | x) <;> rfl)] at key
      exact key.1 (hab i)
    choose c' hc' using hc
    let c₁ : Fin N × γ → U := fun z => c' z.1 z.2
    -- the formula `Ξ(y, z̄)`: some `x̄` with `H(x̄)` satisfies all `D(x̄ⱼ, y, z̄ₜ)`
    let Ξ : L.Formula ((β ⊕ (Fin N × γ)) ⊕ A) := Formula.iExs (Fin n × α)
      (H.relabel (Sum.elim .inr fun m => .inl (.inr m)) ⊓
        Formula.iInf fun s : Fin n × Fin N => D.relabel (Sum.elim (fun k => .inr (s.1, k))
          (Sum.elim (Sum.elim (fun k => .inl (.inl (.inl k)))
            fun k => .inl (.inl (.inr (s.2, k)))) fun m => .inl (.inr m))))
    have hΞ (w : β ⊕ (Fin N × γ) → U) : Ξ.Realize (Sum.elim w fun m : A => (m : U)) ↔
        ∃ x : Fin n × α → U, H.Realize (Sum.elim x fun m : A => (m : U)) ∧
          ∀ s : Fin n × Fin N, D.Realize (Sum.elim (fun k => x (s.1, k)) (Sum.elim
            (Sum.elim (fun k => w (.inl k)) fun k => w (.inr (s.2, k))) fun m : A => (m : U))) := by
      rw [Formula.realize_iExs]
      refine exists_congr fun w => ?_
      rw [Formula.realize_inf, Formula.realize_iInf]
      exact and_congr (realize_relabel_iff (by rintro (x | x) <;> rfl))
        (forall_congr' fun j => realize_relabel_iff (by rintro (x | (x | x) | x) <;> rfl))
    -- the formula `D'(x, y, z̄)`: all `D(x, y, z̄ₜ)` are true, but not `Ξ(y, z̄)`
    let D' : L.Formula (α ⊕ ((β ⊕ (Fin N × γ)) ⊕ A)) :=
      (Formula.iInf fun t : Fin N => D.relabel (Sum.elim .inl
        (Sum.elim (Sum.elim (fun k => .inr (.inl (.inl k))) fun k => .inr (.inl (.inr (t, k))))
          fun m => .inr (.inr m)))) ⊓ (Ξ.relabel .inr).not
    have hD' (x : α → U) (w : β ⊕ (Fin N × γ) → U) :
        D'.Realize (Sum.elim x (Sum.elim w fun m : A => (m : U))) ↔
          (∀ t : Fin N, D.Realize (Sum.elim x (Sum.elim
            (Sum.elim (fun k => w (.inl k)) fun k => w (.inr (t, k))) fun m : A => (m : U)))) ∧
          ¬ Ξ.Realize (Sum.elim w fun m : A => (m : U)) := by
      rw [Formula.realize_inf, Formula.realize_iInf, Formula.realize_not]
      exact and_congr (forall_congr' fun t =>
        realize_relabel_iff (by rintro (x | (x | x) | x) <;> rfl))
        (not_congr (realize_relabel_iff (by rintro (x | x) <;> rfl)))
    have h2k : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
      tendsto_atTop_mono (fun k => show k ≤ 2 * k by omega) tendsto_id
    have h2k' : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
      tendsto_atTop_mono (fun k => show k ≤ 2 * k + 1 by omega) tendsto_id
    -- the induction hypothesis for `D'` and the members of even index
    have key : ∀ᶠ k in atTop, ¬ D'.Realize (Sum.elim (a ((N + 1) * (2 * k)))
        (Sum.elim (Sum.elim (b (2 * k)) c₁) fun m : A => (m : U))) := by
      refine ih D' (fun e he x w hw => ?_) (fun k => a ((N + 1) * (2 * k))) (fun k => b (2 * k))
        ?_ (fun φ hφ => ?_) c₁
      · by_contra! h
        refine ((hD' x w).1 hw).2 ((hΞ w).2 ⟨fun z => e z.1 z.2, ?_, fun s =>
          ((hD' _ w).1 (h s.1 s.1.2)).1 s.2⟩)
        have := (hp.1.sameTypeOver_of_isMorleySequence haA he)
          (H.relabel (Sum.map (fun z : Fin n × α => ((z.1 : ℕ), z.2)) id))
        rw [Formula.realize_relabel, Formula.realize_relabel, Sum.elim_comp_map,
          Sum.elim_comp_map] at this
        exact this.1 hHd
      · refine isMorleySequence_mono (isMorleySequence_comp ha
          (g := fun k => (N + 1) * (2 * k)) fun i j hij => ?_) (Set.union_subset_union_right _ ?_)
        · exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.succ_pos N)
        · rintro _ ⟨⟨i, k⟩, rfl⟩
          exact ⟨(2 * i, k), rfl⟩
      · exact h2k.eventually (hb φ hφ)
    have h1 : ∀ᶠ k in atTop, Ξ.Realize
        (Sum.elim (Sum.elim (b (2 * k)) c₁) fun m : A => (m : U)) := by
      refine key.mono fun k hk => by_contra fun h => hk ((hD' _ _).2 ⟨fun t => ?_, h⟩)
      have := hc' t (2 * k)
      simpa [ρ] using this
    have h2 : ∀ᶠ i in atTop, Ξ.Realize (Sum.elim (Sum.elim (b i) c₁) fun m : A => (m : U)) := by
      let Ξ' : L.Formula (β ⊕ U) := Ξ.relabel
        (Sum.elim (Sum.map id c₁) fun m : A => .inr (m : U))
      have hΞ' (i : ℕ) : Ξ'.Realize (Sum.elim (b i) id) ↔
          Ξ.Realize (Sum.elim (Sum.elim (b i) c₁) fun m : A => (m : U)) :=
        realize_relabel_iff (by rintro ((x | x) | x) <;> rfl)
      rcases q.mem_or_not_mem Ξ' with h | h
      · exact (hb _ h).mono fun i hi => (hΞ' i).1 hi
      · obtain ⟨k, hk, hk'⟩ :=
          (h1.and (h2k.eventually (hb _ h))).exists
        exact absurd ((hΞ' _).2 hk) (Formula.realize_not.1 hk')
    obtain ⟨k, hk⟩ := (h2k'.eventually h2).exists
    obtain ⟨x, hx, hxD⟩ := (hΞ _).1 hk
    obtain ⟨t, ht, hn⟩ := hH (fun t => a ((N + 1) * (2 * k + 1) + t))
      (isMorleySequence_comp haA fun i j hij => Nat.add_lt_add_left hij _) x hx
    refine hn ((hψ _ _).2 ⟨Sum.elim (b (2 * k + 1)) (c' ⟨t, ht⟩), ?_, fun j => hxD (j, ⟨t, ht⟩)⟩)
    have := hc' ⟨t, ht⟩ (2 * k + 1)
    simpa [ρ] using this

/-- **Morley sequences paired with convergent sequences.** Let `p` be generically stable over `A`,
and let `r` be the Morley product `p ⊗ q`. Let `b₀, b₁, …` be tuples whose types converge to `q`,
and let `a₀, a₁, …` be a Morley sequence of `p` over `A` and all entries of the `bᵢ`. Then the types
of the pairs `(aᵢ, bᵢ)` converge to `r`. -/
theorem IsMorleyProduct.eventually_realize [Finite α] [Finite β] (hU : L.IsSaturated κ U)
    (hκ : ℵ₀ < κ) (hA : #A < κ) (hp : p.IsGenericallyStable A) {r : L.GlobalType U (α ⊕ β)}
    (hr : r.IsMorleyProduct A p q) {a : ℕ → α → U} {b : ℕ → β → U}
    (ha : p.IsMorleySequence (A ∪ Set.range (Function.uncurry b)) a)
    (hb : ∀ φ ∈ q.formulas, ∀ᶠ i in atTop, φ.Realize (Sum.elim (b i) id))
    {φ : L.Formula ((α ⊕ β) ⊕ U)} (hφ : φ ∈ r.formulas) :
    ∀ᶠ i in atTop, φ.Realize (Sum.elim (Sum.elim (a i) (b i)) id) := by
  -- only finitely many parameters `c` occur in the formula
  obtain ⟨n, c, χ, -, hχ⟩ := φ.exists_fin_realize_iff
  have hχ (x : α ⊕ β → U) : φ.Realize (Sum.elim x id) ↔ χ.Realize (Sum.elim x c) := hχ U x id
  have hrχ : r.Contains χ c := (mem_congr fun x => by rw [hχ, contains_iff_realize]).1 hφ
  have hB : #(A ∪ Set.range c : Set U) < κ :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le hA
      ((Set.finite_range c).mk_lt_aleph0.trans hκ))
  obtain ⟨b', hb'⟩ := exists_realizes hU hκ.le (lift_mk_lt_of_finite hκ.le) hB q
  -- the negation of the formula does not belong to `p`, when `y` is replaced by `b'`
  let ψ : L.Formula (α ⊕ ((β ⊕ Fin n) ⊕ A)) := (χ.relabel (Sum.elim
    (Sum.elim .inl fun k => .inr (.inl (.inl k))) fun k => .inr (.inl (.inr k)))).not
  have hψ (x : α → U) (y : β → U) :
      ψ.Realize (Sum.elim x (Sum.elim (Sum.elim y c) fun m : A => (m : U))) ↔
        ¬ χ.Realize (Sum.elim (Sum.elim x y) c) := by
    rw [Formula.realize_not]
    exact not_congr (realize_relabel_iff (by rintro ((x | x) | x) <;> rfl))
  have hd : ¬ p.Contains ψ (Sum.elim (Sum.elim b' c) fun m : A => (m : U)) := by
    rw [← contains_not]
    refine (contains_congr fun x => ?_).1 ((hr n χ c b' hb').1 hrχ)
    rw [Formula.realize_not, hψ, not_not]
    exact realize_relabel_iff (by rintro ((x | x) | x) <;> rfl)
  obtain ⟨H, N, hHd, hH⟩ := hp.exists_formula_bound hU hκ hA ψ hd
  have h1 := hp.eventually_not_realize (q := q) hU hκ hA N (H.relabel .inr ⊓ ψ)
    (fun e he x w hw => by
      rw [Formula.realize_inf, realize_relabel_iff (w := Sum.elim w fun m : A => (m : U))
        (by rintro (x | x) <;> rfl)] at hw
      obtain ⟨t, ht, h⟩ := hH e he w hw.1
      exact ⟨t, ht, fun h' => h (Formula.realize_inf.1 h').2⟩) a b ha hb c
  -- the formula `H(y; c)` belongs to `q`
  have h2 : ∀ᶠ i in atTop, H.Realize (Sum.elim (Sum.elim (b i) c) fun m : A => (m : U)) := by
    let H' : L.Formula (β ⊕ (Fin n ⊕ A)) := H.relabel (Equiv.sumAssoc β (Fin n) A)
    have hH' (y : β → U) : H'.Realize (Sum.elim y (Sum.elim c fun m : A => (m : U))) ↔
        H.Realize (Sum.elim (Sum.elim y c) fun m : A => (m : U)) :=
      realize_relabel_iff (by rintro ((x | x) | x) <;> rfl)
    have : q.Contains H' (Sum.elim c fun m : A => (m : U)) := by
      rw [hb'.realize_iff H' _ (by
        rintro (k | m)
        · exact Or.inr ⟨k, rfl⟩
        · exact Or.inl m.2), hH']
      exact hHd
    exact (hb _ this).mono fun i hi => (hH' _).1 ((contains_iff_realize _).1 hi)
  filter_upwards [h1, h2] with i h1 h2
  rw [Formula.realize_inf, realize_relabel_iff
    (w := Sum.elim (Sum.elim (b i) c) fun m : A => (m : U)) (by rintro (x | x) <;> rfl)] at h1
  rw [hχ]
  exact by_contra fun h => h1 ⟨h2, (hψ _ _).2 h⟩

end GlobalType

end FirstOrder.Language
