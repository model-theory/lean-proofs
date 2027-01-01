module

public import Formalized.P0054.Defs
import Formalized.Common.FiniteBlock
import Formalized.P0054.Realizations

/-!
# The Morley product of two invariant types

Let `U` be a saturated structure, let `A` be a small subset, and let `p(x)` and `q(y)` be global
types that are invariant over `A`.

* `FirstOrder.Language.GlobalType.IsInvariant.existsUnique_isMorleyProduct`: there is exactly one
  global type `p ⊗ q`.
* `FirstOrder.Language.GlobalType.IsMorleyProduct.isInvariant`: it is invariant over `A`.
* `FirstOrder.Language.GlobalType.IsMorleyProduct.realizes`: let `C` be a small set that contains
  `A`. If `(a, b)` realizes `p ⊗ q` over `C`, then `b` realizes `q` over `C`, and `a` realizes `p`
  over `C` and `b`.
-/

public section

universe u v w

open Cardinal Filter P0054

namespace FirstOrder.Language.GlobalType

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {κ : Cardinal.{w}} {α β : Type}
  {p : L.GlobalType U α} {q : L.GlobalType U β} {r : L.GlobalType U (α ⊕ β)} {A : Set U}

/-- The definition of the Morley product for formulas whose parameters are indexed by any finite
type. -/
theorem IsMorleyProduct.contains_iff (hr : r.IsMorleyProduct A p q) {δ : Type} [Finite δ]
    (φ : L.Formula ((α ⊕ β) ⊕ δ)) {d : δ → U} {b : β → U}
    (hb : q.Realizes (A ∪ Set.range d) b) :
    r.Contains φ d ↔ p.Contains (φ.relabel (Equiv.sumAssoc α β δ)) (Sum.elim b d) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin δ
  have h := hr n (φ.relabel (Sum.map id e)) (d ∘ e.symm) b
    (by rwa [e.symm.surjective.range_comp])
  have h1 : r.Contains (φ.relabel (Sum.map id e)) (d ∘ e.symm) ↔ r.Contains φ d :=
    contains_congr fun x => by
      rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_assoc, e.symm_comp_self]
      rfl
  rw [← h1, h]
  refine contains_congr fun x => ?_
  simp only [Formula.realize_relabel]
  refine iff_of_eq (congrArg _ ?_)
  funext z
  rcases z with (z | z) | z <;> simp

/-- Tuples that realize an invariant type over `A` and the finite tuples `c` and `c'` of the same
type over `A` have the same type over `A` together with these tuples. -/
theorem IsInvariant.sameTypeOver_sumElim (hq : q.IsInvariant A) {n : ℕ} {c c' : Fin n → U}
    (h : L.SameTypeOver A c c') {b b' : β → U} (hb : q.Realizes (A ∪ Set.range c) b)
    (hb' : q.Realizes (A ∪ Set.range c') b') :
    L.SameTypeOver A (Sum.elim b c) (Sum.elim b' c') := by
  intro θ
  have key {c : Fin n → U} {b : β → U} (hb : q.Realizes (A ∪ Set.range c) b) :
      θ.Realize (Sum.elim (Sum.elim b c) fun m : A => (m : U)) ↔
        q.Contains (θ.relabel (Equiv.sumAssoc β (Fin n) A)) (Sum.elim c fun m : A => (m : U)) := by
    rw [hb.realize_iff _ _ (by
      rintro (k | m)
      · exact Or.inr ⟨k, rfl⟩
      · exact Or.inl m.2), Formula.realize_relabel]
    refine iff_of_eq (congrArg _ ?_)
    funext z
    rcases z with (z | z) | z <;> rfl
  rw [key hb, key hb']
  exact hq.contains_iff _ (P0054.sameTypeOver_sumElim h fun m => m.2)

/-- A set with fewer than `κ` elements, together with the entries of a finite tuple, has fewer than
`κ` elements. -/
theorem _root_.Cardinal.mk_union_range_lt (hκ : ℵ₀ < κ) {C : Set U} (hC : #C < κ) {δ : Type*}
    [Countable δ] (d : δ → U) : #(C ∪ Set.range d : Set U) < κ :=
  (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le hC
    ((Set.countable_range d).le_aleph0.trans_lt hκ))

/-- The Morley product of two invariant types is invariant. -/
theorem IsMorleyProduct.isInvariant [Finite β] (hU : L.IsSaturated κ U) (hκ : ℵ₀ < κ) (hA : #A < κ)
    (hp : p.IsInvariant A) (hq : q.IsInvariant A) (hr : r.IsMorleyProduct A p q) :
    r.IsInvariant A := by
  intro n φ c c' h
  obtain ⟨b, hb⟩ := exists_realizes hU hκ.le (lift_mk_lt_of_finite hκ.le)
    (mk_union_range_lt hκ hA c) q
  obtain ⟨b', hb'⟩ := exists_realizes hU hκ.le (lift_mk_lt_of_finite hκ.le)
    (mk_union_range_lt hκ hA c') q
  rw [hr n φ c b hb, hr n φ c' b' hb']
  exact hp.contains_iff _ (hq.sameTypeOver_sumElim h hb hb')

/-- There is at most one Morley product. -/
theorem IsMorleyProduct.eq [Finite β] (hU : L.IsSaturated κ U) (hκ : ℵ₀ < κ) (hA : #A < κ)
    {r r' : L.GlobalType U (α ⊕ β)} (hr : r.IsMorleyProduct A p q)
    (hr' : r'.IsMorleyProduct A p q) : r = r' := by
  have key : r.formulas = r'.formulas := by
    ext φ
    obtain ⟨n, c, χ, -, hχ⟩ := φ.exists_fin_realize_iff
    have h (r : L.GlobalType U (α ⊕ β)) : φ ∈ r.formulas ↔ r.Contains χ c :=
      mem_congr fun x => by rw [contains_iff_realize]; exact hχ U x id
    obtain ⟨b, hb⟩ := exists_realizes hU hκ.le (lift_mk_lt_of_finite hκ.le)
      (mk_union_range_lt hκ hA c) q
    rw [h, h, hr n χ c b hb, hr' n χ c b hb]
  cases r
  cases r'
  congr

/-- **Existence and uniqueness of the Morley product** of two global types that are invariant over
the small set `A`. -/
theorem IsInvariant.existsUnique_isMorleyProduct [Finite α] [Finite β] (hU : L.IsSaturated κ U)
    (hκ : ℵ₀ < κ) (hA : #A < κ) (hp : p.IsInvariant A) (hq : q.IsInvariant A) :
    ∃! r : L.GlobalType U (α ⊕ β), r.IsMorleyProduct A p q := by
  classical
  -- realizations `b F` of `q` over `A ∪ F`, and `a F` of `p` over `A ∪ F` and `b F`
  have hF (F : Finset U) : #(A ∪ F : Set U) < κ :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le hA (F.finite_toSet.mk_lt_aleph0.trans hκ))
  choose b hb using fun F : Finset U =>
    exists_realizes hU hκ.le (lift_mk_lt_of_finite hκ.le) (hF F) q
  choose a ha using fun F : Finset U => exists_realizes hU hκ.le (lift_mk_lt_of_finite hκ.le)
    (mk_union_range_lt hκ (hF F) (b F)) p
  refine existsUnique_of_exists_of_unique
    ⟨limit (.of atTop) fun F => Sum.elim (a F) (b F), fun n φ c b' hb' => ?_⟩
    fun r r' hr hr' => hr.eq hU hκ hA hr'
  · let ψ := φ.relabel (Equiv.sumAssoc α β (Fin n))
    have h1 : ∀ᶠ F : Finset U in atTop, (φ.Realize (Sum.elim (Sum.elim (a F) (b F)) c) ↔
        p.Contains ψ (Sum.elim b' c)) := by
      filter_upwards [eventually_ge_atTop (Set.finite_range c).toFinset] with F hcF
      have hc (k : Fin n) : c k ∈ (F : Set U) := hcF (by simp)
      have hsub : A ∪ Set.range c ⊆ A ∪ F :=
        Set.union_subset_union_right _ (Set.range_subset_iff.2 hc)
      rw [(hp.contains_iff ψ (hq.sameTypeOver_sumElim (.refl _ _) hb' ((hb F).mono hsub))),
        (ha F).realize_iff ψ _ (by
          rintro (k | k)
          · exact Or.inr ⟨k, rfl⟩
          · exact Or.inl (Or.inr (hc k))), Formula.realize_relabel]
      refine iff_of_eq (congrArg _ ?_)
      funext z
      rcases z with (z | z) | z <;> rfl
    rw [contains_limit, eventually_congr (h1.filter_mono (Ultrafilter.of_le _))]
    exact eventually_const

/-- **Realizations of the Morley product.** Let `C` be a small set that contains `A`. If the pair
`s` realizes `p ⊗ q` over `C`, then its second part realizes `q` over `C`, and its first part
realizes `p` over `C` and the second part. -/
theorem IsMorleyProduct.realizes [Finite α] [Finite β] (hU : L.IsSaturated κ U) (hκ : ℵ₀ < κ)
    (hr : r.IsMorleyProduct A p q) {C : Set U} (hAC : A ⊆ C) (hC : #C < κ) {s : α ⊕ β → U}
    (hs : r.Realizes C s) : q.Realizes C (s ∘ Sum.inr) ∧
      p.Realizes (C ∪ Set.range (s ∘ Sum.inr)) (s ∘ Sum.inl) := by
  have h1 : q.Realizes C (s ∘ Sum.inr) := by
    rw [realizes_iff_forall_fin]
    intro n φ c hc hφ
    have hsub : A ∪ Set.range c ⊆ C := Set.union_subset hAC (Set.range_subset_iff.2 hc)
    obtain ⟨b, hb⟩ := exists_realizes hU hκ.le (lift_mk_lt_of_finite hκ.le) hC q
    obtain ⟨a, ha⟩ := exists_realizes hU hκ.le (lift_mk_lt_of_finite hκ.le)
      (mk_union_range_lt hκ hC b) p
    have h : r.Contains (φ.relabel (Sum.map Sum.inr id)) c := by
      rw [hr n _ c b (hb.mono hsub), ha.realize_iff _ _ (by
        rintro (k | k)
        · exact Or.inr ⟨k, rfl⟩
        · exact Or.inl (hc k)), Formula.realize_relabel, Formula.realize_relabel]
      convert (hb.realize_iff φ c hc).1 hφ using 1
      funext z
      rcases z with z | z <;> rfl
    have := (hs.realize_iff _ c hc).1 h
    rwa [Formula.realize_relabel, Sum.elim_comp_map] at this
  refine ⟨h1, realizes_union_range fun δ _ θ d hd hθ => ?_⟩
  have hsub : A ∪ Set.range d ⊆ C := Set.union_subset hAC (Set.range_subset_iff.2 hd)
  have h2 : r.Contains (θ.relabel (Equiv.sumAssoc α β δ).symm) d := by
    rw [hr.contains_iff _ (h1.mono hsub)]
    refine (contains_congr fun x => ?_).1 hθ
    rw [Formula.realize_relabel, Formula.realize_relabel]
    refine iff_of_eq (congrArg _ ?_)
    funext z
    rcases z with z | z | z <;> rfl
  have := (hs.realize_iff _ d hd).1 h2
  rw [Formula.realize_relabel] at this
  convert this using 1
  funext z
  rcases z with z | z | z <;> rfl

end FirstOrder.Language.GlobalType
