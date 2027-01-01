module

public import Formalized.Common.Hyperimaginary.Calculus
public import Formalized.P0036.Residue

/-!
# Imaginaries of rank one and derivations

Let `K` be an algebraically closed field of characteristic zero such that the ring `K[ε]` of dual
numbers is a monster model. Let `k` be a small algebraically closed subfield of `K`. Every
derivation `d` of `K` that vanishes on `k` gives the automorphism
`σ_d : x + yε ↦ x + (y + d(x))ε` of `K[ε]` over `k[ε]`. The main result is as follows:

Let `c` be an imaginary whose type over `k[ε]` has U-rank at most `1`. Then `σ_d(c) = c` for all
these derivations `d`.

In this file it is stated without the word "rank", as a theorem on imaginaries that are moved
(`P0036.exists_of_not_fixedByShifts`). The statement with the U-rank is in
`Formalized.P0036.Imaginaries`.

The proof is as follows. Suppose that some `σ_d` moves `c`. The `σ_d` with a derivation `d` that
vanishes on the residues of a representative of `c` fix `c`. We add these residues to `k` one after
the other. So there are a small algebraically closed field `k₁ ⊇ k` and an element `t` of `K` such
that some derivation over `k₁` moves `c`, but the derivations over `k₁` with `d(t) = 0` do not. Let
`r` be the residue of `t`, which is an imaginary.

* The type of `c` over `k₁[ε]` and `r` has rank at least `1`, because `c` has infinitely many
  conjugates `σ_{qd}(c)` over `k₁[ε]` and `r`, for the rational numbers `q`.
* The type of `c` over `k₁[ε]` and `r` forks over `k₁[ε]`. Otherwise consider an infinite sequence
  `t = t₀, t₁, …` that is algebraically independent over `k₁`. Then there is a conjugate `c'` of `c`
  over `k₁[ε]` that stands in the same relation to the residues of `t₀, t₁, …` as `c` to `r`. So
  `c'` is fixed by `σ_d` if `d(t₀) = 0` and also if `d(t₁) = 0`. Every derivation over `k₁` is the
  sum of two derivations with these properties. Therefore every `σ_d` fixes `c'`, and then also `c`.

So the type of `c` over `k₁[ε]` has rank at least `2`.
-/

@[expose] public section

universe l

open Cardinal FirstOrder FirstOrder.Language FirstOrder.Ring Set TrivSqZeroExt Hyperimaginary

namespace P0036

variable {K : Type (l + 1)} [Field K]

/-- The automorphisms `x + yε ↦ x + (y + d(x))ε` that are given by the derivations `d` that vanish
on `F` fix `c`. -/
def FixedByShifts (F : Set K)
    (c : Hyperimaginary.{0, 0, l + 1, l} Language.ring (DualNumber K)) : Prop :=
  ∀ d : Derivation ℤ K K, (∀ x ∈ F, d x = 0) → c.map (shift d) = c

variable {c : Hyperimaginary.{0, 0, l + 1, l} Language.ring (DualNumber K)} {k : Subfield K}

theorem FixedByShifts.mono {F F' : Set K} (h : FixedByShifts F c) (hF : F ⊆ F') :
    FixedByShifts F' c := fun d hd => h d fun x hx => hd x (hF hx)

/-- Let `g` be an automorphism over `k[ε]` that maps the residues of the members of `T` to residues
of members of `T'`. If the derivations over `k ∪ T` do not move `c`, then the derivations over
`k ∪ T'` do not move the image of `c` under `g`. -/
theorem FixedByShifts.map {g : DualNumber K ≃[Language.ring] DualNumber K} (hg : g.Fixes (pts k))
    {T T' : Set K} (hT : ∀ t ∈ T, (g (inl t)).fst ∈ T') (h : FixedByShifts (k ∪ T) c) :
    FixedByShifts (k ∪ T') (c.map g) := by
  intro d hd
  obtain ⟨d', h', hd'⟩ := exists_shift_conj hg (d := d) fun x hx => hd x (.inl hx)
  have hc : (c.map g).map (shift d) = (c.map (shift d')).map g := by
    rw [map_map, map_map]
    exact map_congr fun i => (h' _).symm
  rw [hc, h d']
  rintro x (hx | hx)
  · refine (hd' (inl x)).2 ?_
    rw [hg _ (inl_mem_pts hx), fst_inl]
    exact hd x (.inl hx)
  · exact (hd' (inl x)).2 (hd _ (.inr (hT x hx)))

/-- Let `u` and `v` be algebraically independent over `k`. If neither the derivations over `k` that
vanish at `u` nor those that vanish at `v` move `c`, then no derivation over `k` moves `c`. -/
theorem FixedByShifts.of_algebraicIndependent [CharZero K] {u v : K}
    (huv : AlgebraicIndependent k ![u, v]) (hu : FixedByShifts (k ∪ {u}) c)
    (hv : FixedByShifts (k ∪ {v}) c) : FixedByShifts k c := by
  intro d hd
  -- `d = e + (d - e)`, where `e` vanishes at `u` and `d - e` vanishes at `v`
  obtain ⟨e, he, he'⟩ := exists_derivation huv ![0, d v]
  have h₀ : e u = 0 := he' 0
  have h₁ : e v = d v := he' 1
  have h : c.map (shift d) = (c.map (shift (d - e))).map (shift e) := by
    rw [map_map]
    refine map_congr fun i => ?_
    change _ = shift e (shift (d - e) _)
    rw [← shift_add, add_sub_cancel]
  rw [h, hv, hu]
  · rintro x (hx | rfl)
    exacts [he x hx, h₀]
  · rintro x (hx | rfl)
    · rw [sub_apply, hd x hx, he x hx, sub_zero]
    · rw [sub_apply, h₁, sub_self]

section Monster

variable [IsAlgClosed K] [CharZero K]
  [BigMonster Language.ring Cardinal.univ.{l, l + 1} (DualNumber K)] [IsAlgClosed k] [Small.{l} k]

/-- Let `t` be an element outside of `k` such that the derivations over `k` that vanish at `t` do
not move `c`. If `c` is independent from the residue of `t` over `k[ε]`, then no derivation over `k`
moves `c`. -/
theorem fixedByShifts_of_independent {t : K} (ht : t ∉ k) (h : FixedByShifts (k ∪ {t}) c)
    (hind : Independent {c} (ofSet Language.ring (pts k))
      (ofSet Language.ring (pts k) ∪ {res (inl t)})) : FixedByShifts k c := by
  have := small_pts k
  -- a sequence of algebraically independent copies of `t`
  obtain ⟨u, hu₀, hu⟩ := exists_algebraicIndependent_seq aleph0_lt_univ (mk_lt_univ k)
    (univ_le_mk K) (transcendental_of_notMem ht)
  obtain ⟨σ, hσ, hdiv⟩ := hind _ inferInstance Subset.rfl
  have hθ (n : ℕ) : ∃ θ : K ≃+* K, (∀ x ∈ k, θ x = x) ∧ θ t = u n := by
    obtain ⟨θ, hθ, h⟩ := exists_ringEquiv (v := fun _ : Fin 1 => t) (w := fun _ => u n)
      (algebraicIndependent_unique_type_iff.2 (transcendental_of_notMem ht))
      (hu.comp _ (Function.injective_of_subsingleton fun _ : Fin 1 => n))
    exact ⟨θ, hθ, h 0⟩
  choose θ hθ hθt using hθ
  have hθS (n : ℕ) : FixesAll (mapEquiv (θ n)) (ofSet.{0, 0, l} Language.ring (pts k)) :=
    fixesAll_ofSet_iff.2 (mapEquiv_fixes (hθ n))
  have hθr (n : ℕ) : (res.{l + 1, l} (inl t : DualNumber K)).map (mapEquiv (θ n)) =
      res (inl (u n)) := by
    rw [map_res, res_eq_res, fst_mapEquiv, fst_inl, fst_inl, hθt]
  obtain ⟨τ, hτ⟩ := hdiv (fun n x => x.1.map (mapEquiv (θ n))) (by
    rintro ⟨x, hx | rfl⟩
    · exact hθS 0 x hx
    · exact (hθr 0).trans (by rw [hu₀])) fun n i j => by
      obtain ⟨η, hη, hηu⟩ := exists_ringEquiv (hu.comp _ i.injective) (hu.comp _ j.injective)
      have hηS : FixesAll (mapEquiv η) (ofSet.{0, 0, l} Language.ring (pts k)) :=
        fixesAll_ofSet_iff.2 (mapEquiv_fixes hη)
      refine ⟨mapEquiv η, hηS, ?_⟩
      rintro m ⟨x, hx | rfl⟩
      · change (x.map _).map _ = x.map _
        rw [hθS _ x hx, hθS _ x hx, hηS x hx]
      · change ((res (inl t)).map _).map _ = (res (inl t)).map _
        rw [hθr, hθr, map_res, res_eq_res, fst_mapEquiv, fst_inl, fst_inl]
        exact hηu m
  -- the automorphisms `g n` map the residue of `t` to that of `u n` and `c` to the same `c'`
  let g (n : ℕ) := (τ n).comp σ
  have hσr : (res.{l + 1, l} (inl t : DualNumber K)).map σ = res (inl t) :=
    hσ _ (.inr (.inr rfl))
  have hg (n : ℕ) : (g n).Fixes (pts k) := fixesAll_ofSet_iff.1
    ((hτ n).1.comp (hσ.mono subset_union_left))
  have hgt (n : ℕ) : (g n (inl t)).fst = u n := by
    have h₁ : (res.{l + 1, l} (inl t : DualNumber K)).map (g n) = res (inl (u n)) := by
      rw [map_comp, hσr, ← hθr]
      exact (hτ n).2.1 ⟨res (inl t), .inr rfl⟩
    rwa [map_res, res_eq_res, fst_inl] at h₁
  have hgc (n : ℕ) : c.map (g n) = c.map (g 0) := by
    rw [map_comp, map_comp]
    exact (hτ n).2.2 _ ⟨c, rfl, rfl⟩
  have key (n : ℕ) : FixedByShifts (k ∪ {u n}) (c.map (g 0)) := by
    rw [← hgc n]
    exact h.map (hg n) fun x hx => by rw [hx, hgt n]; rfl
  have hc' : FixedByShifts (k ∪ (∅ : Set K)) (c.map (g 0)) := by
    rw [union_empty]
    refine .of_algebraicIndependent (u := u 0) (v := u 1) ?_ (key 0) (key 1)
    have := hu.comp (Fin.val : Fin 2 → ℕ) Fin.val_injective
    convert this using 1
    funext i
    fin_cases i <;> rfl
  have := FixedByShifts.map (T := ∅) (T' := ∅) (hg 0).symm (fun _ h => h.elim) hc'
  rwa [map_symm_map, union_empty] at this

omit [IsAlgClosed k] in
/-- **Imaginaries that are moved by derivations.** Let `c` be an imaginary, and suppose that the
automorphism that is given by some derivation over `k` moves `c`. Then there are a small field
`k₁ ⊇ k` and an element `t` of `K` such that the type of `c` over `k₁[ε]` and the residue of `t`
forks over `k₁[ε]` and is not algebraic. The second statement is expressed by forking, too: there is
a small field `k₂` such that `c` is not independent from `k₂[ε]` over `k₁[ε]` and the residue of
`t`. So the type of `c` over `k[ε]` has rank at least `2`. -/
theorem exists_of_not_fixedByShifts (hc : c.IsImaginary) (hk : ¬ FixedByShifts k c) :
    ∃ (k₁ k₂ : Subfield K) (t : K), Small.{l} k₁ ∧ Small.{l} k₂ ∧ k ≤ k₁ ∧
      ¬ Independent {c} (ofSet Language.ring (pts k₁))
        (ofSet Language.ring (pts k₁) ∪ {res (inl t)}) ∧
      ¬ Independent {c} (ofSet Language.ring (pts k₁) ∪ {res (inl t)})
        (ofSet Language.ring (pts k₂)) := by
  -- derivations that vanish on the residues of a representative do not move `c`
  have hrep : FixedByShifts (k ∪ range fun i => (c.rep i).fst) c := fun d hd =>
    (map_congr (τ := .refl _ _) fun i => shift_eq_self_iff.2 (hd _ (.inr ⟨i, rfl⟩))).trans
      c.map_refl
  -- we add these residues one after the other
  obtain ⟨T, hT, t, h₁, h₂⟩ : ∃ T : Set K, T.Finite ∧ ∃ t, ¬ FixedByShifts (k ∪ T) c ∧
      FixedByShifts (k ∪ insert t T) c := by
    by_contra! hno
    have hall (T : Set K) (hT : T.Finite) : ¬ FixedByShifts (k ∪ T) c := by
      induction T, hT using Set.Finite.induction_on with
      | empty => rwa [union_empty]
      | insert _ hs ih => exact hno _ hs _ ih
    have := hc.1
    exact hall _ (finite_range _) hrep
  let k₁ := FieldClosure.fclSubfield K (k ∪ T)
  have hsub : (k ∪ T : Set K) ⊆ k₁ := (FieldClosure.fcl K).le_closure _
  have := hT.to_subtype
  have : Small.{l} k₁ := small_iff_mk_lt_univ.2 (FieldClosure.mk_fclSubfield_lt aleph0_lt_univ
    (small_iff_mk_lt_univ.1 inferInstance))
  have := small_pts k₁
  have hk₁ : ¬ FixedByShifts k₁ c := fun h => h₁ fun d hd => h d fun x hx =>
    derivation_eq_zero_of_mem_fclSubfield hd hx
  have hk₁t : FixedByShifts (k₁ ∪ {t}) c := h₂.mono <| union_subset
    ((subset_union_left.trans hsub).trans subset_union_left) <| insert_subset_iff.2
      ⟨.inr rfl, (subset_union_right.trans hsub).trans subset_union_left⟩
  have ht : t ∉ k₁ := fun ht => hk₁ (hk₁t.mono (union_subset Subset.rfl
    (singleton_subset_iff.2 ht)))
  -- a small field `k₂` such that the automorphisms over `k₂[ε]` fix `c`
  obtain ⟨k₂, _, _, -, hk₂⟩ := exists_subfield {c} ∅
  have := small_pts k₂
  have hk₂ (σ : DualNumber K ≃[Language.ring] DualNumber K)
      (hσ : FixesAll σ (ofSet.{0, 0, l} Language.ring (pts k₂))) : c.map σ = c :=
    hk₂ σ (fixesAll_ofSet_iff.1 hσ) c rfl
  refine ⟨k₁, k₂, t, inferInstance, inferInstance, subset_union_left.trans hsub, fun hind =>
    hk₁ (fixedByShifts_of_independent ht hk₁t hind), fun hind => ?_⟩
  obtain ⟨σ, hσ, hdiv⟩ := hind _ inferInstance Subset.rfl
  rw [image_singleton, hk₂ σ (hσ.mono subset_union_right)] at hdiv
  have hfin := BigMonster.isMonster.finite_orbit_of_notDivides hdiv hc (fun σ hσ => hσ c rfl)
    fun σ hσ => hk₂ σ (hσ.mono subset_union_right)
  -- but the multiples of a derivation that moves `c` give infinitely many conjugates
  obtain ⟨d, hd, hdc⟩ : ∃ d : Derivation ℤ K K, (∀ x ∈ k₁, d x = 0) ∧ c.map (shift d) ≠ c := by
    by_contra! hno
    exact hk₁ hno
  refine infinite_orbit_shift hdc (hfin.subset ?_)
  rintro _ ⟨q, rfl⟩
  refine ⟨shift ((q : K) • d), fixesAll_union.2
    ⟨fixesAll_ofSet_iff.2 (shift_fixes fun x hx => ?_), ?_⟩, rfl⟩
  · rw [smul_apply, hd x hx, smul_zero]
  · rintro _ rfl
    rw [map_res, res_eq_res, fst_shift]

end Monster

end P0036
