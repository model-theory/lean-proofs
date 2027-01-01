module

public import Formalized.P0092.LogOrder
public import Formalized.P0092.ModelDefs

/-!
# P0092: properties of the generators

Let `𝒯` be a tower of stages. In `Formalized.P0092.ModelDefs` we have defined the generators that
belong to the branches of the tower, and the hull of a set of branches. In this file we prove their
properties.

* `P0092.Tower.tuple_mem`: if finitely many branches have distinct leaves at the level `k`, then the
  values of their generators are, at almost all places `n`, the entries of one tuple in the set
  `Γ n` of the level `k`. All other results use only this property of the generators.
* `P0092.Tower.exists_le_iff`: whether the value of a term at some branches is at most the value of
  another term depends only on the leaves of the branches at some level.
* `P0092.Tower.exists_between_of_mem_hull`: if `a ≤ b`, where `a` is in the hull of `J` and `b` in
  the hull of `J'`, then some element of the hull of `J ∩ J'` lies between them.
* `P0092.Tower.exists_support`: a convex set that meets some hull has a *support*, that is, a finite
  set `r` such that the hull of `J` meets the convex set if and only if `r ⊆ J`.
* `P0092.Tower.countable_isLog`: only countably many real numbers are logarithms of elements of the
  hulls, to the base `B`, where `B` is the class of the sequence `0, 1, 2, …`.
-/

@[expose] public section

open Filter FirstOrder FirstOrder.Language FirstOrder.Arithmetic

namespace P0092

set_option linter.concreteInstances false

variable [Index]

/-! ### A nonstandard element of the ultrapower -/

/-- The element `B` of the ultrapower, the class of the identity, is larger than all numerals. -/
theorem natCast_lt_cls_id (k : ℕ) : (k : HyperNat) < cls fun n => n := by
  rw [← cls_natCast, cls_lt_cls]
  exact Index.le_atTop (eventually_gt_atTop k)

/-! ### Embeddings of models of Peano arithmetic -/

section Embedding

variable {M N : Type*} [Lₐ.Structure M] [Lₐ.Structure N] [M ⊨ paMinusTheory] [N ⊨ paMinusTheory]
  (f : M ↪[Lₐ] N)

omit [Index] in
/-- An embedding of models of Peano arithmetic is an embedding of ordered sets. -/
theorem embedding_le_iff {x y : M} : f x ≤ f y ↔ x ≤ y := by
  have h := f.map_rel (leSymb : Lₐ.Relations 2) ![x, y]
  simpa only [relMap_leSymb, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using h

omit [Index] in
/-- An embedding of models of Peano arithmetic respects the strict order. -/
theorem embedding_lt_iff {x y : M} : f x < f y ↔ x < y := by
  rw [← not_le, ← not_le, embedding_le_iff]

/-- An embedding of models of Peano arithmetic is a homomorphism of semirings. -/
def embeddingRingHom : M →+* N where
  toFun := f
  map_zero' := by simpa using! f.map_fun (zeroFunc : Lₐ.Functions 0) ![]
  map_one' := by simpa using! f.map_fun (oneFunc : Lₐ.Functions 0) ![]
  map_add' x y := by simpa using! f.map_fun (addFunc : Lₐ.Functions 2) ![x, y]
  map_mul' x y := by simpa using! f.map_fun (mulFunc : Lₐ.Functions 2) ![x, y]

omit [Index] in
/-- An embedding of models of Peano arithmetic respects standard powers. -/
theorem embedding_pow (x : M) (k : ℕ) : f (x ^ k) = f x ^ k :=
  map_pow (embeddingRingHom f) x k

omit [Index] in
/-- An embedding of models of Peano arithmetic respects numerals. -/
theorem embedding_natCast (k : ℕ) : f (k : M) = k :=
  map_natCast (embeddingRingHom f) k

omit [Index] in
/-- An embedding of models of Peano arithmetic respects logarithms. -/
theorem isLog_embedding_iff {B y : M} {r : ℝ} : IsLog (f B) (f y) r ↔ IsLog B y r := by
  simp only [IsLog, ← embedding_pow, embedding_le_iff]

end Embedding

namespace Tower

variable {𝒯 : Tower}

/-! ### The generators satisfy the conditions of all stages -/

/-- For every level `k`, the tower is regular up to the level `k` at almost all places. -/
theorem eventually_regularAt (k : ℕ) : ∀ᶠ n in 𝒰, 𝒯.RegularAt k n := by
  refine Filter.Eventually.and ?_ (((𝒯.good k).sub).and ?_)
  · filter_upwards [(𝒯.good k).thick 1 one_pos,
      Index.le_atTop (eventually_ge_atTop 1)] with n hn hn1
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : (𝒯.S k).dens n = 0 := by simp [Stage.dens, h]
    rw [h0] at hn
    exact absurd hn (not_le.2 (Real.rpow_pos_of_pos (by exact_mod_cast hn1) _))
  · exact (Set.finite_lt_nat k).eventually_all.2 fun j _ => (𝒯.step j).sect

/-- For every level `k`, the level `topLevel n` is at least `k` at almost all places `n`, and the
tower is regular up to the level `topLevel n` at the place `n`. -/
theorem eventually_topLevel (k : ℕ) :
    ∀ᶠ n in 𝒰, k ≤ 𝒯.topLevel n ∧ 𝒯.RegularAt (𝒯.topLevel n) n := by
  classical
  filter_upwards [eventually_regularAt (𝒯 := 𝒯) k,
    Index.le_atTop (eventually_ge_atTop k)] with n hn hkn
  exact ⟨Nat.le_findGreatest hkn hn, Nat.findGreatest_spec (P := (𝒯.RegularAt · n)) hkn hn⟩

/-- If the tower is regular up to the level `topLevel n` at the place `n`, then the chosen tuple
belongs to the set `Γ n` of this level. -/
theorem pick_mem {n : ℕ} (h : 𝒯.RegularAt (𝒯.topLevel n) n) :
    𝒯.pick n ∈ (𝒯.S (𝒯.topLevel n)).Γ n := by
  rw [pick, dite_eq_left h.1]
  exact h.1.choose_spec

/-- Let the tower be regular up to the level `topLevel n` at the place `n`, and let `k` be a level
that is not higher. If we choose a branch `s e` through every leaf `e` of the level `k`, then the
values of the generators of these branches form a tuple in the set `Γ n` of the level `k`. -/
theorem indicator_gen_mem {n : ℕ} (h : 𝒯.RegularAt (𝒯.topLevel n) n) {k : ℕ}
    (hk : k ≤ 𝒯.topLevel n) (s : ℕ → 𝒯.Br) (hs : ∀ e ∈ (𝒯.S k).E, (s e).1 k = e) :
    Finsupp.indicator (𝒯.S k).E (fun e _ => 𝒯.gen (s e) n) ∈ (𝒯.S k).Γ n := by
  classical
  induction hk using Nat.decreasingInduction generalizing s with
  | self =>
    have hz := pick_mem h
    have hbox := h.2.1 hz
    convert hz
    ext e
    rw [Finsupp.indicator_apply]
    split_ifs with he
    · rw [gen, hs e he]
    · refine (Finsupp.notMem_support_iff.1 fun h' => he ?_).symm
      exact (Finset.mem_finsupp_iff.1 hbox).1 h'
  | of_succ k hk ih =>
    -- a branch through every leaf of the level `k + 1`; for the leaves on the given branches we
    -- choose these branches
    have hs' : ∀ c, ∃ i : 𝒯.Br, (c ∈ (𝒯.S (k + 1)).E → i.1 (k + 1) = c) ∧
        ((s (𝒯.π k c)).1 (k + 1) = c → i = s (𝒯.π k c)) := fun c => by
      by_cases hc : (s (𝒯.π k c)).1 (k + 1) = c
      · exact ⟨_, fun _ => hc, fun _ => rfl⟩
      · by_cases hcE : c ∈ (𝒯.S (k + 1)).E
        · obtain ⟨i, hi⟩ := exists_branch hcE
          exact ⟨i, fun _ => hi, fun h => (hc h).elim⟩
        · exact ⟨s 0, fun h => (hcE h).elim, fun h => (hc h).elim⟩
    choose s' hs'E hs's using hs'
    have hx := h.2.2 k hk _ (ih s' fun c hc => hs'E c hc) (fun e => (s e).1 (k + 1))
      fun e he => ⟨((s e).2 (k + 1)).1, ((s e).2 k).2.trans (hs e he)⟩
    convert hx using 1
    ext e
    rw [Finsupp.indicator_apply, Finsupp.indicator_apply]
    split_ifs with he
    · have hπ : 𝒯.π k ((s e).1 (k + 1)) = e := ((s e).2 k).2.trans (hs e he)
      rw [Finsupp.indicator_of_mem ((s e).2 (k + 1)).1, hs's _ (by rw [hπ]), hπ]
    · rfl

/-- **The property of the generators.** Let `u` be a family of branches whose leaves at the level
`k` are distinct, as far as the branches are distinct. Then, at almost all places `n`, the values of
the generators of these branches are the entries of one tuple in the set `Γ n` of the level `k`. -/
theorem tuple_mem {ι : Type*} (k : ℕ) (u : ι → 𝒯.Br)
    (hu : ∀ a b, (u a).1 k = (u b).1 k → u a = u b) :
    ∀ᶠ n in 𝒰, ∃ y ∈ (𝒯.S k).Γ n, ∀ l, y ((u l).1 k) = 𝒯.gen (u l) n := by
  -- a branch through every leaf; for the leaves of the branches `u l` we choose these branches
  have hs : ∀ e, ∃ i : 𝒯.Br, (e ∈ (𝒯.S k).E → i.1 k = e) ∧
      ∀ l, (u l).1 k = e → i = u l := fun e => by
    by_cases h : ∃ l, (u l).1 k = e
    · obtain ⟨l, hl⟩ := h
      exact ⟨u l, fun _ => hl, fun l' hl' => hu _ _ (hl.trans hl'.symm)⟩
    · by_cases he : e ∈ (𝒯.S k).E
      · obtain ⟨i, hi⟩ := exists_branch he
        exact ⟨i, fun _ => hi, fun l hl => (h ⟨l, hl⟩).elim⟩
      · obtain ⟨i, -⟩ := exists_branch (𝒯 := 𝒯) (k := 0) (e := 0) (by simp [E_zero])
        exact ⟨i, fun h => (he h).elim, fun l hl => (h ⟨l, hl⟩).elim⟩
  choose s hsE hsu using hs
  filter_upwards [eventually_topLevel (𝒯 := 𝒯) k] with n hn
  refine ⟨_, indicator_gen_mem hn.2 hn.1 s hsE, fun l => ?_⟩
  rw [Finsupp.indicator_of_mem ((u l).2 k).1, hsu _ l rfl]

/-- The property of the generators in the form in which it is mostly used: what holds at almost all
places `n` for the entries of all tuples in `Γ n` holds for the values of the generators. -/
theorem eventually_gen {ι : Type*} (k : ℕ) (u : ι → 𝒯.Br)
    (hu : ∀ a b, (u a).1 k = (u b).1 k → u a = u b) {P : ℕ → (ι → ℕ) → Prop}
    (h : ∀ᶠ n in 𝒰, ∀ x ∈ (𝒯.S k).Γ n, P n fun l => x ((u l).1 k)) :
    ∀ᶠ n in 𝒰, P n fun l => 𝒯.gen (u l) n := by
  filter_upwards [h, tuple_mem k u hu] with n hn ⟨y, hy, hyu⟩
  simpa only [hyu] using hn y hy

/-- The generator of a branch belongs to the intervals of all leaves of the branch. -/
theorem gen_mem_leaf (k : ℕ) (i : 𝒯.Br) :
    ∀ᶠ n in 𝒰, (𝒯.S k).lo (i.1 k) n ≤ 𝒯.gen i n ∧ 𝒯.gen i n < (𝒯.S k).hi (i.1 k) n := by
  refine eventually_gen k (fun _ : Unit => i) (fun _ _ _ => rfl)
    (P := fun n v => (𝒯.S k).lo (i.1 k) n ≤ v () ∧ v () < (𝒯.S k).hi (i.1 k) n) ?_
  filter_upwards [(𝒯.good k).sub] with n hn x hx
  exact Finset.mem_Ico.1 ((Finset.mem_finsupp_iff.1 (hn hx)).2 _ (i.2 k).1)

/-- A generator is at least the left endpoint of the interval of every leaf of its branch. -/
theorem cls_lo_le_cls_gen (k : ℕ) (i : 𝒯.Br) : cls ((𝒯.S k).lo (i.1 k)) ≤ cls (𝒯.gen i) :=
  cls_le_cls.2 ((gen_mem_leaf k i).mono fun _ h => h.1)

/-- A generator is smaller than the right endpoint of the interval of every leaf of its branch. -/
theorem cls_gen_lt_cls_hi (k : ℕ) (i : 𝒯.Br) : cls (𝒯.gen i) < cls ((𝒯.S k).hi (i.1 k)) :=
  cls_lt_cls.2 ((gen_mem_leaf k i).mono fun _ h => h.2)

/-! ### Comparison of the values of two terms -/

/-- For two terms in `𝕋` and finitely many branches there is a step of the construction that treats
these two terms and after which the branches have distinct leaves. -/
theorem exists_step_separated {ι : Type*} [Finite ι] {s t : Term} (hs : s ∈ 𝒯.𝕋) (ht : t ∈ 𝒯.𝕋)
    (v : ι → 𝒯.Br) : ∃ k, (∀ a b, (v a).1 (k + 1) = (v b).1 (k + 1) → v a = v b) ∧
      Step 𝒯.𝕋 (𝒯.S k) (𝒯.π k) (𝒯.S (k + 1)) s t := by
  obtain ⟨k₀, hk₀⟩ := exists_separated v
  obtain ⟨k, hk, rfl, rfl⟩ := 𝒯.often s hs t ht k₀
  exact ⟨k, hk₀ (k + 1) (Nat.le_succ_of_le hk), 𝒯.step k⟩

/-- **Comparison is locally constant.** Let `v` be a finite family of branches. Whether the value of
the term `s` at some of these branches is at most the value of the term `t` at some of them depends
only on the leaves of the branches at some level `k`. The family `v` need not be injective, but we
compare it only with families `v'` in which the same entries are equal. -/
theorem exists_le_iff {ι : Type*} [Finite ι] {s t : Term} (hs : s ∈ 𝒯.𝕋) (ht : t ∈ 𝒯.𝕋)
    (ρ : Fin s.1 → ι) (ρ' : Fin t.1 → ι) (v : ι → 𝒯.Br) :
    ∃ k, ∀ v' : ι → 𝒯.Br, (∀ a b, v a = v b → v' a = v' b) → (∀ l, (v' l).1 k = (v l).1 k) →
      (cls (𝒯.ev s.2 (v' ∘ ρ)) ≤ cls (𝒯.ev t.2 (v' ∘ ρ')) ↔
        cls (𝒯.ev s.2 (v ∘ ρ)) ≤ cls (𝒯.ev t.2 (v ∘ ρ'))) := by
  obtain ⟨k, hsep, hstep⟩ := exists_step_separated hs ht v
  refine ⟨k + 1, fun v' hv' hk => ?_⟩
  have hsep' : ∀ a b, (v' a).1 (k + 1) = (v' b).1 (k + 1) → v' a = v' b := fun a b h =>
    hv' a b (hsep a b (by rw [← hk, ← hk, h]))
  rcases hstep.compare (fun l => (v (ρ l)).1 (k + 1)) (fun l => (v (ρ' l)).1 (k + 1))
    (fun l => ((v (ρ l)).2 _).1) (fun l => ((v (ρ' l)).2 _).1) with h | ⟨μ, _, -, -, h⟩
  · have key : ∀ w : ι → 𝒯.Br, (∀ a b, (w a).1 (k + 1) = (w b).1 (k + 1) → w a = w b) →
        (∀ l, (w l).1 (k + 1) = (v l).1 (k + 1)) →
          ¬ cls (𝒯.ev s.2 (w ∘ ρ)) ≤ cls (𝒯.ev t.2 (w ∘ ρ')) := fun w hw hwv => by
      rw [not_le, cls_lt_cls]
      refine eventually_gen (k + 1) w hw
        (P := fun n x => t.2 n (fun l => x (ρ' l)) < s.2 n fun l => x (ρ l)) ?_
      filter_upwards [h] with n hn x hx
      simpa only [hwv] using hn x hx
    exact iff_of_false (key v' hsep' hk) (key v hsep fun _ => rfl)
  · have key : ∀ w : ι → 𝒯.Br, (∀ a b, (w a).1 (k + 1) = (w b).1 (k + 1) → w a = w b) →
        (∀ l, (w l).1 (k + 1) = (v l).1 (k + 1)) →
          cls (𝒯.ev s.2 (w ∘ ρ)) ≤ cls (𝒯.ev t.2 (w ∘ ρ')) := fun w hw hwv => by
      refine cls_le_cls.2 (eventually_gen (k + 1) w hw
        (P := fun n x => s.2 n (fun l => x (ρ l)) ≤ t.2 n fun l => x (ρ' l)) ?_)
      filter_upwards [h] with n hn x hx
      simpa only [hwv] using (hn x hx).1.trans (hn x hx).2
    exact iff_of_true (key v' hsep' hk) (key v hsep fun _ => rfl)

/-- The strict form of `P0092.Tower.exists_le_iff`. -/
theorem exists_lt_iff {ι : Type*} [Finite ι] {s t : Term} (hs : s ∈ 𝒯.𝕋) (ht : t ∈ 𝒯.𝕋)
    (ρ : Fin s.1 → ι) (ρ' : Fin t.1 → ι) (v : ι → 𝒯.Br) :
    ∃ k, ∀ v' : ι → 𝒯.Br, (∀ a b, v a = v b → v' a = v' b) → (∀ l, (v' l).1 k = (v l).1 k) →
      (cls (𝒯.ev s.2 (v' ∘ ρ)) < cls (𝒯.ev t.2 (v' ∘ ρ')) ↔
        cls (𝒯.ev s.2 (v ∘ ρ)) < cls (𝒯.ev t.2 (v ∘ ρ'))) := by
  obtain ⟨k, hk⟩ := exists_le_iff ht hs ρ' ρ v
  exact ⟨k, fun v' hv' h => by rw [← not_le, ← not_le, hk v' hv' h]⟩

/-! ### Interpolation and supports -/

variable {J J' : Set 𝒯.Br} {a b : HyperNat}

/-- **Interpolation.** If `a ≤ b`, where `a` belongs to the hull of `J` and `b` to the hull of `J'`,
then some element of the hull of `J ∩ J'` lies between `a` and `b`. -/
theorem exists_between_of_mem_hull (ha : a ∈ 𝒯.hull J) (hb : b ∈ 𝒯.hull J') (hab : a ≤ b) :
    ∃ c ∈ 𝒯.hull (J ∩ J'), a ≤ c ∧ c ≤ b := by
  obtain ⟨s, hs, u, hu, rfl⟩ := ha
  obtain ⟨t, ht, u', hu', rfl⟩ := hb
  obtain ⟨k, hsep, hstep⟩ := exists_step_separated hs ht (Sum.elim u u')
  rcases hstep.compare (fun l => (u l).1 (k + 1)) (fun l => (u' l).1 (k + 1))
    (fun l => ((u l).2 _).1) (fun l => ((u' l).2 _).1) with h | ⟨μ, m, hμ, hm, h⟩
  · exact absurd hab (not_le.2 (cls_lt_cls.2 (eventually_gen (k + 1) (Sum.elim u u') hsep
      (P := fun n x => t.2 n (fun l => x (.inr l)) < s.2 n fun l => x (.inl l)) h)))
  · -- the common leaves belong to common branches
    have hα : ∀ l, ∃ j, (u j).1 (k + 1) = m l ∧ u j ∈ J ∩ J' := fun l => by
      obtain ⟨⟨j, hj⟩, ⟨j', hj'⟩⟩ := hm l
      have huu : u j = u' j' := hsep (.inl j) (.inr j') (hj.trans hj'.symm)
      exact ⟨j, hj, hu j, huu ▸ hu' j'⟩
    choose α hαm hαJ using hα
    have key := eventually_gen (k + 1) (Sum.elim u u') hsep
      (P := fun n x => s.2 n (fun l => x (.inl l)) ≤ μ.2 n (fun l => x (.inl (α l))) ∧
        μ.2 n (fun l => x (.inl (α l))) ≤ t.2 n fun l => x (.inr l)) (by
          simpa only [Sum.elim_inl, Sum.elim_inr, hαm] using h)
    exact ⟨cls (𝒯.ev μ.2 (u ∘ α)), ⟨μ, hμ, u ∘ α, hαJ, rfl⟩,
      cls_le_cls.2 (key.mono fun _ h => h.1), cls_le_cls.2 (key.mono fun _ h => h.2)⟩

/-- **Supports.** If a convex set `Q` contains an element of some hull, then there is a finite set
`r` of branches such that the hull of a set `J` meets `Q` if and only if `r ⊆ J`. -/
theorem exists_support {Q : Set HyperNat} (hQ : Q.OrdConnected)
    (h : (𝒯.hull Set.univ ∩ Q).Nonempty) :
    ∃ r : Finset 𝒯.Br, ∀ J : Set 𝒯.Br, (𝒯.hull J ∩ Q).Nonempty ↔ ↑r ⊆ J := by
  classical
  have hfin : ∀ J : Set 𝒯.Br, (𝒯.hull J ∩ Q).Nonempty →
      ∃ r : Finset 𝒯.Br, ↑r ⊆ J ∧ (𝒯.hull ↑r ∩ Q).Nonempty := by
    rintro J ⟨a, ha, haQ⟩
    obtain ⟨r, hr, har⟩ := exists_finset_of_mem_hull ha
    exact ⟨r, hr, a, har, haQ⟩
  have hinter : ∀ J J' : Set 𝒯.Br, (𝒯.hull J ∩ Q).Nonempty → (𝒯.hull J' ∩ Q).Nonempty →
      (𝒯.hull (J ∩ J') ∩ Q).Nonempty := by
    rintro J J' ⟨a, ha, haQ⟩ ⟨b, hb, hbQ⟩
    rcases le_total a b with hab | hab
    · obtain ⟨c, hc, hac, hcb⟩ := exists_between_of_mem_hull ha hb hab
      exact ⟨c, hc, hQ.out haQ hbQ ⟨hac, hcb⟩⟩
    · obtain ⟨c, hc, hbc, hca⟩ := exists_between_of_mem_hull hb ha hab
      exact ⟨c, Set.inter_comm J' J ▸ hc, hQ.out hbQ haQ ⟨hbc, hca⟩⟩
  -- take a set with the smallest number of elements
  obtain ⟨r₀, -, hr₀⟩ := hfin _ h
  obtain ⟨r, hr, hmin⟩ := WellFounded.has_min (measure Finset.card).wf
    {r : Finset 𝒯.Br | (𝒯.hull ↑r ∩ Q).Nonempty} ⟨r₀, hr₀⟩
  refine ⟨r, fun J => ⟨fun hJ => ?_, fun hrJ => ?_⟩⟩
  · obtain ⟨r', hr', h'⟩ := hfin J hJ
    have h'' := hinter _ _ hr h'
    rw [← Finset.coe_inter] at h''
    have hrr' : r ∩ r' = r :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (not_lt.1 (hmin _ h''))
    exact (Finset.coe_subset.2 (Finset.inter_eq_left.1 hrr')).trans hr'
  · obtain ⟨a, ha, haQ⟩ := hr
    exact ⟨a, hull_mono hrJ ha, haQ⟩

/-! ### The realized logarithms -/

/-- Let `t` be a term, and let `u` and `u'` be families of branches that pass through the same
leaves after a step of the construction that treats `t`. If the value of `t` at `u` is at most `B`,
then it is at most twice the value of `t` at `u'`. -/
theorem cls_ev_le_two_mul {k : ℕ} {t τ : Term}
    (hstep : Step 𝒯.𝕋 (𝒯.S k) (𝒯.π k) (𝒯.S (k + 1)) t τ) (u u' : Fin t.1 → 𝒯.Br)
    (hu : ∀ a b, (u a).1 (k + 1) = (u b).1 (k + 1) → u a = u b)
    (hu' : ∀ a b, (u' a).1 (k + 1) = (u' b).1 (k + 1) → u' a = u' b)
    (huu' : ∀ l, (u' l).1 (k + 1) = (u l).1 (k + 1)) (h : cls (𝒯.ev t.2 u) ≤ cls fun n => n) :
    cls (𝒯.ev t.2 u) ≤ 2 * cls (𝒯.ev t.2 u') := by
  have h2 : (2 : HyperNat) * cls (𝒯.ev t.2 u') = cls fun n => 2 * 𝒯.ev t.2 u' n := by
    rw [cls_mul (fun _ => 2), cls_natCast, Nat.cast_ofNat]
  rw [h2, cls_le_cls]
  filter_upwards [cls_le_cls.1 h, tuple_mem (k + 1) u hu, tuple_mem (k + 1) u' hu',
    hstep.logConst (fun l => (u l).1 (k + 1)) fun l => ((u l).2 _).1] with
    n hn ⟨y, hy, hyu⟩ ⟨y', hy', hyu'⟩ hlog
  have h3 := hlog y hy y' hy'
  have h4 : t.2 n (fun l => y ((u l).1 (k + 1))) = 𝒯.ev t.2 u n := by simp only [hyu, ev]
  have h5 : t.2 n (fun l => y' ((u l).1 (k + 1))) = 𝒯.ev t.2 u' n := by
    simp only [← huu', hyu', ev]
  rw [h4, h5] at h3
  omega

/-- **Few logarithms.** Only countably many real numbers are logarithms to the base `B` of elements
`y ≤ B` of the hull of the set of all branches. -/
theorem countable_isLog : {r : ℝ | ∃ y ∈ 𝒯.hull Set.univ, y ≤ (cls fun n => n) ∧
    IsLog (cls fun n => n) y r}.Countable := by
  -- the logarithm of a value of `t` is determined by `t`, a level `k` and the leaves at this level
  let R (t : Term) (k : ℕ) (f : Fin t.1 → ℕ) : Set ℝ := {r | 𝒯.σ k = t ∧ ∃ u : Fin t.1 → 𝒯.Br,
    (∀ a b, (u a).1 (k + 1) = (u b).1 (k + 1) → u a = u b) ∧ (∀ l, (u l).1 (k + 1) = f l) ∧
      cls (𝒯.ev t.2 u) ≤ (cls fun n => n) ∧ IsLog (cls fun n => n) (cls (𝒯.ev t.2 u)) r}
  have hR : ∀ t k f, (R t k f).Subsingleton := by
    rintro _ k f r ⟨rfl, u, hu, hf, hle, hr⟩ r' ⟨-, u', hu', hf', hle', hr'⟩
    exact IsLog.unique natCast_lt_cls_id hr hr'
      (cls_ev_le_two_mul (𝒯.step k) u u' hu hu' (fun l => by rw [hf, hf']) hle)
      (cls_ev_le_two_mul (𝒯.step k) u' u hu' hu (fun l => by rw [hf, hf']) hle')
  refine Set.Countable.mono ?_ (𝒯.countable.biUnion fun t _ =>
    Set.countable_iUnion fun k => Set.countable_iUnion fun f => (hR t k f).countable)
  rintro r ⟨_, ⟨t, ht, u, -, rfl⟩, hle, hr⟩
  obtain ⟨k₀, hk₀⟩ := exists_separated u
  obtain ⟨k, hk, hσ, -⟩ := 𝒯.often t ht t ht k₀
  simp only [Set.mem_iUnion]
  exact ⟨t, ht, k, _, hσ, u, hk₀ (k + 1) (Nat.le_succ_of_le hk), fun _ => rfl, hle, hr⟩

end Tower

end P0092
