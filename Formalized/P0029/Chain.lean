module

public import Formalized.Common.SameType
public import Mathlib.ModelTheory.ElementaryMaps
public import TauCeti.ModelTheory.Saturation.Basic
import Formalized.Common.Monster
import Formalized.Common.Monster.Saturated
import Formalized.P0027.Stationary
import Formalized.P0038.BackForth
import Mathlib.Data.Fintype.Order

/-!
# P0029: chains of length `ω₁`

Let `A` be a countable structure with an elementary map `f` to itself. Suppose that finite tuples of
`A` that satisfy the same formulas are always conjugate under an automorphism of `A`. Then there is
an elementary chain of copies of `A` along the order type `ω₁` such that each member of the chain
lies in the next one as the image of `f` lies in `A`. Let `N` be the union. The theorem of this file
(`P0029.exists_omegaOne_chain`) has the properties of `N` that we need:

* For every function `G : N → N` and every countable subset `s` of `N` there is a copy `g` of `A` in
  `N` such that the image of `g ∘ f` contains `s` and is closed under `G`.
* Let `θ(x, y)` be a formula such that `θ(x, y)` and `y ∈ f(A)` imply `x ∈ f(A)`, for example the
  formula `x < y` if `f(A)` is an initial segment. Then the same is true for these copies of `A` in
  `N`.

## The proof

All copies of `A` are elementary submodels of one saturated structure `V`. By recursion along `ω₁`
we choose elementary maps `gᵦ` from `A` to `V` such that the image of `gᵦ ∘ f` is the union of the
images of all `gₐ` with `a < b`. This is possible: the union of countably many copies of `A` that
form a chain is again a copy of `A`, by a back-and-forth argument (`P0029.exists_range_eq_iUnion`),
and every elementary map from `f(A)` to `V` can be extended to `A`, because `A` is countable and `V`
is saturated (`P0029.exists_comp_eq`). If `G` is a function on the union, then the indices `b` for
which the image of `gᵦ ∘ f` is closed under `G` are unbounded.

The construction is the second half of the proof of Vaught's two-cardinal theorem.
-/

@[expose] public section

open Set Cardinal

namespace P0029

open FirstOrder FirstOrder.Language

variable {L : Language.{0, 0}} {A V : Type} [L.Structure A] [L.Structure V]

/-! ### Two ways to get a new copy -/

/-- The union of a countable chain of copies of `A` is a copy of `A`, if finite tuples of `A` that
satisfy the same formulas are always conjugate. -/
theorem exists_range_eq_iUnion [Countable A]
    (hA : ∀ (n : ℕ) (s t : Fin n → A), L.SameType s t → ∃ σ : A ≃[L] A, ∀ i, σ (s i) = t i)
    {𝒞 : Set (A ↪ₑ[L] V)} (hne : 𝒞.Nonempty) (hc : 𝒞.Countable)
    (hchain : ∀ g ∈ 𝒞, ∀ g' ∈ 𝒞, range g ⊆ range g' ∨ range g' ⊆ range g) :
    ∃ e : A ↪ₑ[L] V, range e = ⋃ g ∈ 𝒞, range g := by
  classical
  obtain ⟨g₀, hg₀⟩ := hne
  obtain ⟨e, he, heΦ⟩ := P0038.exists_map_of_back_forth (X := A) (N := ⋃ g ∈ 𝒞, range g)
    (hc.biUnion fun g _ => countable_range g)
    (Φ := {φ | ∃ g ∈ 𝒞, ∃ σ : A ≃[L] A, φ = g ∘ σ}) ⟨_, g₀, hg₀, .refl L A, rfl⟩
    (by
      rintro _ ⟨g, hg, σ, rfl⟩ S _ x
      exact ⟨_, ⟨g, hg, σ, rfl⟩, fun _ _ => rfl, mem_biUnion hg (mem_range_self _)⟩)
    (by
      rintro _ ⟨g, hg, σ, rfl⟩ S _ y hy
      obtain ⟨g', hg', z, rfl⟩ : ∃ g' ∈ 𝒞, y ∈ range g' := by simpa using hy
      rcases hchain g hg g' hg' with h | h
      · -- move the finite set to the larger copy
        choose t ht using fun s : S => h (mem_range_self (σ s))
        let i := S.equivFin
        obtain ⟨τ, hτ⟩ := hA S.card (fun k => (i.symm k : A)) (fun k => t (i.symm k)) (by
          refine (σ.sameType _).trans ((g.sameType _).trans ?_)
          rw [show g ∘ σ ∘ (fun k => (i.symm k : A)) = g' ∘ fun k => t (i.symm k) from
            funext fun k => (ht (i.symm k)).symm]
          exact (g'.sameType _).symm)
        refine ⟨_, ⟨g', hg', τ, rfl⟩, fun s hs => ?_, τ.symm z, by simp⟩
        have := hτ (i ⟨s, hs⟩)
        simp only [_root_.Equiv.symm_apply_apply] at this
        exact (congrArg g' this).trans (ht ⟨s, hs⟩)
      · obtain ⟨x, hx⟩ := h (mem_range_self z)
        exact ⟨_, ⟨g, hg, σ, rfl⟩, fun _ _ => rfl, σ.symm x, by simpa using hx⟩)
  refine ⟨⟨e, fun n φ x => ?_⟩, he⟩
  obtain ⟨_, ⟨g, -, σ, rfl⟩, h⟩ := heΦ (Finset.univ.image x)
  rw [show e ∘ x = g ∘ σ ∘ x from
    funext fun i => h _ (Finset.mem_image_of_mem x (Finset.mem_univ i))]
  exact ((σ.sameType x).trans (g.sameType _) φ).symm

/-- An elementary map from the image of `f` to a saturated structure can be extended. -/
theorem exists_comp_eq [Countable A] (hV : L.IsSaturated (ℵ₁ : Cardinal.{0}) V) (f : A ↪ₑ[L] A)
    (e : A ↪ₑ[L] V) : ∃ g : A ↪ₑ[L] V, ∀ x, g (f x) = e x := by
  have hκ : (ℵ₀ : Cardinal.{0}) < ℵ₁ := aleph0_lt_aleph_one
  obtain ⟨d, hd⟩ := hV.exists_sameType_sumElim hκ.le (lift_mk_lt_of_countable hκ)
    (lift_mk_lt_of_countable hκ) (a := f) (b := e) ((f.sameType id).symm.trans (e.sameType id)) id
  refine ⟨⟨d, fun n φ x => ?_⟩, fun x => ?_⟩
  · exact ((hd.comp (Sum.inr ∘ x)) φ).symm
  · exact ((hd.eq_iff (i := .inl x) (j := .inr (f x))).1 rfl).symm

/-! ### The chain -/

/-- In the order type `ω₁`, every countable set has a strict upper bound. -/
theorem exists_forall_lt {t : Set (ℵ₁ : Cardinal.{0}).ord.ToType} (ht : t.Countable) :
    ∃ b, ∀ a ∈ t, a < b := by
  by_contra h
  push Not at h
  have hW : #(ℵ₁ : Cardinal.{0}).ord.ToType = ℵ₁ := Cardinal.mk_ord_toType _
  have hIic (a : (ℵ₁ : Cardinal.{0}).ord.ToType) : (Iic a).Countable := by
    have h₁ := (Cardinal.mk_Iio_lt a (by rw [hW]; exact (Ordinal.type_toType _).symm)).trans_eq hW
    rw [← insert_Iio]
    refine Countable.insert _ ?_
    rwa [← Cardinal.le_aleph0_iff_set_countable, ← Order.lt_succ_iff, Cardinal.succ_aleph0]
  have h₁ : (univ : Set (ℵ₁ : Cardinal.{0}).ord.ToType).Countable :=
    (ht.biUnion fun a _ => hIic a).mono fun b _ => by
      obtain ⟨a, ha, hba⟩ := h b
      exact mem_biUnion ha hba
  have h₂ := Cardinal.mk_le_aleph0_iff.2 (countable_univ_iff.1 h₁)
  rw [hW] at h₂
  exact aleph0_lt_aleph_one.not_ge h₂

/-- The union of the images of a chain of elementary maps is an elementary substructure. -/
theorem exists_elementarySubstructure {W : Type} [LinearOrder W] [Nonempty W]
    {g : W → (A ↪ₑ[L] V)} (hg : Monotone fun b => range (g b)) :
    ∃ N : L.ElementarySubstructure V, (N : Set V) = ⋃ b, range (g b) := by
  -- finitely many elements of the union belong to one member of the chain
  have hfin {n : ℕ} {x : Fin n → V} (hx : ∀ i, x i ∈ ⋃ b, range (g b)) :
      ∃ (b : W) (y : Fin n → A), x = g b ∘ y := by
    choose a ha using fun i => mem_iUnion.1 (hx i)
    obtain ⟨b, hb⟩ := Finite.exists_le a
    choose y hy using fun i => hg (hb i) (ha i)
    exact ⟨b, y, funext fun i => (hy i).symm⟩
  let S : L.Substructure V :=
    { carrier := ⋃ b, range (g b)
      fun_mem := fun {n} F x hx => by
        obtain ⟨b, y, rfl⟩ := hfin hx
        exact mem_iUnion.2 ⟨b, Structure.funMap F y, (g b).map_fun F y⟩ }
  refine ⟨⟨S, S.isElementary_of_exists fun n φ x c hc => ?_⟩, rfl⟩
  obtain ⟨b, y, hy⟩ := hfin fun i => (x i).2
  have hx : ((↑) ∘ x : Fin n → V) = g b ∘ y := hy
  have h₀ : (default : Empty → V) = g b ∘ (default : Empty → A) := Subsingleton.elim _ _
  have hex : φ.ex.Realize (g b ∘ (default : Empty → A)) (g b ∘ y) := by
    rw [← h₀, ← hx]
    exact BoundedFormula.realize_ex.2 ⟨c, hc⟩
  obtain ⟨z, hz⟩ := BoundedFormula.realize_ex.1 (((g b).map_boundedFormula φ.ex _ _).1 hex)
  refine ⟨⟨g b z, mem_iUnion.2 ⟨b, mem_range_self z⟩⟩, ?_⟩
  rw [hx, h₀, ← Fin.comp_snoc]
  exact ((g b).map_boundedFormula φ _ _).2 hz

/-- **The union of a chain of length `ω₁`.** Let `A` be a countable structure in which finite
tuples that satisfy the same formulas are conjugate, and let `f` be an elementary map from `A` to
`A`. Let `θ` be a formula such that `θ(x, y)` and `y ∈ f(A)` imply `x ∈ f(A)`. Then `A` has an
elementary extension `N` with the following properties. If `θ(x, y)` is true in `N` and `y` belongs
to `A`, then `x` belongs to `A`. For every function `G : N → N` and every countable subset `s` of
`N` there is an elementary map `g` from `A` to `N` such that the image of `g ∘ f` contains `s` and
is closed under `G`, and such that `θ(x, y)` and `y ∈ g(A)` imply `x ∈ g(A)`. -/
theorem exists_omegaOne_chain [Countable A] [Nonempty A]
    (hA : ∀ (n : ℕ) (s t : Fin n → A), L.SameType s t → ∃ σ : A ≃[L] A, ∀ i, σ (s i) = t i)
    (f : A ↪ₑ[L] A) (θ : L.Formula (Fin 2)) (hθ : ∀ x y, θ.Realize ![x, f y] → x ∈ range f) :
    ∃ (N : Type) (_ : L.Structure N) (j : A ↪ₑ[L] N),
      (∀ x y, θ.Realize ![x, j y] → x ∈ range j) ∧
      ∀ (G : N → N) (s : Set N), s.Countable → ∃ g : A ↪ₑ[L] N, s ⊆ range (g ∘ f) ∧
        (∀ x ∈ range (g ∘ f), G x ∈ range (g ∘ f)) ∧
        ∀ x y, θ.Realize ![x, g y] → x ∈ range g := by
  classical
  obtain ⟨V, _, ⟨j₀⟩, hV⟩ := exists_isMonster.{0, 0, 0, 0} (L := L) A ℵ₁
  let W : Type := (ℵ₁ : Cardinal.{0}).ord.ToType
  have hIio (b : W) : (Iio b).Countable := by
    have hW : #W = ℵ₁ := Cardinal.mk_ord_toType _
    have h₁ := (Cardinal.mk_Iio_lt b (by rw [hW]; exact (Ordinal.type_toType _).symm)).trans_eq hW
    rwa [← Cardinal.le_aleph0_iff_set_countable, ← Order.lt_succ_iff, Cardinal.succ_aleph0]
  -- the chain
  obtain ⟨g, hg⟩ : ∃ g : W → (A ↪ₑ[L] V), ∀ b,
      range (g b ∘ f) = range j₀ ∪ ⋃ a ∈ Iio b, range (g a) := by
    have : Nonempty (A ↪ₑ[L] V) := ⟨j₀⟩
    refine P0027.exists_recursion (R := fun b (g : W → (A ↪ₑ[L] V)) (x : A ↪ₑ[L] V) =>
      range (x ∘ f) = range j₀ ∪ ⋃ a ∈ Iio b, range (g a)) (fun b g g' x hgg' h => ?_)
        fun b g ih => ?_
    · rw [h]
      exact congrArg _ (iUnion₂_congr fun a ha => by rw [hgg' a ha])
    · have hj {a : W} (ha : a < b) : range j₀ ⊆ range (g a) :=
        (subset_union_left.trans (ih a ha).ge).trans (range_comp_subset_range _ _)
      have hlt {a a' : W} (ha' : a' < b) (haa' : a < a') : range (g a) ⊆ range (g a') :=
        ((subset_biUnion_of_mem (u := fun a => range (g a)) (mem_Iio.2 haa')).trans
          (subset_union_right.trans (ih a' ha').ge)).trans (range_comp_subset_range _ _)
      obtain ⟨e, he⟩ := exists_range_eq_iUnion hA (𝒞 := insert j₀ (g '' Iio b))
        (insert_nonempty _ _) (((hIio b).image g).insert _) (by
          rintro _ (rfl | ⟨a, ha, rfl⟩) _ (rfl | ⟨a', ha', rfl⟩)
          · exact .inl subset_rfl
          · exact .inl (hj ha')
          · exact .inr (hj ha)
          · rcases lt_trichotomy a a' with h | rfl | h
            exacts [.inl (hlt ha' h), .inl subset_rfl, .inr (hlt ha h)])
      obtain ⟨x, hx⟩ := exists_comp_eq hV.isSaturated f e
      refine ⟨x, ?_⟩
      rw [show x ∘ f = e from funext hx, he]
      simp
  have hj (b : W) : range j₀ ⊆ range (g b ∘ f) := subset_union_left.trans (hg b).ge
  have hsub (b : W) : range (g b ∘ f) ⊆ range (g b) := range_comp_subset_range _ _
  have hlt {a b : W} (hab : a < b) : range (g a) ⊆ range (g b ∘ f) :=
    (subset_biUnion_of_mem (u := fun a => range (g a)) (mem_Iio.2 hab)).trans
      (subset_union_right.trans (hg b).ge)
  have hmono : Monotone fun b => range (g b) := monotone_iff_forall_lt.2 fun a b hab =>
    (hlt hab).trans (hsub b)
  have : Nonempty W := ⟨(exists_forall_lt countable_empty).choose⟩
  obtain ⟨N, hN⟩ := exists_elementarySubstructure hmono
  have hgN (b : W) (x : A) : g b x ∈ N := hN.ge (mem_iUnion.2 ⟨b, mem_range_self x⟩)
  have hjN (x : A) : j₀ x ∈ N := by
    obtain ⟨y, hy⟩ := hj (Classical.arbitrary W) (mem_range_self x)
    exact hy ▸ hgN _ _
  -- an elementary map to `V` with values in `N`
  let lift (h : A ↪ₑ[L] V) (hh : ∀ x, h x ∈ N) : A ↪ₑ[L] N :=
    ⟨fun x => ⟨h x, hh x⟩, fun n φ x => (N.subtype.map_formula φ _).symm.trans (h.map_formula φ x)⟩
  have hθN (x y : N) : θ.Realize ![x, y] ↔ θ.Realize ![(x : V), (y : V)] := by
    rw [← N.subtype.map_formula]
    exact iff_of_eq (congrArg θ.Realize (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)))
  -- the first member of the chain that contains `x`
  have hfirst {x y : V} (hx : x ∈ N) (hxy : θ.Realize ![x, y]) : ∃ c, x ∈ range (g c) ∧
      (∀ a < c, x ∉ range (g a)) ∧ (y ∈ range (g c ∘ f) → x ∈ range j₀) := by
    have h₁ : {c | x ∈ range (g c)}.Nonempty := mem_iUnion.1 (hN.le hx)
    obtain ⟨c, hc, hmin⟩ : ∃ c, x ∈ range (g c) ∧ ∀ a < c, x ∉ range (g a) :=
      ⟨_, wellFounded_lt.min_mem _ h₁, fun a ha hxa =>
        wellFounded_lt.not_lt_min {c | x ∈ range (g c)} hxa ha⟩
    refine ⟨c, hc, hmin, ?_⟩
    rintro ⟨y', rfl⟩
    obtain ⟨x', hx'⟩ := hc
    have h₂ : θ.Realize ![x', f y'] := by
      rw [← (g c).map_formula]
      convert hxy using 1
      exact funext (Fin.forall_fin_two.2 ⟨hx', rfl⟩)
    obtain ⟨x'', rfl⟩ := hθ _ _ h₂
    rcases (hg c).le ⟨x'', hx'⟩ with h₃ | h₃
    · exact h₃
    · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 h₃
      exact absurd hxa (hmin a ha)
  refine ⟨N, inferInstance, lift j₀ hjN, fun x y hxy => ?_, fun G s hs => ?_⟩
  · obtain ⟨c, -, -, hc⟩ := hfirst x.2 ((hθN _ _).1 hxy)
    obtain ⟨x', hx'⟩ := hc (hj c (mem_range_self y))
    exact ⟨x', Subtype.ext hx'⟩
  · -- a member of the chain that is closed under `G`
    choose c hc using fun x : N => mem_iUnion.1 (hN.le x.2)
    have hbound (X : Set N) (hX : X.Countable) : ∃ b, ∀ x ∈ X, c x < b := by
      obtain ⟨b, hb⟩ := exists_forall_lt (hX.image c)
      exact ⟨b, fun x hx => hb _ (mem_image_of_mem c hx)⟩
    have step (b : W) : ∃ b', b < b' ∧ ∀ x : N, (x : V) ∈ range (g b ∘ f) → c (G x) < b' := by
      obtain ⟨b₁, hb₁⟩ := hbound (G '' {x : N | (x : V) ∈ range (g b ∘ f)})
        (((countable_range (g b ∘ f)).preimage Subtype.val_injective).image G)
      obtain ⟨b', hb'⟩ := exists_forall_lt ((countable_singleton b₁).insert b)
      exact ⟨b', hb' b (by simp), fun x hx =>
        (hb₁ _ ⟨x, hx, rfl⟩).trans (hb' b₁ (by simp))⟩
    choose next hnext hnextG using step
    obtain ⟨b₀, hb₀⟩ := hbound s hs
    let u : ℕ → W := fun n => next^[n] b₀
    have hu (n : ℕ) : u (n + 1) = next (u n) := Function.iterate_succ_apply' next n b₀
    -- the least strict upper bound of the sequence `u`
    obtain ⟨b, hb, hmin⟩ : ∃ b, (∀ n, u n < b) ∧ ∀ a < b, ∃ n, a ≤ u n := by
      have h₁ : {b | ∀ n, u n < b}.Nonempty := by
        obtain ⟨b, hb⟩ := exists_forall_lt (countable_range u)
        exact ⟨b, fun n => hb _ (mem_range_self n)⟩
      refine ⟨_, wellFounded_lt.min_mem _ h₁, fun a ha => ?_⟩
      by_contra h
      push Not at h
      exact wellFounded_lt.not_lt_min {b | ∀ n, u n < b} (show a ∈ _ from h) ha
    have hrange (x : N) : x ∈ range (lift (g b) (hgN b) ∘ f) ↔ (x : V) ∈ range (g b ∘ f) :=
      ⟨fun ⟨y, hy⟩ => ⟨y, congrArg Subtype.val hy⟩, fun ⟨y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩
    refine ⟨lift (g b) (hgN b), fun x hx => ?_, fun x hx => ?_, fun x y hxy => ?_⟩
    · exact (hrange x).2 (hlt ((hb₀ x hx).trans (hb 0)) (hc x))
    · -- the element `x` occurs before `b`
      obtain ⟨n, hn⟩ : ∃ n, (x : V) ∈ range (g (u n) ∘ f) := by
        rcases (hg b).le ((hrange x).1 hx) with h | h
        · exact ⟨0, hj _ h⟩
        · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 h
          obtain ⟨n, hn⟩ := hmin a ha
          exact ⟨n + 1, hlt (hn.trans_lt ((hnext _).trans_eq (hu n).symm)) hxa⟩
      exact (hrange _).2 (hlt (((hnextG _ x hn).trans_eq (hu n).symm).trans (hb _)) (hc _))
    · obtain ⟨a, hxa, hmina, ha⟩ := hfirst x.2 ((hθN _ _).1 hxy)
      have h₁ : (x : V) ∈ range (g b) := by
        rcases le_or_gt a b with hab | hab
        · exact hmono hab hxa
        · exact hsub b (hj b (ha (hlt hab (mem_range_self y))))
      obtain ⟨x', hx'⟩ := h₁
      exact ⟨x', Subtype.ext hx'⟩

end P0029
