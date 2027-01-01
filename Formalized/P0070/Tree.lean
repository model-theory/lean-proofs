module

public import Formalized.P0070.Generic

/-!
# Functions with infinite image are not constant near the generic points of some ball

Let `h : K → K` be a definable function. We show that there is a closed ball such that `h` is not
constant on almost all of its open balls of the same radius, provided that the image of `h` is
infinite (`P0070.exists_eventually_not_const`).

Suppose that this is not true. Then for every point `p` there are finitely many points `a` such that
`h` takes only finitely many values outside the open balls with centre `a` and radius `v (a - p)`
(`P0070.exists_finite_bad`). Consider the open balls on which `h` takes infinitely many values. They
form a tree, and every such ball contains two disjoint ones (`P0070.Bad.exists_branch`), since
otherwise the values of `h` on the ball would be a union of finite sets that is indexed by the value
group. So there are points `p` such that there are many balls of this kind that do not contain `p`
and that have different distances from `p`. In a structure that is sufficiently saturated there is a
point `p` with infinitely many of these balls. This is a contradiction.
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language

universe u

namespace P0070

/-- A decreasing sequence of nonempty definable sets of tuples has a common point. -/
def IsSat (L : Language) (K : Type u) [L.Structure K] : Prop :=
  ∀ (α : Type) [Finite α] (S : ℕ → (α → K) → Prop), (∀ k, Def[L, K] (S k)) →
    (∀ k x, S (k + 1) x → S k x) → (∀ k, ∃ x, S k x) → ∃ x, ∀ k, S k x

variable {L : Language} {K : Type u} [Field K] [ValField K] [L.Structure K] [CMin L K]
  {p q : K} {γ δ : Γ K} {h : K → K}

/-- The function `h` takes infinitely many values on the open ball with centre `p` and radius
`γ`. -/
def Bad (h : K → K) (p : K) (γ : Γ K) : Prop := {z | ∃ x, v (x - p) < γ ∧ h x = z}.Infinite

theorem Bad.mono (hq : Bad h q δ) (hδ : ∀ x, v (x - q) < δ → v (x - p) < γ) : Bad h p γ :=
  Set.Infinite.mono (by rintro _ ⟨x, hx, hxz⟩; exact ⟨x, hδ x hx, hxz⟩) hq

theorem Bad.ne_zero (hp : Bad h p γ) : γ ≠ 0 := by
  rintro rfl
  obtain ⟨z, x, hx, -⟩ := hp.nonempty
  exact not_lt_zero hx

variable [Ample K]

@[fun_prop]
theorem def_bad {X : Type*} [PlotSpace L K X] [IsSort L K X] (hh : Def[L, K] h)
    {f : X → K} {δ : X → Γ K} (hf : Def[L, K] f) (hδ : Def[L, K] δ) :
    Def[L, K] fun x => Bad h (f x) (δ x) :=
  def_infinite (P := fun x z => ∃ y, v (y - f x) < δ x ∧ h y = z) (by fun_prop)

/-- Suppose that in every closed ball the function `h` is constant on almost all open balls of the
same radius. Then for every point `p` there are finitely many points `a ≠ p` such that `h` takes
only finitely many values outside the open balls with centre `a` and radius `v (a - p)`. -/
theorem exists_finite_bad (hh : Def[L, K] h) (H : ∀ p γ, ∀ᶠ x in gen p γ, Const h x γ) (p : K) :
    ∃ A : Set K, A.Finite ∧
      {z | ∃ x, (∀ a ∈ A, v (a - p) ≤ v (x - a)) ∧ h x = z}.Finite := by
  obtain ⟨F, hF, hF'⟩ := exists_finite_radii (L := L) (P := fun x => Const h x (v (x - p)))
    (by fun_prop) p
  have h₁ (x : K) (hx : ¬ Const h x (v (x - p))) : v (x - p) ∈ F := by
    by_contra hxF
    obtain ⟨y, hy, hy'⟩ := ((H p (v (x - p))).and eventually_gen_eq).exists
    refine hx ((hF' y x fun f hf => ?_).1 (by rwa [hy']))
    have h₂ : v (x - p) ≠ f := fun h => hxF (h ▸ hf)
    rw [hy']
    exact ⟨h₂, h₂, Iff.rfl⟩
  choose A hA hA' using fun f => eventually_gen.1 (H p f)
  refine ⟨⋃ f ∈ F, A f, hF.biUnion fun f _ => hA f, ?_⟩
  refine (finite_exists (L := L) (D := fun δ z => ∃ x, v (x - p) = δ ∧ Const h x δ ∧ h x = z)
    (by fun_prop) fun δ => (finite_values hh p δ).subset ?_).subset ?_
  · rintro _ ⟨x, hx, hx', rfl⟩
    exact ⟨x, hx.le, hx', rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨v (x - p), x, rfl, by_contra fun h₂ => ?_, rfl⟩
    obtain ⟨a, ha, hxa⟩ : ∃ a ∈ A (v (x - p)), v (x - a) < v (x - p) := by
      by_contra! h₃
      exact h₂ (hA' _ x le_rfl h₃)
    have h₃ : v (a - p) = v (x - p) := v_sub_eq_of_lt (v_sub_comm x a ▸ hxa)
    exact (hx a (mem_biUnion (h₁ x h₂) ha)).not_gt (h₃ ▸ hxa)

/-- Every ball on which `h` takes infinitely many values contains, for each of its points, a smaller
ball with this property that does not contain this point. -/
theorem Bad.exists_bad (hp : Bad h p γ) (hh : Def[L, K] h)
    (H : ∀ p γ, ∀ᶠ x in gen p γ, Const h x γ) : ∃ a, v (a - p) < γ ∧ Bad h a (v (a - p)) := by
  by_contra! hno
  obtain ⟨A, hA, hA'⟩ := exists_finite_bad hh H p
  refine hp ((hA'.union ((hA.subset (sep_subset A fun a => v (a - p) < γ)).biUnion fun a ha =>
    not_infinite.1 (hno a ha.2))).subset ?_)
  rintro _ ⟨x, hx, rfl⟩
  by_cases hxA : ∀ a ∈ A, v (a - p) ≤ v (x - a)
  · exact .inl ⟨x, hxA, rfl⟩
  · push Not at hxA
    obtain ⟨a, ha, hxa⟩ := hxA
    exact .inr (mem_biUnion (x := a) ⟨ha, v_sub_eq_of_lt hxa ▸ hx⟩ ⟨x, hxa, rfl⟩)

/-- Every ball on which `h` takes infinitely many values contains two disjoint balls of the same
radius with this property. -/
theorem Bad.exists_branch (hp : Bad h p γ) (hh : Def[L, K] h)
    (H : ∀ p γ, ∀ᶠ x in gen p γ, Const h x γ) : ∃ q q', v (q - p) < γ ∧ v (q' - q) < γ ∧
      Bad h q (v (q' - q)) ∧ Bad h q' (v (q' - q)) := by
  by_contra! hno
  refine hp ((finite_exists (L := L) (D := fun δ z => ∃ q, v (q - p) < γ ∧ δ < γ ∧ Bad h q δ ∧
    ∃ x, v (x - p) < γ ∧ δ ≤ v (x - q) ∧ h x = z) (by fun_prop) fun δ => ?_).subset ?_)
  · by_cases hq : ∃ q, v (q - p) < γ ∧ δ < γ ∧ Bad h q δ
    swap
    · refine finite_empty.subset ?_
      rintro _ ⟨q, h₁, h₂, h₃, -⟩
      exact hq ⟨q, h₁, h₂, h₃⟩
    obtain ⟨q, hqp, hδ, hq⟩ := hq
    have hq' {ε : Γ K} (hε : δ ≤ ε) : Bad h q ε := hq.mono fun x hx => hx.trans_le hε
    obtain ⟨A, hA, hA'⟩ := exists_finite_bad hh H q
    refine (hA'.union ((hA.subset (sep_subset A fun a => δ ≤ v (a - q) ∧ v (a - q) < γ)).biUnion
      fun a ha => not_infinite.1 (hno q a hqp ha.2.2 (hq' ha.2.1)))).subset ?_
    rintro _ ⟨r, hrp, -, hr, x, hxp, hxr, rfl⟩
    -- the two balls of radius `δ` are equal
    have hrq : v (r - q) < δ := by
      by_contra! hδ'
      exact hno q r hqp (v_sub_lt hrp (v_sub_comm q p ▸ hqp)) (hq' hδ')
        (hr.mono fun x hx => hx.trans_le hδ')
    have hxq : δ ≤ v (x - q) := not_lt.1 fun h₁ =>
      hxr.not_gt (v_sub_lt h₁ (v_sub_comm r q ▸ hrq))
    by_cases hxA : ∀ a ∈ A, v (a - q) ≤ v (x - a)
    · exact .inl ⟨x, hxA, rfl⟩
    · push Not at hxA
      obtain ⟨a, ha, hxa⟩ := hxA
      have h₁ : v (x - q) = v (a - q) := v_sub_eq_of_lt hxa
      exact .inr (mem_biUnion (x := a) ⟨ha, h₁ ▸ hxq,
        h₁ ▸ v_sub_lt hxp (v_sub_comm q p ▸ hqp)⟩ ⟨x, hxa, rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, ha'⟩ := (hp.mono (p := x) (γ := γ) fun y hy =>
      v_sub_lt hy (v_sub_comm x p ▸ hx)).exists_bad hh H
    exact ⟨v (a - x), a, v_sub_lt ha hx, ha, ha', x, hx, (v_sub_comm a x).le, rfl⟩

/-- There are points with many distances to balls on which `h` takes infinitely many values. -/
theorem Bad.exists_card (hp : Bad h p γ) (hh : Def[L, K] h)
    (H : ∀ p γ, ∀ᶠ x in gen p γ, Const h x γ) (n : ℕ) : ∃ q, v (q - p) < γ ∧
      ∃ s : Finset (Γ K), s.card = n ∧ ∀ δ ∈ s, δ < γ ∧ ∃ a, v (a - q) = δ ∧ Bad h a δ := by
  induction n generalizing p γ with
  | zero => exact ⟨p, by simpa [pos_iff_ne_zero] using hp.ne_zero, ∅, by simp⟩
  | succ n ih =>
    obtain ⟨q, q', hq, hq', h₁, h₂⟩ := hp.exists_branch hh H
    obtain ⟨r, hr, s, hs, hs'⟩ := ih h₁
    have h₃ : v (q' - r) = v (q' - q) := by
      rw [v_sub_comm q' r, v_sub_comm q' q]
      exact v_sub_eq_of_lt (v_sub_comm q' q ▸ hr)
    refine ⟨r, v_sub_lt (hr.trans hq') hq, s.cons (v (q' - q))
      (fun h => (hs' _ h).1.false), by rw [Finset.card_cons, hs], fun δ hδ => ?_⟩
    rcases Finset.mem_cons.1 hδ with rfl | hδ
    · exact ⟨hq', q', h₃, h₂⟩
    · exact ⟨(hs' δ hδ).1.trans hq', (hs' δ hδ).2⟩

/-- **Theorem A.** If the definable function `h` has infinite image, then there is a closed ball
such that `h` is not constant on almost all of its open balls of the same radius. -/
theorem exists_eventually_not_const (hsat : IsSat L K) (hh : Def[L, K] h)
    (hinf : (range h).Infinite) : ∃ p γ, ∀ᶠ x in gen p γ, ¬ Const h x γ := by
  by_contra! hno
  have H (p : K) (γ : Γ K) : ∀ᶠ x in gen p γ, Const h x γ := by
    by_contra h₁
    exact hno p γ ((not_eventually_iff (L := L) (by fun_prop)).1 h₁)
  -- there is a ball on which `h` takes infinitely many values
  obtain ⟨γ, hγ⟩ : ∃ γ, Bad h 0 γ := by
    by_contra! h₁
    refine hinf ((finite_exists (L := L) (D := fun γ z => ∃ x, v (x - 0) < γ ∧ h x = z)
      (by fun_prop) fun γ => not_infinite.1 (h₁ γ)).subset ?_)
    rintro _ ⟨x, rfl⟩
    obtain ⟨γ, hγ⟩ := exists_gt (v (x - 0))
    exact ⟨γ, x, hγ, rfl⟩
  -- a point with infinitely many distances to such balls
  let R : K → Set (Γ K) := fun q => {δ | ∃ a, v (a - q) = δ ∧ Bad h a δ}
  have hR : Def[L, K] fun q : Unit → K => R (q ()) := by fun_prop
  obtain ⟨q, hq⟩ := hsat Unit (fun n q => ¬ (R (q ())).encard ≤ n) (fun n => (hR.encard_le).not)
    (fun n q h₁ h₂ => h₁ (h₂.trans (by gcongr; simp))) fun n => by
      obtain ⟨q, -, s, hs, hs'⟩ := hγ.exists_card hh H (n + 1)
      refine ⟨fun _ => q, fun h₁ => ?_⟩
      have h₂ : (s : Set (Γ K)).encard ≤ n := (encard_le_encard fun δ hδ => (hs' δ hδ).2).trans h₁
      rw [encard_coe_eq_coe_finsetCard, hs] at h₂
      exact absurd (Nat.cast_le.1 h₂) (by simp)
  obtain ⟨A, hA, hA'⟩ := exists_finite_bad hh H (q ())
  have hfin : (R (q ())).Finite := by
    refine (hA.image fun a => v (a - q ())).subset ?_
    rintro _ ⟨a, rfl, ha⟩
    by_contra h₁
    refine ha (hA'.subset ?_)
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x, fun b hb => not_lt.1 fun hxb => h₁ ⟨b, hb, ?_⟩, rfl⟩
    exact (v_sub_eq_of_lt hxb).symm.trans (v_sub_eq_of_lt hx)
  obtain ⟨n, hn⟩ := hfin.exists_encard_eq_coe
  exact hq n hn.le

end P0070
