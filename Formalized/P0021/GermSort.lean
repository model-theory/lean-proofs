module

public import Formalized.P0021.Covering
import Formalized.Common.EncardUnion
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Sorts with small balls whose germs are described by residues

The quotient `K/O` and the value group of an algebraically closed valued field `K` play the same
role in the proof: both have to be excluded as the sort to which a strongly minimal structure that
is not locally modular is related. The class `P0021.GermSort K S` lists what we use about them.

* Every point of `S` has a neighbourhood for each `ρ > 1` in the value group; these become small if
  `ρ` tends to `1`. (For `K/O` this is the ball of radius `ρ`, and for the value group the interval
  from `ρ⁻¹ γ` to `ρ γ`.)
* A definable subset of `S` that is covered by the residue field is finite.
* *Germs depend only on residues*: for a definable family of subsets `A s` of a power of `S` and a
  point `y` there is a definable function `z` with values in a power of the residue field such that
  `A s` and `A s'` agree on a neighbourhood of `y` if `z s = z s'`. This is a version of
  Proposition 4.1 of the paper for families.

The instances are in `Formalized.P0021.Germs`. Here we prove that the members of a definable family
of subsets of a power of `S` have at most `N` isolated points
(`P0021.GermSort.exists_encard_isol_le`). This is Lemma 2.2 (c) of the paper.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u

namespace P0021

variable (K : Type u) [Field K] [ValuedField K]

/-! ### Uniform finiteness -/

/-- The sort `Y` is uniformly finite: for every definable family of subsets of `Y` there is a number
`N` such that every member of the family is infinite or has at most `N` elements. -/
class UniformlyFinite (Y : Type*) [PlotSpace valLang K Y] : Prop where
  exists_encard_le_pi : ∀ {l : ℕ} {A : (Fin l → K) → Set Y}, Def[K] A →
    ∃ N : ℕ, ∀ c, (A c).Infinite ∨ (A c).encard ≤ N

variable {K} {X Y Y' : Type*} [PlotSpace valLang K X] [PlotSpace valLang K Y]
  [PlotSpace valLang K Y'] [IsSort valLang K X]

/-- The bound for families that are indexed by an arbitrary sort. -/
theorem exists_infinite_or_encard_le [UniformlyFinite K Y] {A : X → Set Y} (hA : Def[K] A) :
    ∃ N : ℕ, ∀ c, (A c).Infinite ∨ (A c).encard ≤ N := by
  obtain ⟨n, π, hπ, hπ'⟩ := IsSort.exists_param valLang K X
  obtain ⟨N, hN⟩ := UniformlyFinite.exists_encard_le_pi (hA.comp hπ')
  refine ⟨N, fun c => ?_⟩
  obtain ⟨c, rfl⟩ := hπ c
  exact hN c

/-- In a uniformly finite sort the condition that a member of a definable family is infinite is
definable. -/
theorem def_infinite [UniformlyFinite K Y] [IsSort valLang K Y] {A : X → Set Y} (hA : Def[K] A) :
    Def[K] fun c => (A c).Infinite := by
  obtain ⟨N, hN⟩ := exists_infinite_or_encard_le hA
  refine (congrArg _ (funext fun c => propext ?_)).mp (DefinableOver.encard_le (n := N) hA).not
  exact ⟨fun h => (hN c).resolve_right h, fun h h' => h (finite_of_encard_le_coe h')⟩

instance instUniformlyFinitePi [IsSort valLang K Y] [UniformlyFinite K Y] {ι : Type*} [Finite ι] :
    UniformlyFinite K (ι → Y) := by
  refine ⟨fun {l A} hA => ?_⟩
  have := Fintype.ofFinite ι
  choose N hN using fun i => exists_infinite_or_encard_le (K := K) (Y := Y)
    (A := fun c => (fun y : ι → Y => y i) '' A c) (by
      change Def[K] fun c => {x | ∃ y, y ∈ A c ∧ y i = x}
      fun_prop)
  refine ⟨∏ i, N i, fun c => ?_⟩
  by_cases h : ∃ i, ((fun y : ι → Y => y i) '' A c).Infinite
  · obtain ⟨i, hi⟩ := h
    exact .inl hi.of_image
  · push Not at h
    right
    calc (A c).encard ≤ (Set.pi univ fun i => (fun y : ι → Y => y i) '' A c).encard :=
          encard_le_encard fun y hy i _ => ⟨y, hy, rfl⟩
      _ = ∏ i, ((fun y : ι → Y => y i) '' A c).encard := encard_pi_eq_prod_encard
      _ ≤ ∏ i, (N i : ℕ∞) := Finset.prod_le_prod fun i _ =>
        (hN i c).resolve_left (not_infinite.2 (h i))
      _ = _ := by push_cast; rfl

/-! ### The class -/

variable (K) in
/-- A sort `S` of `K` with small neighbourhoods such that the germs of the members of a definable
family of subsets of a power of `S` are described by points of a power of the residue field. -/
class GermSort (S : Type*) [PlotSpace valLang K S] extends UniformlyFinite K S where
  /-- The point `y` belongs to the neighbourhood of `x` for the radius `ρ`. -/
  Near : Γ K → S → S → Prop
  def_near : Def[K] fun p : Γ K × S × S => Near p.1 p.2.1 p.2.2
  near_refl : ∀ {ρ x}, 1 < ρ → Near ρ x x
  near_mono : ∀ {ρ ρ' x y}, 1 < ρ → ρ ≤ ρ' → Near ρ x y → Near ρ' x y
  exists_near_trans : ∀ {ρ}, 1 < ρ → ∃ ρ', 1 < ρ' ∧ ∀ z x y, Near ρ' z x → Near ρ' z y → Near ρ x y
  exists_not_near : ∀ {x y}, x ≠ y → ∃ ρ, 1 < ρ ∧ ¬ Near ρ x y
  exists_infinite_near : ∀ {A : Set S}, DefSet[K] A → A.Infinite → ∀ {ρ}, 1 < ρ →
    ∃ x ∈ A, {y | y ∈ A ∧ Near ρ x y}.Infinite
  finite_of_cov : ∀ {A : Set S}, DefSet[K] A → Cov K A → A.Finite
  /-- A definable surjection from `K`, for the parameters of the points. -/
  param : K → S
  param_surjective : Function.Surjective param
  def_param : Def[K] param
  exists_germ : ∀ {ι : Type} [Finite ι] {l : ℕ} {A : (Fin l → K) → Set (ι → S)}, Def[K] A →
    ∃ (r : ℕ) (z : (ι → K) → (Fin l → K) → Fin r → k K),
      (Def[K] fun p : (ι → K) × (Fin l → K) => z p.1 p.2) ∧
      ∀ a s s', z a s = z a s' → ∃ ρ, 1 < ρ ∧ ∀ y, (∀ i, Near ρ (param (a i)) (y i)) →
        (y ∈ A s ↔ y ∈ A s')

namespace GermSort

variable {S : Type*} [PlotSpace valLang K S] [IsSort valLang K S] [GermSort K S] {ι : Type}
  [Finite ι]

/-- The point `y'` of the power of `S` belongs to the neighbourhood of `y` for the radius `ρ`. -/
def NearT (ρ : Γ K) (y y' : ι → S) : Prop := ∀ i, Near ρ (y i) (y' i)

omit [IsSort valLang K S] [Finite ι] in
theorem nearT_refl {ρ : Γ K} (hρ : 1 < ρ) (y : ι → S) : NearT ρ y y := fun _ => near_refl hρ

omit [IsSort valLang K S] [Finite ι] in
theorem nearT_mono {ρ ρ' : Γ K} (hρ : 1 < ρ) (h : ρ ≤ ρ') {y y' : ι → S} (hy : NearT ρ y y') :
    NearT ρ' y y' := fun i => near_mono hρ h (hy i)

omit [IsSort valLang K X] [IsSort valLang K S] in
@[fun_prop]
theorem def_nearT {f : X → Γ K} {g g' : X → ι → S} (hf : Def[K] f) (hg : Def[K] g)
    (hg' : Def[K] g') : Def[K] fun x => NearT (f x) (g x) (g' x) := by
  refine .forall_finite fun i => ?_
  exact (def_near (K := K) (S := S)).comp (g := fun x => (f x, g x i, g' x i)) (by fun_prop)

omit [IsSort valLang K S] [Finite ι] in
theorem exists_not_nearT {y y' : ι → S} (h : y ≠ y') : ∃ ρ : Γ K, 1 < ρ ∧ ¬ NearT ρ y y' := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  obtain ⟨ρ, hρ, h'⟩ := exists_not_near (K := K) hi
  exact ⟨ρ, hρ, fun h => h' (h i)⟩

/-- An infinite definable subset of a power of `S` has a point such that every neighbourhood of a
given radius contains infinitely many points of the set. This is Lemma 2.2 (b) of the paper. -/
theorem exists_infinite_nearT {A : Set (ι → S)} (hA : DefSet[K] A) (hinf : A.Infinite) {ρ : Γ K}
    (hρ : 1 < ρ) : ∃ y ∈ A, {y' | y' ∈ A ∧ NearT ρ y y'}.Infinite := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨ρ', hρ', htrans⟩ := exists_near_trans (K := K) (S := S) hρ
  have key (J : Finset ι) : ∃ W ⊆ A, DefSet[K] W ∧ W.Infinite ∧
      ∀ j ∈ J, ∃ s : S, ∀ y ∈ W, Near ρ' s (y j) := by
    induction J using Finset.induction_on with
    | empty => exact ⟨A, subset_rfl, hA, hinf, fun j hj => (Finset.notMem_empty j hj).elim⟩
    | insert j J hj ih =>
      obtain ⟨W, hWA, hW, hWinf, h⟩ := ih
      -- it suffices to find a coordinate `s` with infinitely many points near it
      have h₁ (s : S) (hs : {y | y ∈ W ∧ Near ρ' s (y j)}.Infinite) : ∃ W ⊆ A, DefSet[K] W ∧
          W.Infinite ∧ ∀ i ∈ insert j J, ∃ s : S, ∀ y ∈ W, Near ρ' s (y i) := by
        refine ⟨{y | y ∈ W ∧ Near ρ' s (y j)}, fun y hy => hWA hy.1, ?_, hs, fun i hi => ?_⟩
        · refine .and hW ?_
          exact (def_near (K := K) (S := S)).comp (g := fun y : ι → S => (ρ', s, y j))
            (by fun_prop)
        · rcases Finset.mem_insert.1 hi with rfl | hi
          · exact ⟨s, fun y hy => hy.2⟩
          · obtain ⟨s', hs'⟩ := h i hi
            exact ⟨s', fun y hy => hs' y hy.1⟩
      by_cases hP : ((fun y : ι → S => y j) '' W).Infinite
      · obtain ⟨s, -, hs⟩ := exists_infinite_near (K := K) (A := (fun y : ι → S => y j) '' W) (by
          change Def[K] fun x => ∃ y, y ∈ W ∧ y j = x
          fun_prop (disch := assumption)) hP hρ'
        refine h₁ s (Infinite.of_image (fun y : ι → S => y j) (hs.mono ?_))
        rintro _ ⟨⟨y, hy, rfl⟩, hs⟩
        exact ⟨y, ⟨hy, hs⟩, rfl⟩
      · by_contra hcon
        refine hWinf (((not_infinite.1 hP).biUnion fun s _ => not_infinite.1 fun hs =>
          hcon (h₁ s hs)).subset fun y hy => ?_)
        exact mem_biUnion (x := y j) ⟨y, hy, rfl⟩ ⟨hy, near_refl hρ'⟩
  obtain ⟨W, hWA, hW, hWinf, h⟩ := key Finset.univ
  choose s hs using fun j => h j (Finset.mem_univ j)
  obtain ⟨y, hy⟩ := hWinf.nonempty
  exact ⟨y, hWA hy, hWinf.mono fun y' hy' =>
    ⟨hWA hy', fun j => htrans (s j) _ _ (hs j y hy) (hs j y' hy')⟩⟩

/-- The isolated points of a subset of a power of `S`. -/
def isol (A : Set (ι → S)) : Set (ι → S) :=
  {y | y ∈ A ∧ ∃ ρ : Γ K, 1 < ρ ∧ ∀ y' ∈ A, NearT ρ y y' → y' = y}

/-- For a definable family of subsets of a power of `S` there is a number `N` such that every member
has at most `N` isolated points. This is Lemma 2.2 (c) of the paper. -/
theorem exists_encard_isol_le {A : X → Set (ι → S)} (hA : Def[K] A) :
    ∃ N : ℕ, ∀ c, (isol (K := K) (A c)).encard ≤ N := by
  -- the points that are isolated with the radius `ρ`
  let W (p : X × Γ K) : Set (ι → S) :=
    {y | y ∈ A p.1 ∧ 1 < p.2 ∧ ∀ y', y' ∈ A p.1 → NearT p.2 y y' → y' = y}
  have hW : Def[K] W := by fun_prop
  obtain ⟨N, hN⟩ := exists_infinite_or_encard_le hW
  have hfin (p : X × Γ K) : (W p).encard ≤ N := by
    refine (hN p).resolve_left fun hinf => ?_
    obtain ⟨y₀, hy₀⟩ := hinf.nonempty
    obtain ⟨y, hy, hinf'⟩ := exists_infinite_nearT (hW.isDefinableSetOver (by fun_prop)) hinf
      hy₀.2.1
    refine hinf' ((finite_singleton y).subset fun y' hy' => ?_)
    exact hy.2.2 y' hy'.1.1 hy'.2
  refine ⟨N, fun c => ?_⟩
  by_contra hc
  -- finitely many isolated points are isolated with a common radius
  obtain ⟨t, ht, ht'⟩ := exists_subset_encard_eq (s := isol (K := K) (A c)) (k := (N + 1 : ℕ)) (by
    rw [Nat.cast_add, Nat.cast_one]
    exact Order.add_one_le_of_lt (not_le.1 hc))
  choose! ρ hρ hρ' using fun y (hy : y ∈ t) => (ht hy).2
  obtain ⟨ρ₀, hρ₀, h⟩ := exists_one_lt_forall_le ((finite_of_encard_eq_coe ht').image ρ) (by
    rintro _ ⟨y, hy, rfl⟩
    exact hρ y hy)
  have h₁ : t ⊆ W (c, ρ₀) := fun y hy => ⟨(ht hy).1, hρ₀, fun y' hy' hyy' =>
    hρ' y hy y' hy' (nearT_mono hρ₀ (h _ ⟨y, hy, rfl⟩) hyy')⟩
  have h₂ := (encard_le_encard h₁).trans (hfin (c, ρ₀))
  rw [ht'] at h₂
  exact absurd h₂ (by exact_mod_cast Nat.not_succ_le_self N)

omit [IsSort valLang K X] in
/-- The set of the isolated points is definable. -/
@[fun_prop]
theorem def_isol {A : X → Set (ι → S)} (hA : Def[K] A) : Def[K] fun c => isol (K := K) (A c) := by
  change Def[K] fun c => {y | y ∈ A c ∧ ∃ ρ : Γ K, 1 < ρ ∧ ∀ y', y' ∈ A c → NearT ρ y y' → y' = y}
  fun_prop

omit [IsSort valLang K S] [Finite ι] in
/-- If a point `y` of `A` is not isolated, then every neighbourhood of `y` contains infinitely many
points of `A`. -/
theorem infinite_near_of_notMem_isol {A : Set (ι → S)} {y : ι → S} (hy : y ∈ A)
    (h : y ∉ isol (K := K) A) {ρ : Γ K} (hρ : 1 < ρ) : {y' | y' ∈ A ∧ NearT ρ y y'}.Infinite := by
  intro hfin
  -- a radius that separates `y` from the finitely many other points
  choose! σ hσ hσ' using fun y' (hy' : y ≠ y') => exists_not_nearT (K := K) hy'
  obtain ⟨ρ₀, hρ₀, h₀⟩ := exists_one_lt_forall_le
    (((hfin.sdiff (t := {y})).image σ).insert ρ) (by
      rintro _ (rfl | ⟨y', hy', rfl⟩)
      · exact hρ
      · exact hσ y' fun h' => hy'.2 h'.symm)
  refine h ⟨hy, ρ₀, hρ₀, fun y' hy' hyy' => ?_⟩
  by_contra hne
  have h₁ : NearT ρ y y' := nearT_mono hρ₀ (h₀ _ (mem_insert _ _)) hyy'
  exact hσ' y' (Ne.symm hne) (nearT_mono hρ₀
    (h₀ _ (mem_insert_of_mem _ ⟨y', ⟨⟨hy', h₁⟩, hne⟩, rfl⟩)) hyy')

end GermSort

end P0021
