module

public import Formalized.P0041.Basic
public import Formalized.Common.Hyperimaginary.Orbits
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The position of an element is a hyperimaginary that is not eliminable

We keep the assumptions of `Formalized.P0041.Basic`. "The elements `x` and `y` have the same
position" is a type-definable equivalence relation `E`. An automorphism fixes the class of an
element under `E` if and only if it preserves the positions. Suppose that this class is
interdefinable with a sequence of imaginaries, and let `e` be one of them. Then `e` has at most as
many conjugates as there are positions, and so it has only finitely many conjugates. If the group of
positions is divisible, then it has no proper subgroup of finite index, and so every automorphism
fixes `e`. But some automorphisms do not preserve the positions.

* `P0041.posClass`: the class of an element under `E`.
* `P0041.map_eq_self_of_divisible`: if the group of positions is divisible and an imaginary is fixed
  by all automorphisms that preserve the positions, then it is fixed by all automorphisms.
* `P0041.not_isEliminable_posClass`: the classes under `E` are not eliminable.

Section 5 of the paper proves this in a different way. It does not count conjugates. Instead it uses
quantifier elimination and small steps on the circle to show that a definable function is constant
on the elements at which no arrow starts, if it takes the same value at two such elements that have
the same position.
-/

@[expose] public noncomputable section

namespace P0041

open Cardinal FirstOrder Language Rounded

variable {P : Type} [NormedAddCommGroup P] {G : ℕ → Type} [∀ k, AddCommGroup (G k)]
  {R : Rounding P G} {𝕄 : Type 1} [R.lang.Structure 𝕄] {F : R.Frame 𝕄}

/-- The sort of the positions: elements modulo "`x` and `y` have the same position". -/
def posSort (hF : IsBig F) : HyperSort.{0, 0, 1, 0} R.lang 𝕄 where
  Index := Unit
  rel := (⊥ : Setoid P).comap fun x => F.pos (x ())
  typeDefinable := by
    have : {x : Unit ⊕ Unit → 𝕄 | F.pos (x (.inl ())) = F.pos (x (.inr ()))} = ⋂ k,
        {x | ((R.colourSymb k 0).formula₂ (.var (.inl ())) (.var (.inr ()))).Realize x} := by
      ext x
      have hx := F.comp_of_conn hF.conn (x (.inl ())) (x (.inr ()))
      simp [hF.fits.realize_colour, F.pos_eq_iff hx, hx]
    exact this ▸ .iInter fun k => (Set.empty_definable_iff.2 ⟨_, rfl⟩).typeDefinable

/-- The position of the element `x` as a hyperimaginary: the class of all elements that have the
same position as `x`. -/
def posClass (hF : IsBig F) (x : 𝕄) : Hyperimaginary.{0, 0, 1, 0} R.lang 𝕄 :=
  .of (posSort hF) fun _ => x

/-- Two elements have the same class if and only if they have the same position. -/
theorem posClass_eq_iff (hF : IsBig F) {x y : 𝕄} :
    posClass hF x = posClass hF y ↔ F.pos x = F.pos y :=
  Hyperimaginary.of_eq_of

theorem map_posClass (hF : IsBig F) (σ : 𝕄 ≃[R.lang] 𝕄) (x : 𝕄) :
    (posClass hF x).map σ = posClass hF (σ x) := rfl

/-- An automorphism fixes the class of `x` if and only if `x` and its image have the same
position. -/
theorem map_posClass_eq_iff (hF : IsBig F) {x : 𝕄} {σ : 𝕄 ≃[R.lang] 𝕄} :
    (posClass hF x).map σ = posClass hF x ↔ F.pos (σ x) = F.pos x :=
  posClass_eq_iff hF

/-- Every translation of the positions is given by an automorphism. -/
theorem exists_translation [ProperSpace P] [Nonempty 𝕄] [𝕄 ⊨ R.theory] (hF : IsBig F) (s : P) :
    ∃ σ : 𝕄 ≃[R.lang] 𝕄, ∀ x, F.pos (σ x) = F.pos x + s := by
  obtain ⟨a⟩ := ‹Nonempty 𝕄›
  obtain ⟨σ, -, hσ, -⟩ := exists_free hF F.closed_empty (F.closed_gen {a}) (Set.empty_subset _)
    ⟨a, F.subset_gen _ rfl⟩ s fun h => (Set.not_nonempty_empty h).elim
  exact ⟨σ, hσ⟩

section Shift

variable {e : Hyperimaginary.{0, 0, 1, 0} R.lang 𝕄}

/-- Let `e` be a hyperimaginary that is fixed by all automorphisms that preserve the positions. If
two automorphisms translate the positions by the same element, then they have the same effect on
`e`. -/
theorem map_eq_map_of_shift (he : ∀ σ ∈ Fix F ∅, e.map σ = e) {σ τ : 𝕄 ≃[R.lang] 𝕄} {s : P}
    (hσ : ∀ x, F.pos (σ x) = F.pos x + s) (hτ : ∀ x, F.pos (τ x) = F.pos x + s) :
    e.map σ = e.map τ := by
  refine Hyperimaginary.map_symm_eq_iff.1 ((Hyperimaginary.map_map σ τ.symm e).trans (he _ ?_))
  refine ⟨by simp, fun x => ?_⟩
  have := hτ (τ.symm (σ x))
  rw [τ.apply_symm_apply, hσ] at this
  exact (add_right_cancel this).symm

/-- A hyperimaginary that is fixed by all automorphisms that preserve the positions has only a small
number of conjugates, namely at most as many as there are positions. -/
theorem small_orbit (hF : IsBig F) (he : ∀ σ ∈ Fix F ∅, e.map σ = e) :
    Small.{0} {e' | ∃ σ : 𝕄 ≃[R.lang] 𝕄, e.map σ = e'} := by
  choose s hs using hF.fits.exists_shift hF.conn
  choose σ hσ using fun e' : {e' | ∃ σ : 𝕄 ≃[R.lang] 𝕄, e.map σ = e'} => e'.2
  refine small_of_injective (f := fun e' => s (σ e')) fun e₁ e₂ (h : s (σ e₁) = s (σ e₂)) =>
    Subtype.ext ?_
  rw [← hσ e₁, ← hσ e₂]
  exact map_eq_map_of_shift he (hs _) (h ▸ hs _)

/-- Suppose that the group of positions is divisible. If an imaginary is fixed by all automorphisms
that preserve the positions, then it is fixed by all automorphisms. -/
theorem map_eq_self_of_divisible [ProperSpace P] [Nonempty 𝕄] [𝕄 ⊨ R.theory] (hF : IsBig F)
    (hdiv : ∀ n : ℕ, n ≠ 0 → ∀ s : P, ∃ t : P, n • t = s) (hi : e.IsImaginary)
    (he : ∀ σ ∈ Fix F ∅, e.map σ = e) (σ : 𝕄 ≃[R.lang] 𝕄) : e.map σ = e := by
  have := (hi.finite_orbit hF.isMonster (small_orbit hF he)).fintype
  set O := {e' | ∃ σ : 𝕄 ≃[R.lang] 𝕄, e.map σ = e'}
  -- let `N` be the factorial of the number of conjugates; `σ` translates the positions by `N • t`
  obtain ⟨s, hσ⟩ := hF.fits.exists_shift hF.conn σ
  obtain ⟨t, rfl⟩ := hdiv (Nat.factorial (Fintype.card O)) (Nat.factorial_ne_zero _) s
  obtain ⟨τ, hτ⟩ := exists_translation hF t
  -- the powers of an automorphism `τ` that translates the positions by `t`
  have hpow (n : ℕ) : ∃ ρ : 𝕄 ≃[R.lang] 𝕄, (∀ x, F.pos (ρ x) = F.pos x + n • t) ∧
      e.map ρ = (Hyperimaginary.map τ)^[n] e := by
    induction n with
    | zero => exact ⟨.refl _ _, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨ρ, hρ, h⟩ := ih
      refine ⟨τ.comp ρ, fun x => ?_, ?_⟩
      · rw [Equiv.comp_apply, hτ, hρ, succ_nsmul, add_assoc]
      · rw [← Hyperimaginary.map_map, h, Function.iterate_succ_apply']
  obtain ⟨ρ, hρ, h⟩ := hpow (Nat.factorial (Fintype.card O))
  rw [map_eq_map_of_shift he hσ hρ, h]
  -- `τ` permutes the conjugates of `e`, and so its `N`-th power fixes them
  let f : O → O := fun e' => ⟨e'.1.map τ, by
    obtain ⟨_, ρ, rfl⟩ := e'
    exact ⟨τ.comp ρ, (Hyperimaginary.map_map ρ τ e).symm⟩⟩
  have hf : Function.Injective f := fun e₁ e₂ h =>
    Subtype.ext (Hyperimaginary.map_injective τ (congrArg Subtype.val h))
  exact (Function.isPeriodicPt_factorial_card_of_mem_periodicPts
    (hf.mem_periodicPts ⟨e, .refl _ _, e.map_refl⟩)).map (g := Subtype.val) fun _ => rfl

end Shift

/-- **The position of an element is not eliminable** if the group of positions is divisible and not
trivial. -/
theorem not_isEliminable_posClass [ProperSpace P] [Nonempty 𝕄] [𝕄 ⊨ R.theory] (hF : IsBig F)
    [Nontrivial P] (hdiv : ∀ n : ℕ, n ≠ 0 → ∀ s : P, ∃ t : P, n • t = s) (x : 𝕄) :
    ¬(posClass hF x).IsEliminable := by
  rintro ⟨I, e, hi, he⟩
  obtain ⟨s, hs⟩ := exists_ne (0 : P)
  obtain ⟨τ, hτ⟩ := exists_translation hF s
  -- every automorphism fixes the imaginaries `e i`, and so it fixes the position
  have := (map_posClass_eq_iff hF).1 <| (he τ).2 fun i =>
    map_eq_self_of_divisible hF hdiv (hi i)
      (fun σ hσ => (he σ).1 ((map_posClass_eq_iff hF).2 (hσ.2 x)) i) τ
  rw [hτ] at this
  exact hs (add_eq_left.1 this)

end P0041
