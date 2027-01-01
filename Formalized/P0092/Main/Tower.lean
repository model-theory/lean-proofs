module

public import Formalized.P0092.Choice
public import Formalized.P0092.Main.IntStep
public import Formalized.P0092.TowerDef

/-!
# P0092: the internal sequence of stages

We construct a sequence of good internal stages with all properties in `P0092.Tower`
(`P0092.Main.exists_internal_tower`). All terms of the tower are internal, and every internal term
is equal to a term of the tower for almost all `n`.

There are uncountably many internal terms, because their values for finitely many `n` are arbitrary.
But an internal term is determined up to almost all `n` by the number of its variables and by the
formula that defines it. So countably many internal terms are enough. We take one for each number
and each formula, and we close the set of these terms, together with the first stage, under the
steps of the construction (`P0092.exists_countable_closed`).
-/

@[expose] public section

open Filter FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula Encodable

namespace P0092.Main

set_option linter.concreteInstances false

variable [Models]

/-! ### Some internal terms -/

theorem intTerm_index : IntTerm ⟨0, fun n _ => n⟩ :=
  ⟨intFun_index, Eventually.of_forall fun n _ _ => Nat.le_self_pow two_ne_zero n⟩

theorem intTerm_var : IntTerm ⟨1, fun _ v => v 0⟩ :=
  ⟨intFun_id.getD (intFun_const 0), Eventually.of_forall fun _ _ h => (h 0).le⟩

theorem intTerm_seq {q : ℕ → ℕ} (hq : IntSeq q) (hle : ∀ᶠ n in 𝒰, q n ≤ n ^ 2) :
    IntTerm ⟨0, fun n _ => q n⟩ :=
  ⟨hq.intFun, hle.mono fun _ h _ _ => h⟩

theorem IntTerm.rename {t : Term} (ht : IntTerm t) {m : ℕ} (ρ : Fin t.1 → Fin m) :
    IntTerm ⟨m, fun n v => t.2 n (v ∘ ρ)⟩ :=
  ⟨ht.apply intFun_id fun i => (ρ i : ℕ), ht.le.mono fun _ h _ hv => h _ fun i => hv (ρ i)⟩

/-- The formula `φ` defines the term `t` with `m` variables. -/
def Defines (φ : Lₐ.BoundedFormula Empty 2) {m : ℕ} (t : ℕ → (Fin m → ℕ) → ℕ) : Prop :=
  ∀ᶠ n in 𝒰, ∀ p : List ℕ × ℕ, φ.Realize Empty.elim ![((n : ℕ) : K n), ((encode p : ℕ) : K n)] ↔
    p.2 = t n fun i => p.1.getD i 0

/-- Two terms that are defined by the same formula are equal for almost all `n`. -/
theorem Defines.unique {φ : Lₐ.BoundedFormula Empty 2} {m : ℕ} {t t' : ℕ → (Fin m → ℕ) → ℕ}
    (h : Defines φ t) (h' : Defines φ t') : ∀ᶠ n in 𝒰, ∀ v, t n v = t' n v := by
  filter_upwards [h, h'] with n h₁ h₂ v
  have hv : (fun i : Fin m => (List.ofFn v).getD i 0) = v := by
    funext i
    simp [List.getD]
  have := (h₂ (List.ofFn v, t n v)).1 ((h₁ (List.ofFn v, t n v)).2 (by simp only [hv]))
  simpa only [hv] using this

/-! ### The construction -/

/-- The good internal stages. -/
abbrev IStage : Type := {S : Stage // S.Good ∧ IsInternal S}

/-- The internal terms. -/
abbrev ITerm : Type := {t : Term // IntTerm t}

instance : Nonempty ITerm := ⟨⟨_, intTerm_index⟩⟩

/-- The requirements on the countable set of stages and terms. -/
inductive Requirement : Type
  /-- The next stage in the construction. -/
  | next
  /-- The `j`-th term that is used for the interpolation in the step to the next stage. -/
  | interpolant (j : ℕ)
  /-- The left endpoint of the interval of `e`. -/
  | lo (e : ℕ)
  /-- The right endpoint of the interval of `e`. -/
  | hi (e : ℕ)
  /-- Renaming of the variables. -/
  | rename (a m : ℕ) (ρ : Fin a → Fin m)

instance : Countable Requirement := by
  let f : Requirement → Unit ⊕ ℕ ⊕ ℕ ⊕ ℕ ⊕ (Σ a m : ℕ, Fin a → Fin m)
    | .next => .inl ()
    | .interpolant j => .inr (.inl j)
    | .lo e => .inr (.inr (.inl e))
    | .hi e => .inr (.inr (.inr (.inl e)))
    | .rename a m ρ => .inr (.inr (.inr (.inr ⟨a, m, ρ⟩)))
  refine Function.Injective.countable (f := f) ?_
  rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) h <;> cases h <;> rfl

/-- `r.Holds next ν l b` says that `b` satisfies the requirement `r` for the list `l`. Here
`next S σ τ` is the next stage, and `ν S σ τ` enumerates the interpolants. -/
def Requirement.Holds (next : IStage → ITerm → ITerm → IStage)
    (ν : IStage → ITerm → ITerm → ℕ → ITerm) :
    Requirement → List (IStage ⊕ ITerm) → IStage ⊕ ITerm → Prop
  | .next, l, b => ∃ S σ τ, l = [.inl S, .inr σ, .inr τ] ∧ b = .inl (next S σ τ)
  | .interpolant j, l, b => ∃ S σ τ, l = [.inl S, .inr σ, .inr τ] ∧ b = .inr (ν S σ τ j)
  | .lo e, l, b => ∃ (S : IStage) (h : IntTerm ⟨0, fun n _ => S.1.lo e n⟩),
      l = [.inl S] ∧ b = .inr ⟨_, h⟩
  | .hi e, l, b => ∃ (S : IStage) (h : IntTerm ⟨0, fun n _ => S.1.hi e n⟩),
      l = [.inl S] ∧ b = .inr ⟨_, h⟩
  | .rename a _ ρ, l, b => ∃ (t : ℕ → (Fin a → ℕ) → ℕ) (h : IntTerm ⟨a, t⟩), l = [.inr ⟨_, h⟩] ∧
      b = .inr ⟨_, h.rename ρ⟩

/-- **The internal tower.** There is a sequence of good internal stages with all properties in
`P0092.Tower`, whose terms are internal, such that every internal term agrees with a term of the
tower for almost all `n`. -/
theorem exists_internal_tower : ∃ 𝒯 : Tower, (∀ t ∈ 𝒯.𝕋, IntTerm t) ∧
    (∀ k, IsInternal (𝒯.S k)) ∧ ∀ (m : ℕ) (t : ℕ → (Fin m → ℕ) → ℕ), IntTerm ⟨m, t⟩ →
      ∃ t', (⟨m, t'⟩ : Term) ∈ 𝒯.𝕋 ∧ ∀ᶠ n in 𝒰, ∀ v, t n v = t' n v := by
  classical
  -- one step, with an enumeration of the terms that are used for the interpolation
  have hstep : ∀ (S : IStage) (σ τ : ITerm), ∃ (S' : IStage) (π : ℕ → ℕ) (ν : ℕ → ITerm),
      Step (Set.range fun j => (ν j).1) S.1 π S'.1 σ.1 τ.1 := by
    rintro ⟨S, hS, hI⟩ ⟨σ, hσ⟩ ⟨τ, hτ⟩
    obtain ⟨𝒩, π, S', h𝒩, h𝒩i, hS', hI', h⟩ := exists_internal_step hS hI hσ hτ
    obtain ⟨ν, hν⟩ := Set.countable_iff_exists_subset_range.1
      (h𝒩.countable.preimage Subtype.val_injective : {t : ITerm | t.1 ∈ 𝒩}.Countable)
    exact ⟨⟨S', hS', hI'⟩, π, ν, h.mono fun t ht => by
      obtain ⟨j, hj⟩ := hν (show (⟨t, h𝒩i t ht⟩ : ITerm) ∈ {t : ITerm | t.1 ∈ 𝒩} from ht)
      exact ⟨j, congrArg Subtype.val hj⟩⟩
  choose next π ν hnext using hstep
  -- one term for every number of variables and every formula
  let rep : ℕ × Lₐ.BoundedFormula Empty 2 → ITerm := fun p =>
    if h : ∃ t : ℕ → (Fin p.1 → ℕ) → ℕ, IntTerm ⟨p.1, t⟩ ∧ Defines p.2 t then
      ⟨⟨p.1, h.choose⟩, h.choose_spec.1⟩ else ⟨_, intTerm_index⟩
  have hrep : ∀ (m : ℕ) (t : ℕ → (Fin m → ℕ) → ℕ), IntTerm ⟨m, t⟩ →
      ∃ (φ : Lₐ.BoundedFormula Empty 2) (t' : ℕ → (Fin m → ℕ) → ℕ), (rep (m, φ)).1 = ⟨m, t'⟩ ∧
        ∀ᶠ n in 𝒰, ∀ v, t n v = t' n v := by
    intro m t ht
    obtain ⟨φ, hφ⟩ := ht.int
    have h : ∃ t : ℕ → (Fin m → ℕ) → ℕ, IntTerm ⟨m, t⟩ ∧ Defines φ t := ⟨t, ht, hφ⟩
    refine ⟨φ, h.choose, ?_, Defines.unique hφ h.choose_spec.2⟩
    simp only [rep, h, dite_true]
  -- a countable set of stages and terms that is closed under all requirements
  obtain ⟨𝒦, hs, h𝒦, hcl⟩ := exists_countable_closed
    (fun r l b => (∃ b', Requirement.Holds next ν r l b') → Requirement.Holds next ν r l b)
    (fun r l => by
      by_cases h : ∃ b', Requirement.Holds next ν r l b'
      · exact ⟨h.choose, fun _ => h.choose_spec⟩
      · exact ⟨.inr ⟨_, intTerm_index⟩, fun h' => absurd h' h⟩)
    ({.inl ⟨Stage.root, Stage.root_good, isInternal_root⟩, .inr ⟨_, intTerm_index⟩,
      .inr ⟨_, intTerm_var⟩} ∪ Set.range fun p => .inr (rep p))
    ((Set.toFinite _).countable.union (Set.countable_range _))
  have hcl' : ∀ r l b, (∀ a ∈ l, a ∈ 𝒦) → Requirement.Holds next ν r l b →
      ∃ b ∈ 𝒦, Requirement.Holds next ν r l b := fun r l b hl hb => by
    obtain ⟨b', hb', h⟩ := hcl r l hl
    exact ⟨b', hb', h ⟨b, hb⟩⟩
  have hnextmem : ∀ S σ τ, .inl S ∈ 𝒦 → .inr σ ∈ 𝒦 → .inr τ ∈ 𝒦 → .inl (next S σ τ) ∈ 𝒦 := by
    intro S σ τ hS hσ hτ
    obtain ⟨b, hb, S', σ', τ', hl, rfl⟩ := hcl' .next [.inl S, .inr σ, .inr τ] _
      (by simp [hS, hσ, hτ]) ⟨S, σ, τ, rfl, rfl⟩
    cases hl
    exact hb
  have hνmem : ∀ S σ τ j, .inl S ∈ 𝒦 → .inr σ ∈ 𝒦 → .inr τ ∈ 𝒦 → .inr (ν S σ τ j) ∈ 𝒦 := by
    intro S σ τ j hS hσ hτ
    obtain ⟨b, hb, S', σ', τ', hl, rfl⟩ := hcl' (.interpolant j) [.inl S, .inr σ, .inr τ] _
      (by simp [hS, hσ, hτ]) ⟨S, σ, τ, rfl, rfl⟩
    cases hl
    exact hb
  -- the set of terms, and an enumeration of all pairs
  set 𝕋 : Set ITerm := {t | .inr t ∈ 𝒦} with h𝕋
  have h𝕋c : 𝕋.Countable := h𝒦.preimage Sum.inr_injective
  have hid : (⟨_, intTerm_index⟩ : ITerm) ∈ 𝕋 := hs (by simp)
  obtain ⟨E, hE⟩ := (h𝕋c.prod h𝕋c).exists_eq_range ⟨(_, _), hid, hid⟩
  have hEmem : ∀ i, (E i).1 ∈ 𝕋 ∧ (E i).2 ∈ 𝕋 := fun i => by
    have : E i ∈ 𝕋 ×ˢ 𝕋 := hE ▸ ⟨i, rfl⟩
    exact this
  -- the sequence of stages
  let σ : ℕ → ITerm := fun k => (E k.unpair.1).1
  let τ : ℕ → ITerm := fun k => (E k.unpair.1).2
  let S : ℕ → IStage := fun k => Nat.rec ⟨Stage.root, Stage.root_good, isInternal_root⟩
    (fun k S => next S (σ k) (τ k)) k
  have hSk : ∀ k, .inl (S k) ∈ 𝒦 := by
    intro k
    induction k with
    | zero => exact hs (by simp [S])
    | succ k ih => exact hnextmem _ _ _ ih (hEmem _).1 (hEmem _).2
  have htop : ∀ k, ∀ e ∈ (S k).1.E, ∀ᶠ n in 𝒰, (S k).1.hi e n ≤ n ^ 2 := fun k => (S k).2.1.top
  let 𝒯 : Tower :=
    { 𝕋 := Subtype.val '' 𝕋
      S := fun k => (S k).1
      π := fun k => π (S k) (σ k) (τ k)
      σ := fun k => (σ k).1
      τ := fun k => (τ k).1
      countable := h𝕋c.image _
      zero := rfl
      good := fun k => (S k).2.1
      step := fun k => (hnext (S k) (σ k) (τ k)).mono (by
        rintro _ ⟨j, rfl⟩
        exact ⟨_, hνmem _ _ _ j (hSk k) (hEmem _).1 (hEmem _).2, rfl⟩)
      often := by
        rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ k₀
        obtain ⟨i, hi⟩ : (s, t) ∈ Set.range E := hE ▸ ⟨hs, ht⟩
        refine ⟨Nat.pair i k₀, Nat.right_le_pair i k₀, ?_, ?_⟩ <;> simp [σ, τ, hi]
      id_mem := ⟨_, hid, rfl⟩
      var_mem := ⟨_, (hs (by simp) : (⟨_, intTerm_var⟩ : ITerm) ∈ 𝕋), rfl⟩
      lo_mem := fun k e he => by
        have h : IntTerm ⟨0, fun n _ => (S k).1.lo e n⟩ := intTerm_seq ((S k).2.2.lo e he)
          ((htop k e he).mono fun n hn => (Nat.le_add_right _ _).trans hn)
        obtain ⟨b, hb, S', _, hl, rfl⟩ := hcl' (.lo e) [.inl (S k)] _ (by simp [hSk k])
          ⟨S k, h, rfl, rfl⟩
        cases hl
        exact ⟨_, hb, rfl⟩
      hi_mem := fun k e he => by
        have h : IntTerm ⟨0, fun n _ => (S k).1.hi e n⟩ :=
          intTerm_seq ((S k).2.2.hi he) (htop k e he)
        obtain ⟨b, hb, S', _, hl, rfl⟩ := hcl' (.hi e) [.inl (S k)] _ (by simp [hSk k])
          ⟨S k, h, rfl, rfl⟩
        cases hl
        exact ⟨_, hb, rfl⟩
      rename := by
        rintro _ ⟨⟨⟨a, t⟩, h⟩, ht, rfl⟩ m ρ
        obtain ⟨b, hb, t', _, hl, rfl⟩ := hcl' (.rename a m ρ) [.inr ⟨⟨a, t⟩, h⟩] _
          (fun b hb => List.mem_singleton.1 hb ▸ ht) ⟨t, h, rfl, rfl⟩
        cases hl
        exact ⟨_, hb, rfl⟩ }
  refine ⟨𝒯, ?_, fun k => (S k).2.2, fun m t ht => ?_⟩
  · rintro _ ⟨t, -, rfl⟩
    exact t.2
  · obtain ⟨φ, t', h, h'⟩ := hrep m t ht
    exact ⟨t', ⟨rep (m, φ), hs (.inr ⟨(m, φ), rfl⟩), h⟩, h'⟩

end P0092.Main
