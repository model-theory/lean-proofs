module

public import Formalized.P0048.DeltaSystem
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Set.Finite.Lemmas

/-!
# P0048: conjugates of a group of automorphisms under a shift

Let `Ω` be a field with an automorphism `σ`, and let `G` be a group of automorphisms of `Ω`. The
conjugates `σ ^ j * g * σ ⁻¹ ^ j`, for `g ∈ G`, give another action of `G` on `Ω` for every `j`. We
look for infinitely many `j` such that these actions have a common refinement: for finitely many of
them there is a group `H` of automorphisms of `Ω` that acts on the conjugates `σ ^ j (Z)` of a given
finite set `Z` like the corresponding conjugates of `G`.

The situation is described by the structure `P0048.ShiftSystem`. In the application, `U` is a field,
`N` is an elementary subfield of `U` with an automorphism `σ`, and `a ∈ U` is transcendental
over `N`. The field `Ω` is the algebraic closure of `B = N(a)`, and `G` is the group of the
automorphisms of `Ω` over `U ∩ Ω`. The set `A` consists of the elements that are algebraic over `N`.
The assumption `ShiftSystem.exists_bound` holds because `U` has only finitely many extensions of
each degree. The involutions `ι i` describe the orders of `U`.

The main result is `P0048.ShiftSystem.exists_subgroup`.
-/

@[expose] public section

namespace P0048

variable {Ω : Type*} [Field Ω]

/-- The automorphisms of `Ω` that fix all elements of a set. -/
def fixer (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {γ | ∀ x ∈ S, γ x = x}
  one_mem' _ _ := rfl
  mul_mem' {γ γ'} h h' x hx := by rw [RingAut.mul_apply, h' x hx, h x hx]
  inv_mem' {γ} h x hx := by
    conv_lhs => rw [← h x hx]
    exact γ.symm_apply_apply x

theorem mem_fixer {S : Set Ω} {γ : RingAut Ω} : γ ∈ fixer S ↔ ∀ x ∈ S, γ x = x := Iff.rfl

theorem aut_apply_inv (γ : RingAut Ω) (x : Ω) : γ (γ⁻¹ x) = x := γ.apply_symm_apply x

theorem aut_inv_apply (γ : RingAut Ω) (x : Ω) : γ⁻¹ (γ x) = x := γ.symm_apply_apply x

theorem inv_apply_eq {γ : RingAut Ω} {x y : Ω} : γ⁻¹ x = y ↔ x = γ y := by
  constructor
  · rintro rfl
    exact (γ.apply_symm_apply x).symm
  · rintro rfl
    exact γ.symm_apply_apply y

/-- A group of automorphisms that maps a finite set to itself acts on it with finitely many
different permutations: the elements that fix the finite set form a subgroup of finite index. -/
theorem relIndex_fixer {D : Subgroup (RingAut Ω)} {Z : Finset Ω}
    (hZ : ∀ γ ∈ D, ∀ z ∈ Z, γ z ∈ Z) :
    (D ⊓ fixer (Z : Set Ω)).relIndex D ≠ 0 ∧
      (D ⊓ fixer (Z : Set Ω)).relIndex D ≤ Z.card.factorial := by
  classical
  have hZ' : ∀ γ : D, ∀ z, γ.1 z ∈ Z ↔ z ∈ Z := fun γ z =>
    ⟨fun h => by simpa using hZ _ (D.inv_mem γ.2) _ h, hZ _ γ.2 _⟩
  let f : D →* Equiv.Perm Z :=
    { toFun := fun γ => Equiv.Perm.subtypePerm γ.1.toEquiv (hZ' γ)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hker : f.ker = (D ⊓ fixer (Z : Set Ω)).subgroupOf D := by
    ext γ
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
    constructor
    · exact fun h => ⟨γ.2, fun z hz => congrArg Subtype.val (Equiv.ext_iff.1 h ⟨z, hz⟩)⟩
    · exact fun h => Equiv.ext fun z => Subtype.ext (h.2 z.1 z.2)
  rw [Subgroup.relIndex, ← hker, Subgroup.index_ker]
  refine ⟨Nat.card_pos.ne', ?_⟩
  calc Nat.card f.range ≤ Nat.card (Equiv.Perm Z) := Subgroup.card_le_card_group _
    _ = Z.card.factorial := by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_coe]

/-- The situation in which a group `G` of automorphisms of `Ω` is conjugated by the powers of an
automorphism `σ`. See the explanations at the beginning of the file. -/
structure ShiftSystem (Ω : Type*) [Field Ω] (I : Type*) where
  /-- The subfield that `G` fixes and that `σ` maps to itself. -/
  B : Subfield Ω
  /-- A set on which `σ` commutes with `G`. -/
  A : Set Ω
  /-- The group. -/
  G : Subgroup (RingAut Ω)
  /-- The shift. -/
  σ : RingAut Ω
  /-- A finite set. -/
  Z : Finset Ω
  /-- Involutions in `G`, one for each order. -/
  ι : I → RingAut Ω
  /-- Automorphisms that conjugate the shifted involutions back. -/
  δ : I → ℕ → RingAut Ω
  G_le : G ≤ fixer (B : Set Ω)
  σ_mem_B : ∀ x, σ x ∈ B ↔ x ∈ B
  σ_mem_A : ∀ x, σ x ∈ A ↔ x ∈ A
  apply_mem_A : ∀ γ ∈ fixer (B : Set Ω), ∀ x ∈ A, γ x ∈ A
  σ_comm : ∀ g ∈ G, ∀ x ∈ A, σ (g x) = g (σ x)
  apply_mem_Z : ∀ γ ∈ fixer (B : Set Ω), ∀ z ∈ Z, γ z ∈ Z
  exists_bound : ∃ κ : Ω, {y | ∃ g ∈ G, g κ = y}.Finite ∧ ∀ g ∈ G, g κ = κ →
    ∀ Z' : Finset Ω, Z'.card ≤ Z.card → (∀ h ∈ G, ∀ z ∈ Z', h z ∈ Z') → ∀ z ∈ Z', g z = z
  ι_mem : ∀ i, ι i ∈ G
  δ_mem : ∀ i j, δ i j ∈ fixer (B : Set Ω) ⊓ fixer A
  δ_conj : ∀ i j, δ i j * (σ ^ j * ι i * (σ ^ j)⁻¹) * (δ i j)⁻¹ = ι i

namespace ShiftSystem

variable {I : Type*} (s : ShiftSystem Ω I)

/-- The automorphisms over `B`. -/
abbrev Γ : Subgroup (RingAut Ω) := fixer (s.B : Set Ω)

/-- The action of `g` that is shifted by `σ ^ j`. -/
def shift (j : ℕ) (g : RingAut Ω) : RingAut Ω := s.σ ^ j * g * (s.σ ^ j)⁻¹

/-- The shifted finite set. -/
noncomputable def Zs (j : ℕ) : Finset Ω :=
  s.Z.map (s.σ ^ j : RingAut Ω).toEquiv.toEmbedding

theorem mem_Zs {j : ℕ} {z : Ω} : z ∈ s.Zs j ↔ (s.σ ^ j)⁻¹ z ∈ s.Z := by
  rw [Zs, Finset.mem_map_equiv]
  rfl

theorem pow_apply_mem_Zs {j : ℕ} {z : Ω} (hz : z ∈ s.Z) : (s.σ ^ j) z ∈ s.Zs j :=
  Finset.mem_map_of_mem _ hz

theorem shift_apply (j : ℕ) (g : RingAut Ω) (x : Ω) :
    s.shift j g x = (s.σ ^ j) (g ((s.σ ^ j)⁻¹ x)) := rfl

theorem shift_mul (j : ℕ) (g h : RingAut Ω) : s.shift j (g * h) = s.shift j g * s.shift j h := by
  simp only [shift, mul_assoc, inv_mul_cancel_left]

theorem shift_inv (j : ℕ) (g : RingAut Ω) : s.shift j g⁻¹ = (s.shift j g)⁻¹ := by
  simp only [shift, mul_inv_rev, inv_inv, mul_assoc]

theorem pow_mem_B (j : ℕ) (x : Ω) : (s.σ ^ j) x ∈ s.B ↔ x ∈ s.B := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', RingAut.mul_apply, s.σ_mem_B, ih]

theorem pow_mem_A (j : ℕ) (x : Ω) : (s.σ ^ j) x ∈ s.A ↔ x ∈ s.A := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', RingAut.mul_apply, s.σ_mem_A, ih]

theorem pow_comm (j : ℕ) {g : RingAut Ω} (hg : g ∈ s.G) {x : Ω} (hx : x ∈ s.A) :
    (s.σ ^ j) (g x) = g ((s.σ ^ j) x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', RingAut.mul_apply, RingAut.mul_apply, ih,
      s.σ_comm g hg _ ((s.pow_mem_A j x).2 hx)]

/-- On `A` the shifted action is the original one. -/
theorem shift_apply_of_mem (j : ℕ) {g : RingAut Ω} (hg : g ∈ s.G) {x : Ω} (hx : x ∈ s.A) :
    s.shift j g x = g x := by
  have hx' : (s.σ ^ j)⁻¹ x ∈ s.A := (s.pow_mem_A j _).1 (by rwa [aut_apply_inv])
  rw [shift_apply, s.pow_comm j hg hx', aut_apply_inv]

theorem shift_mem_Γ (j : ℕ) {g : RingAut Ω} (hg : g ∈ s.Γ) : s.shift j g ∈ s.Γ := by
  intro x hx
  have hx' : (s.σ ^ j)⁻¹ x ∈ s.B := (s.pow_mem_B j _).1 (by rwa [aut_apply_inv])
  rw [shift_apply, hg _ hx', aut_apply_inv]

theorem shift_inv_mem_Γ (j : ℕ) {g : RingAut Ω} (hg : g ∈ s.Γ) :
    (s.σ ^ j)⁻¹ * g * s.σ ^ j ∈ s.Γ := by
  intro x hx
  have h : g ((s.σ ^ j) x) = (s.σ ^ j) x := hg _ ((s.pow_mem_B j x).2 hx)
  change (s.σ ^ j)⁻¹ (g ((s.σ ^ j) x)) = x
  rw [h, aut_inv_apply]

theorem apply_mem_Zs (j : ℕ) {γ : RingAut Ω} (hγ : γ ∈ s.Γ) {z : Ω} (hz : z ∈ s.Zs j) :
    γ z ∈ s.Zs j := by
  rw [mem_Zs] at hz ⊢
  have h := s.apply_mem_Z _ (s.shift_inv_mem_Γ j hγ) _ hz
  rwa [RingAut.mul_apply, RingAut.mul_apply, aut_apply_inv] at h

/-- The automorphisms over `B` that fix `A` and the shifted finite set. -/
noncomputable def Λ (j : ℕ) : Subgroup s.Γ :=
  ((s.Γ ⊓ fixer s.A) ⊓ fixer (s.Zs j : Set Ω)).subgroupOf s.Γ

theorem mem_Λ {j : ℕ} {γ : s.Γ} :
    γ ∈ s.Λ j ↔ (∀ x ∈ s.A, γ.1 x = x) ∧ ∀ z ∈ s.Zs j, γ.1 z = z := by
  rw [Λ, Subgroup.mem_subgroupOf]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨γ.2, h.1⟩, h.2⟩⟩

instance normal_Λ (j : ℕ) : (s.Λ j).Normal where
  conj_mem γ hγ τ := by
    rw [mem_Λ] at hγ ⊢
    refine ⟨fun x hx => ?_, fun z hz => ?_⟩
    · change τ.1 (γ.1 (τ.1⁻¹ x)) = x
      rw [hγ.1 _ (s.apply_mem_A _ (s.Γ.inv_mem τ.2) x hx), aut_apply_inv]
    · change τ.1 (γ.1 (τ.1⁻¹ z)) = z
      rw [hγ.2 _ (s.apply_mem_Zs j (s.Γ.inv_mem τ.2) hz), aut_apply_inv]

/-- The automorphisms over `B` that fix `A`. -/
def D : Subgroup s.Γ := (s.Γ ⊓ fixer s.A).subgroupOf s.Γ

theorem mem_D {γ : s.Γ} : γ ∈ s.D ↔ ∀ x ∈ s.A, γ.1 x = x := by
  rw [D, Subgroup.mem_subgroupOf]
  exact ⟨fun h => h.2, fun h => ⟨γ.2, h⟩⟩

theorem card_Zs (j : ℕ) : (s.Zs j).card = s.Z.card := Finset.card_map _

theorem relIndex_Λ (j : ℕ) :
    (s.Λ j).relIndex s.D ≠ 0 ∧ (s.Λ j).relIndex s.D ≤ s.Z.card.factorial := by
  rw [Λ, D, Subgroup.relIndex_subgroupOf inf_le_left, ← s.card_Zs j]
  exact relIndex_fixer fun γ hγ z hz => s.apply_mem_Zs j hγ.1 hz

/-- Among infinitely many indices there are infinitely many with the same value of a function into a
finite set. -/
theorem _root_.P0048.exists_infinite_fiber {β : Type*} [Finite β] {J : Set ℕ} (hJ : J.Infinite)
    (f : ℕ → β) : ∃ b, {j ∈ J | f j = b}.Infinite := by
  by_contra! h
  refine hJ ((Set.finite_iUnion h).subset fun j hj => ?_)
  exact Set.mem_iUnion.2 ⟨f j, hj, rfl⟩

/-- Infinitely many of the shifted actions of `G` agree on a given one of the shifted finite sets,
and so do the automorphisms `δ i j`. -/
theorem exists_infinite_agree [Finite I] {J : Set ℕ} (hJ : J.Infinite) (j₀ : ℕ) :
    ∃ J' ⊆ J, J'.Infinite ∧ ∀ j ∈ J', ∀ j' ∈ J',
      (∀ g ∈ s.G, ∀ z ∈ s.Zs j₀, s.shift j g z = s.shift j' g z) ∧
      ∀ i, ∀ z ∈ s.Zs j₀, s.δ i j z = s.δ i j' z := by
  obtain ⟨κ, hκ, hfix⟩ := s.exists_bound
  have : Finite {y | ∃ g ∈ s.G, g κ = y} := hκ
  choose g hg hgκ using fun y : {y | ∃ g ∈ s.G, g κ = y} => y.2
  let f (j : ℕ) : ({y | ∃ g ∈ s.G, g κ = y} → s.Zs j₀ → s.Zs j₀) × (I → s.Zs j₀ → s.Zs j₀) :=
    ⟨fun y z => ⟨s.shift j (g y) z, s.apply_mem_Zs j₀ (s.shift_mem_Γ j (s.G_le (hg y))) z.2⟩,
      fun i z => ⟨s.δ i j z, s.apply_mem_Zs j₀ (s.δ_mem i j).1 z.2⟩⟩
  obtain ⟨b, hb⟩ := exists_infinite_fiber hJ f
  refine ⟨_, Set.sep_subset _ _, hb, fun j hj j' hj' => ?_⟩
  have hjj : f j = f j' := hj.2.trans hj'.2.symm
  refine ⟨fun h hh z hz => ?_, fun i z hz =>
    congrArg Subtype.val (congrFun (congrFun (congrArg Prod.snd hjj) i) ⟨z, hz⟩)⟩
  -- It suffices to consider one element of `G` for every conjugate of `κ`.
  have key : ∀ j, s.shift j h z = s.shift j (g ⟨h κ, h, hh, rfl⟩) z := by
    intro j
    have hmem : (g ⟨h κ, h, hh, rfl⟩)⁻¹ * h ∈ s.G := s.G.mul_mem (s.G.inv_mem (hg _)) hh
    have h₁ := hfix _ hmem (inv_apply_eq.2 (hgκ ⟨h κ, h, hh, rfl⟩).symm)
      ((s.Zs j₀).map (s.σ ^ j : RingAut Ω)⁻¹.toEquiv.toEmbedding)
      (by rw [Finset.card_map, card_Zs]) (fun τ hτ y hy => ?_) ((s.σ ^ j)⁻¹ z)
      (Finset.mem_map_of_mem _ hz)
    · rw [shift_apply, shift_apply]
      exact congrArg _ (inv_apply_eq.1 h₁)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
      have h₂ := s.apply_mem_Zs j₀ (s.shift_mem_Γ j (s.G_le hτ)) hx
      refine Finset.mem_map.2 ⟨_, h₂, ?_⟩
      change (s.σ ^ j)⁻¹ ((s.σ ^ j) (τ ((s.σ ^ j)⁻¹ x))) = τ ((s.σ ^ j)⁻¹ x)
      rw [aut_inv_apply]
  rw [key j, key j']
  exact congrArg Subtype.val
    (congrFun (congrFun (congrArg Prod.fst hjj) ⟨h κ, h, hh, rfl⟩) ⟨z, hz⟩)

/-- **A common refinement of the shifted actions.** For every `k` there are indices
`j 0 < ⋯ < j (k - 1)` and a group `H` of automorphisms over `B` with the following properties. On
`A` the groups `H` and `G` act in the same way. Every element of `H` acts on all the shifted finite
sets with the indices `j r` like the shifts of one element of `G`. For every `i` a conjugate of
`ι i` belongs to `H`. -/
theorem exists_subgroup [Finite I] (k : ℕ) : ∃ j : Fin k → ℕ, StrictMono j ∧ ∃ H ≤ s.Γ,
    (∀ g ∈ s.G, ∃ γ ∈ H, ∀ x ∈ s.A, γ x = g x) ∧
    (∀ γ ∈ H, ∃ g ∈ s.G, (∀ x ∈ s.A, γ x = g x) ∧
      ∀ r, ∀ z ∈ s.Zs (j r), γ z = s.shift (j r) g z) ∧
    ∀ i, ∃ δ ∈ s.Γ ⊓ fixer s.A, δ⁻¹ * s.ι i * δ ∈ H ∧
      ∀ r, ∀ z ∈ s.Zs (j r), δ z = s.δ i (j r) z := by
  obtain ⟨S, hS, J, hJ, hJS, hsel⟩ := exists_delta_system s.Λ (D := s.D)
    (fun j γ hγ => s.mem_D.2 (s.mem_Λ.1 hγ).1) s.relIndex_Λ
  obtain ⟨j₀, hj₀⟩ := hJ.nonempty
  obtain ⟨J', hJ', hJ'inf, hagree⟩ := s.exists_infinite_agree hJ j₀
  obtain ⟨j, hj, hjJ, hlift⟩ := hsel J' hJ' hJ'inf k
  obtain ⟨j₁, hj₁⟩ := hJ'inf.nonempty
  -- The common refinement.
  let H : Subgroup (RingAut Ω) :=
    { carrier := {γ | γ ∈ s.Γ ∧ ∃ g ∈ s.G, (∀ x ∈ s.A, γ x = g x) ∧
        ∀ r, ∀ z ∈ s.Zs (j r), γ z = s.shift (j r) g z}
      one_mem' := ⟨s.Γ.one_mem, 1, s.G.one_mem, fun _ _ => rfl, fun r z _ => by
        rw [shift, mul_one, mul_inv_cancel]⟩
      mul_mem' := by
        rintro γ γ' ⟨hγ, g, hg, hgA, hgZ⟩ ⟨hγ', g', hg', hgA', hgZ'⟩
        refine ⟨s.Γ.mul_mem hγ hγ', g * g', s.G.mul_mem hg hg', fun x hx => ?_, fun r z hz => ?_⟩
        · rw [RingAut.mul_apply, RingAut.mul_apply, hgA' x hx,
            hgA _ (s.apply_mem_A _ (s.G_le hg') x hx)]
        · rw [RingAut.mul_apply, hgZ' r z hz, hgZ r _ (s.apply_mem_Zs _
            (s.shift_mem_Γ _ (s.G_le hg')) hz), shift_mul, RingAut.mul_apply]
      inv_mem' := by
        rintro γ ⟨hγ, g, hg, hgA, hgZ⟩
        refine ⟨s.Γ.inv_mem hγ, g⁻¹, s.G.inv_mem hg, fun x hx => ?_, fun r z hz => ?_⟩
        · rw [inv_apply_eq, hgA _ (s.apply_mem_A _ (s.G_le (s.G.inv_mem hg)) x hx), aut_apply_inv]
        · rw [inv_apply_eq, hgZ r _ (s.apply_mem_Zs _ (s.shift_mem_Γ _ (s.G_le
            (s.G.inv_mem hg))) hz), shift_inv, aut_apply_inv] }
  refine ⟨j, hj, H, fun γ hγ => hγ.1, fun g hg => ?_, fun γ hγ => hγ.2, fun i => ?_⟩
  · -- The shifts of `g` have a common approximation.
    have hmem (j : ℕ) : s.shift j g ∈ s.Γ := s.shift_mem_Γ j (s.G_le hg)
    obtain ⟨γ, hγ, hγZ⟩ := hlift ⟨_, hmem j₁⟩ (fun r => ⟨_, hmem (j r)⟩) fun r => by
      refine hJS j₀ hj₀ (s.mem_Λ.2 ⟨fun x hx => ?_, fun z hz => ?_⟩)
      · change (s.shift j₁ g)⁻¹ (s.shift (j r) g x) = x
        rw [inv_apply_eq, s.shift_apply_of_mem _ hg hx, s.shift_apply_of_mem _ hg hx]
      · exact (inv_apply_eq (γ := s.shift j₁ g)).2 ((hagree _ (hjJ r) _ hj₁).1 g hg z hz)
    have hγA : ∀ x ∈ s.A, γ.1 x = g x := fun x hx =>
      (inv_apply_eq.1 (s.mem_D.1 (hS hγ) x hx)).trans (s.shift_apply_of_mem _ hg hx)
    exact ⟨γ.1, ⟨γ.2, g, hg, hγA, fun r z hz => inv_apply_eq.1 ((s.mem_Λ.1 (hγZ r)).2 z hz)⟩, hγA⟩
  · -- The automorphisms `δ i j` have a common approximation.
    obtain ⟨δ, hδ, hδZ⟩ := hlift ⟨_, (s.δ_mem i j₁).1⟩ (fun r => ⟨_, (s.δ_mem i (j r)).1⟩)
      fun r => by
        refine hJS j₀ hj₀ (s.mem_Λ.2 ⟨fun x hx => ?_, fun z hz => ?_⟩)
        · change (s.δ i j₁)⁻¹ (s.δ i (j r) x) = x
          rw [inv_apply_eq, (s.δ_mem i (j r)).2 x hx, (s.δ_mem i j₁).2 x hx]
        · exact (inv_apply_eq (γ := s.δ i j₁)).2 ((hagree _ (hjJ r) _ hj₁).2 i z hz)
    have hδA : ∀ x ∈ s.A, δ.1 x = x := fun x hx =>
      (inv_apply_eq.1 (s.mem_D.1 (hS hδ) x hx)).trans ((s.δ_mem i j₁).2 x hx)
    have hδZ' : ∀ r, ∀ z ∈ s.Zs (j r), δ.1 z = s.δ i (j r) z := fun r z hz =>
      inv_apply_eq.1 ((s.mem_Λ.1 (hδZ r)).2 z hz)
    refine ⟨δ.1, ⟨δ.2, hδA⟩, ⟨s.Γ.mul_mem (s.Γ.mul_mem (s.Γ.inv_mem δ.2) (s.G_le (s.ι_mem i))) δ.2,
      s.ι i, s.ι_mem i, fun x hx => ?_, fun r z hz => ?_⟩, hδZ'⟩
    · change δ.1⁻¹ (s.ι i (δ.1 x)) = s.ι i x
      rw [hδA x hx, inv_apply_eq, hδA _ (s.apply_mem_A _ (s.G_le (s.ι_mem i)) x hx)]
    · change δ.1⁻¹ (s.ι i (δ.1 z)) = _
      have hz' := s.apply_mem_Zs (j r) (s.shift_mem_Γ (j r) (s.G_le (s.ι_mem i))) hz
      rw [inv_apply_eq, hδZ' r _ hz', hδZ' r z hz]
      have h := RingEquiv.congr_fun (mul_inv_eq_iff_eq_mul.1 (s.δ_conj i (j r))) z
      exact h.symm

end ShiftSystem

end P0048
