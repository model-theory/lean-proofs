module

public import Formalized.Common.DefinableOver
public import Mathlib.GroupTheory.GroupExtension.Defs
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Definability
import Formalized.Common.CentralExtension
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Tactic.Group

/-!
# Definable central extensions

Let `K` be a structure, for example a real closed field, and let `G` be a group that is definable in
`K`. This means that the elements of `G` are given by tuples from `K`, by an injective map
`ι : G → (α → K)`, that the set of these tuples is definable, and that the graph of the
multiplication is definable. We consider extensions `1 → Γ → E → G → 1`, where `E` is only an
abstract group. The most important case is that of a central extension with a finite kernel `Γ`.

* `P0109.HasDefinableModel`: the extension is equivalent to a definable one. There are a definable
  group `Ê` and an isomorphism from `E` onto `Ê` such that the homomorphism `Ê → G` is definable.
  See `P0109.hasDefinableModel_iff` for a formulation with extensions.
* `P0109.HasDefinableCocycle`: there is a section `σ : G → E` with `σ(1) = 1` for which the cocycle
  is definable. The cocycle is the map `f : G × G → Γ` with `σ(g) σ(h) = f(g,h) σ(gh)`, and here
  this means that for every `γ ∈ Γ` the set of all pairs `(g,h)` with `f(g,h) = γ` is definable. The
  extension is then equivalent to the group `G ×_f Γ` in the introduction of the paper, and
  `P0109.hasDefinableCocycle_iff` is a formulation in these terms. If the extension is not central,
  then we also require that the values of `σ` commute with the elements of `Γ`.
* `P0109.HasDefinableCocycle.hasDefinableModel`: if `Γ` is finite, then an extension with a
  definable cocycle has a definable model. We assume that `K` contains `|Γ|` elements that are
  definable. If `K` is a field of characteristic `0`, then the natural numbers are such elements.
* `P0109.hasDefinableCocycle_of_splitting`: a split extension of a definable group has a definable
  cocycle.

All notions depend on a set `A` of parameters from `K`. For `A = ∅` they mean definability without
parameters.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v

namespace P0109

variable (L : Language.{u, v}) {K : Type*} [L.Structure K] (A : Set K)
  {Γ E G : Type*} [Group Γ] [Group E] [Group G] {α : Type}

/-- Let `G` be a group whose elements are given by tuples from `K`, by a map `ι : G → (α → K)`. An
extension `1 → Γ → E → G → 1` of abstract groups *has a definable model* if it is equivalent to a
definable extension. This means that there is an injective map `c` from `E` to some power `Kⁿ` such
that its image `Ê` is a definable set, the multiplication on `Ê` is definable, and the homomorphism
from `Ê` to `G` is definable. Definable means definable with parameters from `A`.

No condition on the homomorphism from `Γ` to `Ê` is needed. If `Γ` is finite and `K` has a definable
linear order, then the image of `Γ` is a finite definable set, and so all its elements are
definable. -/
def HasDefinableModel (S : GroupExtension Γ E G) (ι : G → α → K) : Prop :=
  ∃ (n : ℕ) (c : E → Fin n → K), Function.Injective c ∧
    A.Definable L (range c) ∧
    A.Definable L {p : (Fin n ⊕ Fin n) ⊕ Fin n → K |
      ∃ e f : E, p = Sum.elim (Sum.elim (c e) (c f)) (c (e * f))} ∧
    A.Definable L {p : Fin n ⊕ α → K | ∃ e : E, p = Sum.elim (c e) (ι (S.rightHom e))}

/-- An extension `1 → Γ → E → G → 1` *has a definable cocycle* if there is a section `σ : G → E`
with `σ(1) = 1` such that the values of `σ` commute with the elements of `Γ`, and such that for
every `γ ∈ Γ` the set of all pairs `(g,h)` with `σ(g) σ(h) = γ σ(gh)` is definable. If the extension
is central, then the condition that the values of `σ` commute with the elements of `Γ` is always
satisfied. -/
def HasDefinableCocycle (S : GroupExtension Γ E G) (ι : G → α → K) : Prop :=
  ∃ σ : S.Section, σ 1 = 1 ∧ (∀ (g : G) (γ : Γ), Commute (σ g) (S.inl γ)) ∧
    ∀ γ : Γ, A.Definable L {p : α ⊕ α → K |
      ∃ g h : G, p = Sum.elim (ι g) (ι h) ∧ σ g * σ h = S.inl γ * σ (g * h)}

variable {L A} {S : GroupExtension Γ E G} {ι : G → α → K}

theorem eq_sumElim_iff {β γ X : Type*} {p : β ⊕ γ → X} {x : β → X} {y : γ → X} :
    p = Sum.elim x y ↔ (fun i => p (.inl i)) = x ∧ (fun i => p (.inr i)) = y := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact (Sum.elim_comp_inl_inr p).symm

/-! ### Reformulations of the definitions -/

/-- A reformulation of the definition: an extension has a definable model if and only if it is
equivalent to an extension `S'` with the following properties. The middle group of `S'` is a
definable set `X` with a definable multiplication, and the homomorphism from `X` to `G` is
definable. -/
theorem hasDefinableModel_iff : HasDefinableModel L A S ι ↔
    ∃ (n : ℕ) (X : Set (Fin n → K)) (_ : Group X) (S' : GroupExtension Γ X G),
      Nonempty (S.Equiv S') ∧ A.Definable L X ∧
      A.Definable L {p : (Fin n ⊕ Fin n) ⊕ Fin n → K |
        ∃ x y : X, p = Sum.elim (Sum.elim x y) (x * y : X)} ∧
      A.Definable L {p : Fin n ⊕ α → K | ∃ x : X, p = Sum.elim x (ι (S'.rightHom x))} := by
  constructor
  · rintro ⟨n, c, hc, h1, h2, h3⟩
    let b : range c ≃ E := (Equiv.ofInjective c hc).symm
    let _ : Group (range c) := b.group
    let φ : E ≃* range c := b.mulEquiv.symm
    have hφ : ∀ e, (φ e : Fin n → K) = c e := fun e => rfl
    let S' : GroupExtension Γ (range c) G :=
      { inl := φ.toMonoidHom.comp S.inl
        rightHom := S.rightHom.comp φ.symm.toMonoidHom
        inl_injective := φ.injective.comp S.inl_injective
        range_inl_eq_ker_rightHom := by
          rw [MonoidHom.range_comp, S.range_inl_eq_ker_rightHom]
          exact Subgroup.map_equiv_eq_comap_symm φ _
        rightHom_surjective := S.rightHom_surjective.comp φ.symm.surjective }
    have hS' : ∀ e, S'.rightHom (φ e) = S.rightHom e := fun e =>
      congrArg S.rightHom (φ.symm_apply_apply e)
    refine ⟨n, range c, inferInstance, S', ⟨{ φ with
      inl_comm := rfl
      rightHom_comm := funext hS' }⟩, h1, ?_, ?_⟩
    · convert h2 using 2
      ext p
      constructor
      · rintro ⟨x, y, rfl⟩
        obtain ⟨e, rfl⟩ := φ.surjective x
        obtain ⟨f, rfl⟩ := φ.surjective y
        exact ⟨e, f, by rw [← map_mul, hφ, hφ, hφ]⟩
      · rintro ⟨e, f, rfl⟩
        exact ⟨φ e, φ f, by rw [← map_mul, hφ, hφ, hφ]⟩
    · convert h3 using 2
      ext p
      constructor
      · rintro ⟨x, rfl⟩
        obtain ⟨e, rfl⟩ := φ.surjective x
        exact ⟨e, by rw [hS', hφ]⟩
      · rintro ⟨e, rfl⟩
        exact ⟨φ e, by rw [hS', hφ]⟩
  · rintro ⟨n, X, _, S', ⟨φ⟩, h1, h2, h3⟩
    have hφ : Function.Surjective φ := φ.toMulEquiv.surjective
    have hS' : ∀ e, S'.rightHom (φ e) = S.rightHom e := φ.rightHom_map
    have hm : ∀ e f, φ (e * f) = φ e * φ f := map_mul φ
    refine ⟨n, fun e => (φ e : Fin n → K), Subtype.val_injective.comp φ.toMulEquiv.injective,
      ?_, ?_, ?_⟩
    · convert h1
      ext p
      constructor
      · rintro ⟨e, rfl⟩
        exact (φ e).2
      · intro hp
        obtain ⟨e, he⟩ := hφ ⟨p, hp⟩
        exact ⟨e, congrArg Subtype.val he⟩
    · convert h2 using 2
      ext p
      constructor
      · rintro ⟨e, f, rfl⟩
        exact ⟨φ e, φ f, by rw [← hm]⟩
      · rintro ⟨x, y, rfl⟩
        obtain ⟨e, rfl⟩ := hφ x
        obtain ⟨f, rfl⟩ := hφ y
        exact ⟨e, f, by rw [← hm]⟩
    · convert h3 using 2
      ext p
      constructor
      · rintro ⟨e, rfl⟩
        exact ⟨φ e, by rw [hS']⟩
      · rintro ⟨x, rfl⟩
        obtain ⟨e, rfl⟩ := hφ x
        exact ⟨e, by rw [hS']⟩

/-- A reformulation of the definition in terms of the cocycle: an extension has a definable cocycle
if and only if it is equivalent to the group `G ×_f Γ` for a map `f : G × G → Γ` with the following
properties. It is a normalized cocycle, that is, `f(g,1) = f(1,g) = 1` and
`f(g,h) f(gh,k) = f(h,k) f(g,hk)`, and for every `γ ∈ Γ` the set of all pairs `(g,h)` with
`f(g,h) = γ` is definable. The underlying set of `G ×_f Γ` is `G × Γ`, and the multiplication is
given by `(g,γ) (h,δ) = (g h, f(g,h) γ δ)`. -/
theorem hasDefinableCocycle_iff : HasDefinableCocycle L A S ι ↔
    ∃ f : G → G → Γ, (∀ g, f g 1 = 1 ∧ f 1 g = 1) ∧
      (∀ g h k, f g h * f (g * h) k = f h k * f g (h * k)) ∧
      (∃ φ : G × Γ ≃ E, (∀ p q, φ p * φ q = φ (p.1 * q.1, f p.1 q.1 * p.2 * q.2)) ∧
        (∀ γ, φ (1, γ) = S.inl γ) ∧ ∀ p, S.rightHom (φ p) = p.1) ∧
      ∀ γ : Γ, A.Definable L {p : α ⊕ α → K |
        ∃ g h : G, p = Sum.elim (ι g) (ι h) ∧ f g h = γ} := by
  constructor
  · rintro ⟨σ, hσ1, hσΓ, hσ⟩
    have hf : ∀ g h, ∃ γ, σ g * σ h = S.inl γ * σ (g * h) := by
      intro g h
      obtain ⟨γ, hγ⟩ : σ g * σ h * (σ (g * h))⁻¹ ∈ S.inl.range := by
        rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
        simp
      exact ⟨γ, by rw [hγ, inv_mul_cancel_right]⟩
    choose f hf using hf
    have hf' : ∀ g h γ, σ g * σ h = S.inl γ * σ (g * h) ↔ f g h = γ := by
      intro g h γ
      rw [hf, mul_left_inj, S.inl_injective.eq_iff]
    -- the values of the cocycle lie in the centre of `Γ`
    have hfΓ : ∀ g h γ, f g h * γ = γ * f g h := by
      intro g h γ
      refine S.inl_injective ?_
      have h1 : S.inl (f g h) = σ g * σ h * (σ (g * h))⁻¹ := by rw [hf, mul_inv_cancel_right]
      rw [map_mul, map_mul, h1]
      exact (((hσΓ g γ).mul_left (hσΓ h γ)).mul_left (hσΓ (g * h) γ).inv_left).eq
    refine ⟨f, fun g => ⟨(hf' g 1 1).1 ?_, (hf' 1 g 1).1 ?_⟩, fun g h k => ?_, ?_, fun γ => ?_⟩
    · rw [hσ1, mul_one, mul_one, map_one, one_mul]
    · rw [hσ1, one_mul, one_mul, map_one, one_mul]
    · have h1 : σ g * σ h * σ k = S.inl (f g h * f (g * h) k) * σ (g * h * k) := by
        rw [hf, mul_assoc, hf, ← mul_assoc, map_mul S.inl]
      have h2 : σ g * (σ h * σ k) = S.inl (f h k * f g (h * k)) * σ (g * (h * k)) := by
        rw [hf h k, ← mul_assoc, (hσΓ g _).eq, mul_assoc, hf, ← mul_assoc, map_mul S.inl]
      rw [← mul_assoc (σ g), h1, mul_assoc g, mul_left_inj] at h2
      exact S.inl_injective h2
    · have hb : Function.Bijective fun p : G × Γ => S.inl p.2 * σ p.1 := by
        constructor
        · rintro ⟨g, γ⟩ ⟨h, δ⟩ h1
          have h2 : g = h := by simpa using congrArg S.rightHom h1
          subst h2
          exact Prod.ext rfl (S.inl_injective (mul_right_cancel h1))
        · intro e
          obtain ⟨γ, hγ⟩ : e * (σ (S.rightHom e))⁻¹ ∈ S.inl.range := by
            rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
            simp
          exact ⟨(S.rightHom e, γ), by simp [hγ]⟩
      refine ⟨Equiv.ofBijective _ hb, ?_, fun γ => ?_, fun p => ?_⟩
      · rintro ⟨g, γ⟩ ⟨h, δ⟩
        change S.inl γ * σ g * (S.inl δ * σ h) = S.inl (f g h * γ * δ) * σ (g * h)
        calc S.inl γ * σ g * (S.inl δ * σ h) = S.inl γ * (σ g * S.inl δ) * σ h := by group
          _ = S.inl γ * S.inl δ * (σ g * σ h) := by rw [(hσΓ g δ).eq]; group
          _ = S.inl (f g h * γ * δ) * σ (g * h) := by
            rw [hf, mul_assoc (f g h), hfΓ, map_mul S.inl, map_mul S.inl, ← mul_assoc]
      · change S.inl γ * σ 1 = S.inl γ
        rw [hσ1, mul_one]
      · change S.rightHom (S.inl p.2 * σ p.1) = p.1
        simp
    · simpa only [hf'] using hσ γ
  · rintro ⟨f, hf1, -, ⟨φ, hφ, hφΓ, hφG⟩, hf⟩
    have h1 : ∀ g γ, φ (g, γ) = S.inl γ * φ (g, 1) := by
      intro g γ
      rw [← hφΓ, hφ]
      simp [hf1]
    have h2 : ∀ g γ, φ (g, γ) = φ (g, 1) * S.inl γ := by
      intro g γ
      rw [← hφΓ, hφ]
      simp [hf1]
    refine ⟨⟨fun g => φ (g, 1), fun g => hφG _⟩, ?_, fun g γ => (h2 g γ).symm.trans (h1 g γ),
      fun γ => ?_⟩
    · exact (hφΓ 1).trans (map_one _)
    · have h3 : ∀ g h, φ (g, 1) * φ (h, 1) = S.inl γ * φ (g * h, 1) ↔ f g h = γ := by
        intro g h
        rw [hφ, h1 (g * h) _, mul_left_inj, S.inl_injective.eq_iff, mul_one, mul_one]
      change A.Definable L {p | ∃ g h, p = Sum.elim (ι g) (ι h) ∧
        φ (g, 1) * φ (h, 1) = S.inl γ * φ (g * h, 1)}
      simpa only [h3] using hf γ

/-! ### From a cocycle to a definable group -/

/-- Suppose that the group `G` is definable, that the group `Γ` is finite, and that `K` contains
`|Γ|` definable elements. If an extension of `G` by `Γ` has a definable cocycle, then it has a
definable model. -/
theorem HasDefinableCocycle.hasDefinableModel [Finite α] [Finite Γ]
    (h : HasDefinableCocycle L A S ι) (hι : Function.Injective ι) (hG : A.Definable L (range ι))
    (hmul : A.Definable L {p : (α ⊕ α) ⊕ α → K |
      ∃ g h : G, p = Sum.elim (Sum.elim (ι g) (ι h)) (ι (g * h))})
    (hK : ∃ t : Γ → K, Function.Injective t ∧ ∀ γ, A.Definable₁ L {t γ}) :
    HasDefinableModel L A S ι := by
  obtain ⟨σ, -, hσΓ, hσ⟩ := h
  obtain ⟨t, ht, htA⟩ := hK
  -- every element of `E` can be written as `γ σ(g)`
  have h1 : ∀ e : E, ∃ γ : Γ, e = S.inl γ * σ (S.rightHom e) := by
    intro e
    have : e * (σ (S.rightHom e))⁻¹ ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, σ.rightHom_section,
        mul_inv_cancel]
    obtain ⟨γ, hγ⟩ := this
    exact ⟨γ, by rw [hγ, inv_mul_cancel_right]⟩
  choose k hk using h1
  have h2 : ∀ (γ : Γ) (g : G), S.rightHom (S.inl γ * σ g) = g := fun γ g => by simp
  have h3 : ∀ (γ : Γ) (g : G), k (S.inl γ * σ g) = γ := fun γ g => by
    have := hk (S.inl γ * σ g)
    rw [h2, mul_left_inj] at this
    exact (S.inl_injective this).symm
  have h4 : ∀ e f : E, ∀ ε : Γ, σ (S.rightHom e) * σ (S.rightHom f) =
      S.inl ε * σ (S.rightHom e * S.rightHom f) → k (e * f) = k e * k f * ε := by
    intro e f ε h
    have h5 : σ (S.rightHom e) * S.inl (k f) = S.inl (k f) * σ (S.rightHom e) := (hσΓ _ _).eq
    have h6 : e * f = S.inl (k e * k f * ε) * σ (S.rightHom e * S.rightHom f) := by
      calc e * f = S.inl (k e) * σ (S.rightHom e) * (S.inl (k f) * σ (S.rightHom f)) := by
            rw [← hk e, ← hk f]
        _ = S.inl (k e) * (σ (S.rightHom e) * S.inl (k f)) * σ (S.rightHom f) := by group
        _ = S.inl (k e) * S.inl (k f) * (σ (S.rightHom e) * σ (S.rightHom f)) := by
            rw [h5]; group
        _ = _ := by rw [h, map_mul S.inl, map_mul S.inl]; group
    rw [h6, h3]
  -- the coordinates of an element of `E` are the coordinates of its image in `G` and a label
  obtain ⟨n, ⟨b⟩⟩ := Finite.exists_equiv_fin (Option α)
  let c : E → Fin n → K := fun e i => (b.symm i).elim (t (k e)) (ι (S.rightHom e))
  have hc : ∀ (e : E) (p : Fin n → K), p = c e ↔
      (fun a => p (b (some a))) = ι (S.rightHom e) ∧ p (b none) = t (k e) := by
    intro e p
    constructor
    · rintro rfl
      simp [c]
    · rintro ⟨h, h'⟩
      funext i
      obtain ⟨o, rfl⟩ := b.surjective i
      cases o with
      | none => simpa [c] using h'
      | some a => simpa [c] using congrFun h a
  -- names for the definable sets
  obtain ⟨X, hX⟩ : ∃ X, X = range ι := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = {p : (α ⊕ α) ⊕ α → K |
    ∃ g h : G, p = Sum.elim (Sum.elim (ι g) (ι h)) (ι (g * h))} := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Γ → Set (α ⊕ α → K), ∀ γ, D γ = {p : α ⊕ α → K |
    ∃ g h : G, p = Sum.elim (ι g) (ι h) ∧ σ g * σ h = S.inl γ * σ (g * h)} := ⟨_, fun _ => rfl⟩
  have hX' : L.IsDefinableSetOver A X := isDefinableSetOver_iff_definable.2 (hX ▸ hG)
  have hM' : L.IsDefinableSetOver A M := isDefinableSetOver_iff_definable.2 (hM ▸ hmul)
  have hD' : ∀ γ, L.IsDefinableSetOver A (D γ) := fun γ =>
    isDefinableSetOver_iff_definable.2 (hD γ ▸ hσ γ)
  have htA' : ∀ γ, t γ ∈ L.dcl K A := htA
  refine ⟨n, c, ?_, ?_, ?_, ?_⟩
  · intro e f h
    obtain ⟨h5, h6⟩ := (hc f (c e)).1 h
    obtain ⟨h7, h8⟩ := (hc e (c e)).1 rfl
    rw [hk e, hk f, ht (h8.symm.trans h6), hι (h7.symm.trans h5)]
  · have h5 : range c = {p | (fun a => p (b (some a))) ∈ X ∧ ∃ γ, p (b none) = t γ} := by
      ext p
      rw [mem_ofPred_eq, hX]
      constructor
      · rintro ⟨e, rfl⟩
        obtain ⟨h5, h6⟩ := (hc e (c e)).1 rfl
        exact ⟨⟨_, h5.symm⟩, _, h6⟩
      · rintro ⟨⟨g, hg⟩, γ, hγ⟩
        exact ⟨S.inl γ * σ g, ((hc _ p).2 ⟨by rw [h2, hg], by rw [h3, hγ]⟩).symm⟩
    rw [h5, ← isDefinableSetOver_iff_definable]
    unfold IsDefinableSetOver
    simp only [mem_ofPred_eq]
    fun_prop (disch := first | assumption | exact htA' _)
  · have h5 : {p : (Fin n ⊕ Fin n) ⊕ Fin n → K |
          ∃ e f : E, p = Sum.elim (Sum.elim (c e) (c f)) (c (e * f))} =
        {p | ∃ γ δ ε : Γ,
          Sum.elim (Sum.elim (fun a => p (.inl (.inl (b (some a)))))
            (fun a => p (.inl (.inr (b (some a)))))) (fun a => p (.inr (b (some a)))) ∈ M ∧
          Sum.elim (fun a => p (.inl (.inl (b (some a)))))
            (fun a => p (.inl (.inr (b (some a))))) ∈ D ε ∧
          p (.inl (.inl (b none))) = t γ ∧ p (.inl (.inr (b none))) = t δ ∧
          p (.inr (b none)) = t (γ * δ * ε)} := by
      ext p
      simp only [mem_ofPred_eq, hM, hD]
      constructor
      · rintro ⟨e, f, h⟩
        rw [eq_sumElim_iff, eq_sumElim_iff, hc, hc, hc, map_mul] at h
        obtain ⟨⟨⟨h5, h6⟩, h7, h8⟩, h9, h10⟩ := h
        have h11 := hk (σ (S.rightHom e) * σ (S.rightHom f))
        rw [map_mul, σ.rightHom_section, σ.rightHom_section] at h11
        refine ⟨k e, k f, _, ⟨S.rightHom e, S.rightHom f, ?_⟩,
          ⟨S.rightHom e, S.rightHom f, ?_, h11⟩, h6, h8, ?_⟩
        · rw [← h5, ← h7, ← h9]
        · rw [← h5, ← h7]
        · rw [h10, h4 e f _ h11]
      · rintro ⟨γ, δ, ε, ⟨g, h, h5⟩, ⟨g', h', h6, h7⟩, h8, h9, h10⟩
        rw [eq_sumElim_iff, eq_sumElim_iff] at h5
        rw [eq_sumElim_iff] at h6
        obtain ⟨⟨h11, h12⟩, h13⟩ := h5
        obtain rfl := hι (h11.symm.trans h6.1)
        obtain rfl := hι (h12.symm.trans h6.2)
        have h14 : k (S.inl γ * σ g * (S.inl δ * σ h)) = γ * δ * ε := by
          rw [h4 (S.inl γ * σ g) (S.inl δ * σ h) ε (by rw [h2, h2, h7]), h3, h3]
        have h15 : S.rightHom (S.inl γ * σ g * (S.inl δ * σ h)) = g * h := by
          rw [map_mul S.rightHom (S.inl γ * σ g) (S.inl δ * σ h), h2, h2]
        refine ⟨S.inl γ * σ g, S.inl δ * σ h, ?_⟩
        rw [eq_sumElim_iff, eq_sumElim_iff, hc, hc, hc, h14, h15, h2, h2, h3, h3]
        exact ⟨⟨⟨h11, h8⟩, h12, h9⟩, h13, h10⟩
    rw [h5, ← isDefinableSetOver_iff_definable]
    unfold IsDefinableSetOver
    simp only [mem_ofPred_eq]
    fun_prop (disch := first | assumption | exact htA' _ | exact hD' _)
  · have h5 : {p : Fin n ⊕ α → K | ∃ e : E, p = Sum.elim (c e) (ι (S.rightHom e))} =
        {p | ((fun a => p (.inl (b (some a)))) ∈ X ∧ ∃ γ, p (.inl (b none)) = t γ) ∧
          (fun a => p (.inr a)) = fun a => p (.inl (b (some a)))} := by
      ext p
      simp only [mem_ofPred_eq, hX]
      constructor
      · rintro ⟨e, h⟩
        rw [eq_sumElim_iff, hc] at h
        exact ⟨⟨⟨_, h.1.1.symm⟩, _, h.1.2⟩, h.2.trans h.1.1.symm⟩
      · rintro ⟨⟨⟨g, hg⟩, γ, hγ⟩, h⟩
        refine ⟨S.inl γ * σ g, ?_⟩
        rw [eq_sumElim_iff, hc, h2, h3]
        exact ⟨⟨hg.symm, hγ⟩, h.trans hg.symm⟩
    rw [h5, ← isDefinableSetOver_iff_definable]
    unfold IsDefinableSetOver
    simp only [mem_ofPred_eq]
    fun_prop (disch := first | assumption | exact htA' _)

/-- Let `G` be a definable group. If there is a homomorphism `s : G → E` that is a section and whose
values commute with the elements of `Γ`, then the extension has a definable cocycle, namely the
trivial one. -/
theorem hasDefinableCocycle_of_splitting [Finite α] (hG : A.Definable L (range ι))
    (s : S.Splitting) (hs : ∀ (g : G) (γ : Γ), Commute (s g) (S.inl γ)) :
    HasDefinableCocycle L A S ι := by
  refine ⟨s.toSection, map_one s, hs, fun γ => ?_⟩
  obtain ⟨X, hX⟩ : ∃ X, X = range ι := ⟨_, rfl⟩
  have hX' : L.IsDefinableSetOver A X := isDefinableSetOver_iff_definable.2 (hX ▸ hG)
  have h : {p : α ⊕ α → K | ∃ g h : G, p = Sum.elim (ι g) (ι h) ∧ s g * s h = S.inl γ * s (g * h)} =
      {p | ((fun a => p (.inl a)) ∈ X ∧ (fun a => p (.inr a)) ∈ X) ∧ γ = 1} := by
    ext p
    simp only [mem_ofPred_eq, hX, eq_sumElim_iff]
    constructor
    · rintro ⟨g, h, ⟨h1, h2⟩, h3⟩
      rw [map_mul, eq_comm, mul_eq_right] at h3
      exact ⟨⟨⟨g, h1.symm⟩, ⟨h, h2.symm⟩⟩, S.inl_injective (h3.trans (map_one _).symm)⟩
    · rintro ⟨⟨⟨g, h1⟩, ⟨h, h2⟩⟩, rfl⟩
      exact ⟨g, h, ⟨h1.symm, h2.symm⟩, by rw [map_one, one_mul, map_mul]⟩
  refine isDefinableSetOver_iff_definable.1 ((congrArg (L.IsDefinableSetOver A) h).mpr ?_)
  unfold IsDefinableSetOver
  simp only [mem_ofPred_eq]
  fun_prop (disch := assumption)

/-! ### Fields -/

/-- In the language of rings, the addition and the multiplication of a field are definable. -/
instance definableField_ring {F : Type*} [Field F] [Ring.CompatibleRing F] :
    DefinableField Language.ring F where
  add := by
    have h := ((Term.var 0 + Term.var 1 : Language.ring.Term (Fin 2))).definableFun_realize (M := F)
    simpa using h
  mul := by
    have h := ((Term.var 0 * Term.var 1 : Language.ring.Term (Fin 2))).definableFun_realize (M := F)
    simpa using h

/-- A field of characteristic `0` contains arbitrarily many elements that are definable without
parameters, namely the natural numbers. -/
theorem exists_injective_definable (Γ : Type*) [Finite Γ] {F : Type*} [Field F] [CharZero F]
    [L.Structure F] [DefinableField L F] :
    ∃ t : Γ → F, Function.Injective t ∧ ∀ γ, (∅ : Set F).Definable₁ L {t γ} := by
  have h : ∀ n : ℕ, L.DefinableOver (∅ : Set F) fun _ : F => (n : F) := by
    intro n
    induction n with
    | zero => simpa using DefinableOver.zero
    | succ n ih => simpa using ih.add .one
  obtain ⟨n, ⟨b⟩⟩ := Finite.exists_equiv_fin Γ
  refine ⟨fun γ => ((b γ : ℕ) : F), fun γ δ hγδ => b.injective (Fin.ext (Nat.cast_injective hγδ)),
    fun γ => (h _).mem_dcl⟩

end P0109
