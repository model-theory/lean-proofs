module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# P0128: groups that are determined by commutators and `p`-th powers

Let `p` be a prime, and let `V` and `C` be vector spaces over the field with `p` elements. We
consider groups `G` with a central subgroup that is identified with `C`, such that `G / C` is
identified with `V` (`P0128.IsExtension`). The commutator `[x, y]` and the power `x ^ p` belong to
`C` and depend only on the images of `x` and `y` in `V`. So they are given by functions
`b : V × V → C` and `q : V → C`.

* `P0128.IsExtension.exists_mulEquiv`: **the lifting lemma.** Two groups with the same `V`, `C`, `b`
  and `q` are isomorphic, by an isomorphism that is the identity on `C` and on `V`.
* `P0128.IsExtension.exists_mulEquiv_extending`: the isomorphism can be chosen as an extension of a
  given partial isomorphism.
* `P0128.IsExtension.exists_mulEquiv_of_addEquiv`, `P0128.IsExtension.exists_monoidHom`: an
  isomorphism, or a homomorphism, between two spaces that is compatible with the commutators and the
  `p`-th powers is induced by an isomorphism, or a homomorphism, of the groups.
* `P0128.exists_group_of_biadditive`: a biadditive map from `W × W` to `A` gives a group on the set
  `W × A`. This gives examples of such groups.

The proof does not use normal forms. Let `G` and `H` be two such groups. The pairs `(g, h)` whose
entries have the same image in `V` form a group `E`. Its commutators and `p`-th powers belong to the
diagonal copy `D = {(z, z)}` of `C`, because they are given by the same functions in both entries.
So `E / D` is a vector space, and it contains the image of `{(1, z)}`, which is a copy of `C`. A
linear retraction of `E / D` onto this copy gives a homomorphism `χ : E → C` with `χ(z, z) = 1` and
`χ(1, z) = z`. The kernel of `χ` is the graph of an isomorphism between `G` and `H`. If a partial
isomorphism is given, then one takes its graph in place of `D`.
-/

@[expose] public section

namespace P0128

open scoped commutatorElement

/-! ### Groups from biadditive maps -/

section Biadditive

variable {W A : Type*} [AddCommGroup W] [AddCommGroup A]

/-- Let `β` be a biadditive map from `W × W` to `A`, where `W` and `A` are abelian groups. The
product `(v, a) (w, b) = (v + w, a + b + β(v, w))` makes `W × A` a group. -/
theorem exists_group_of_biadditive (β : W →+ W →+ A) :
    ∃ _ : Group (W × A), ∀ x y : W × A, x * y = (x.1 + y.1, x.2 + y.2 + β x.1 y.1) := by
  let _ : Mul (W × A) := ⟨fun x y => (x.1 + y.1, x.2 + y.2 + β x.1 y.1)⟩
  let _ : One (W × A) := ⟨(0, 0)⟩
  let _ : Inv (W × A) := ⟨fun x => (-x.1, -x.2 + β x.1 x.1)⟩
  have hmul (x y : W × A) : x * y = (x.1 + y.1, x.2 + y.2 + β x.1 y.1) := rfl
  have hone : (1 : W × A) = (0, 0) := rfl
  have hinv (x : W × A) : x⁻¹ = (-x.1, -x.2 + β x.1 x.1) := rfl
  refine ⟨Group.ofLeftAxioms (fun x y z => Prod.ext (add_assoc _ _ _) ?_)
    (fun x => Prod.ext (zero_add _) ?_) fun x => Prod.ext (neg_add_cancel _) ?_, fun _ _ => rfl⟩
  · simp only [hmul, map_add, AddMonoidHom.add_apply]
    abel
  · simp [hmul, hone]
  · simp [hmul, hone, hinv]

variable {β : W →+ W →+ A} [Group (W × A)]
  (hβ : ∀ x y : W × A, x * y = (x.1 + y.1, x.2 + y.2 + β x.1 y.1))

include hβ

/-- The unit element of the group in `P0128.exists_group_of_biadditive`. -/
theorem one_eq_of_biadditive : (1 : W × A) = (0, 0) := by
  have h : ((0, 0) : W × A) * (0, 0) = (0, 0) := by simp [hβ]
  exact (mul_eq_left.1 h).symm

/-- The commutators in the group in `P0128.exists_group_of_biadditive`. -/
theorem commutator_eq_of_biadditive (x y : W × A) : ⁅x, y⁆ = (0, β x.1 y.1 - β y.1 x.1) := by
  have h : x * y = (0, β x.1 y.1 - β y.1 x.1) * (y * x) := by
    simp only [hβ, map_zero, AddMonoidHom.zero_apply]
    exact Prod.ext (by simp [add_comm]) (by simp only; abel)
  rw [commutatorElement_def, h]
  simp only [mul_assoc, mul_inv_cancel, mul_one]

/-- The powers in the group in `P0128.exists_group_of_biadditive`, if `β(v, v) = 0` for all `v`. -/
theorem pow_eq_of_biadditive (hβ' : ∀ v, β v v = 0) (x : W × A) (k : ℕ) :
    x ^ k = (k • x.1, k • x.2) := by
  induction k with
  | zero => simp [one_eq_of_biadditive hβ]
  | succ k ih => rw [pow_succ, ih, hβ, map_nsmul, AddMonoidHom.nsmul_apply, hβ', smul_zero,
      add_zero, succ_nsmul, succ_nsmul]

end Biadditive

/-! ### Extensions and the lifting lemma -/

/-- The group `G` is an extension of the space `V` by the space `C`, where `C` is central, with the
commutators `b` and the `p`-th powers `q`. Here `π` is the projection of `G` onto `V`, and `ι` is
the embedding of `C` into `G`. -/
structure IsExtension (p : ℕ) {G V C : Type*} [Group G] [AddCommGroup V] [AddCommGroup C]
    (π : G →* Multiplicative V) (ι : Multiplicative C →* G) (b : V → V → C) (q : V → C) : Prop where
  surjective : Function.Surjective π
  injective : Function.Injective ι
  exact : ∀ x, π x = 1 ↔ ∃ z, ι z = x
  central : ∀ z x, Commute (ι z) x
  commutator : ∀ x y, ⁅x, y⁆ = ι (.ofAdd (b (π x).toAdd (π y).toAdd))
  pow : ∀ x, x ^ p = ι (.ofAdd (q (π x).toAdd))

variable {p : ℕ} [Fact p.Prime] {G H V C : Type*} [Group G] [Group H] [AddCommGroup V]
  [AddCommGroup C] [Module (ZMod p) C] {πG : G →* Multiplicative V} {ιG : Multiplicative C →* G}
  {πH : H →* Multiplicative V} {ιH : Multiplicative C →* H} {b : V → V → C} {q : V → C}

/-- The homomorphism `χ` on the group of all pairs `(g, h)` with the same image in `V`. -/
private theorem IsExtension.exists_hom (hG : IsExtension p πG ιG b q)
    (hH : IsExtension p πH ιH b q) {S : Type*} [Group S] {j : S →* G} {f : S →* H}
    (hπ : ∀ x, πH (f x) = πG (j x)) (h1 : ∀ x, j x = 1 → f x = 1)
    (hι : ∀ z, ∃ x, j x = ιG z ∧ f x = ιH z) :
    ∃ χ : (πG.comp (MonoidHom.fst G H)).eqLocus (πH.comp (MonoidHom.snd G H)) →* Multiplicative C,
      (∀ x h, χ ⟨(j x, f x), h⟩ = 1) ∧ ∀ z h, χ ⟨(1, ιH z), h⟩ = z := by
  set E := (πG.comp (MonoidHom.fst G H)).eqLocus (πH.comp (MonoidHom.snd G H))
  have hE (e : E) : πG e.1.1 = πH e.1.2 := e.2
  have hιH (z) : πH (ιH z) = 1 := (hH.exact _).2 ⟨z, rfl⟩
  -- the graph of the partial isomorphism, and the copy of `C` in the second group
  let δ : S →* E := (j.prod f).codRestrict E fun x => (hπ x).symm
  let κ : Multiplicative C →* E := ((1 : Multiplicative C →* G).prod ιH).codRestrict E fun z =>
    πG.map_one.trans (hιH z).symm
  have hδ {e : E} (z) (h₁ : ιG z = e.1.1) (h₂ : ιH z = e.1.2) : e ∈ δ.range := by
    obtain ⟨x, hx, hx'⟩ := hι z
    exact ⟨x, Subtype.ext (Prod.ext (hx.trans h₁) (hx'.trans h₂))⟩
  have hcomm (e e' : E) : ⁅e, e'⁆ ∈ δ.range :=
    hδ _ (hG.commutator e.1.1 e'.1.1).symm (by
      refine Eq.trans ?_ (hH.commutator e.1.2 e'.1.2).symm
      rw [← hE, ← hE])
  have hpow (e : E) : e ^ p ∈ δ.range :=
    hδ _ (hG.pow e.1.1).symm (by
      refine Eq.trans ?_ (hH.pow e.1.2).symm
      rw [← hE])
  have : δ.range.Normal := ⟨fun y hy e => by
    simpa [commutatorElement_def] using mul_mem (hcomm e y) hy⟩
  -- the quotient is a vector space
  let mk := QuotientGroup.mk' δ.range
  have hmk (e : E) : mk e = 1 ↔ e ∈ δ.range := QuotientGroup.eq_one_iff e
  let _ : CommGroup (E ⧸ δ.range) :=
    { (inferInstance : Group (E ⧸ δ.range)) with
      mul_comm := fun a a' => by
        obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective _ a
        obtain ⟨e', rfl⟩ := QuotientGroup.mk'_surjective _ a'
        rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
        exact (hmk _).2 (hcomm e e') }
  let _ : Module (ZMod p) (Additive (E ⧸ δ.range)) := AddCommGroup.zmodModule fun a => by
    obtain ⟨e, he⟩ := QuotientGroup.mk'_surjective _ a.toMul
    exact congrArg Additive.ofMul ((congrArg (· ^ p) he.symm).trans
      ((map_pow mk e p).symm.trans ((hmk _).2 (hpow e))))
  let i : C →ₗ[ZMod p] Additive (E ⧸ δ.range) :=
    (MonoidHom.toAdditiveRight (mk.comp κ)).toZModLinearMap p
  have hi : LinearMap.ker i = ⊥ := LinearMap.ker_eq_bot'.2 fun c hc => by
    obtain ⟨x, hx⟩ := (hmk (κ (.ofAdd c))).1 hc
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (congrArg Subtype.val hx)
    have h₃ : ιH (.ofAdd c) = 1 := h₂.symm.trans (h1 x h₁)
    exact congrArg Multiplicative.toAdd (hH.injective (h₃.trans ιH.map_one.symm))
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective hi
  refine ⟨(AddMonoidHom.toMultiplicativeRight r.toAddMonoidHom).comp mk, fun x h => ?_,
    fun z h => ?_⟩
  · have : mk ⟨(j x, f x), h⟩ = 1 := (hmk _).2 ⟨x, rfl⟩
    rw [MonoidHom.comp_apply, this, map_one]
  · exact congrArg Multiplicative.ofAdd (LinearMap.congr_fun hr z.toAdd)

/-- **The lifting lemma.** Let `G` and `H` be extensions of `V` by `C` with the same commutators and
the same `p`-th powers. Then `G` and `H` are isomorphic, by an isomorphism that is the identity on
`V` and on `C`. It can be chosen as an extension of a given partial isomorphism: let `j` and `f` be
homomorphisms from a group `S` to `G` and `H`, such that `j(x)` and `f(x)` always have the same
image in `V`, such that `f(x) = 1` if `j(x) = 1`, and such that every `z` in `C` is the image of
some `x` under both homomorphisms. Then there is an isomorphism that maps `j(x)` to `f(x)`, for all
`x`. -/
theorem IsExtension.exists_mulEquiv_extending (hG : IsExtension p πG ιG b q)
    (hH : IsExtension p πH ιH b q) {S : Type*} [Group S] {j : S →* G} {f : S →* H}
    (hπ : ∀ x, πH (f x) = πG (j x)) (h1 : ∀ x, j x = 1 → f x = 1)
    (hι : ∀ z, ∃ x, j x = ιG z ∧ f x = ιH z) :
    ∃ Φ : G ≃* H, (∀ x, πH (Φ x) = πG x) ∧ ∀ x, Φ (j x) = f x := by
  obtain ⟨χ, hχ, hχ'⟩ := hG.exists_hom hH hπ h1 hι
  have hιG (z) : πG (ιG z) = 1 := (hG.exact _).2 ⟨z, rfl⟩
  have hιH (z) : πH (ιH z) = 1 := (hH.exact _).2 ⟨z, rfl⟩
  let E := (πG.comp (MonoidHom.fst G H)).eqLocus (πH.comp (MonoidHom.snd G H))
  have hδ (z) : (ιG z, ιH z) ∈ E := (hιG z).trans (hιH z).symm
  have hκ (z) : (1, ιH z) ∈ E := πG.map_one.trans (hιH z).symm
  have hχδ (z) : χ ⟨(ιG z, ιH z), hδ z⟩ = 1 := by
    obtain ⟨x, hx, hx'⟩ := hι z
    refine Eq.trans ?_ (hχ x (hπ x).symm)
    exact congrArg χ (Subtype.ext (Prod.ext hx.symm hx'.symm))
  -- the kernel of `χ` is the graph of an isomorphism
  let f₁ : χ.ker →* G := ((MonoidHom.fst G H).comp (Subgroup.subtype _)).comp χ.ker.subtype
  let f₂ : χ.ker →* H := ((MonoidHom.snd G H).comp (Subgroup.subtype _)).comp χ.ker.subtype
  have h₁ : Function.Bijective f₁ := by
    refine ⟨(injective_iff_map_eq_one _).2 ?_, fun g => ?_⟩
    · rintro ⟨⟨⟨g, h⟩, he⟩, hx⟩ (rfl : g = 1)
      obtain ⟨z, rfl⟩ := (hH.exact h).1 (he.symm.trans πG.map_one)
      obtain rfl : z = 1 := (hχ' z he).symm.trans hx
      exact Subtype.ext (Subtype.ext (Prod.ext rfl ιH.map_one))
    · obtain ⟨h, hh⟩ := hH.surjective (πG g)
      let e : E := ⟨(g, h), hh.symm⟩
      refine ⟨⟨e * ⟨(1, ιH (χ e)⁻¹), hκ _⟩, ?_⟩, ?_⟩
      · rw [MonoidHom.mem_ker, map_mul, hχ', mul_inv_cancel]
      · exact mul_one g
  have h₂ : Function.Bijective f₂ := by
    refine ⟨(injective_iff_map_eq_one _).2 ?_, fun h => ?_⟩
    · rintro ⟨⟨⟨g, h⟩, he⟩, hx⟩ (rfl : h = 1)
      obtain ⟨z, rfl⟩ := (hG.exact g).1 (he.trans πH.map_one)
      have h₃ : χ (⟨(ιG z, 1), he⟩ * ⟨(1, ιH z), hκ z⟩) = 1 := by
        refine (congrArg χ (Subtype.ext (Prod.ext (mul_one _) (one_mul _)))).trans (hχδ z)
      rw [map_mul, hχ', show χ ⟨(ιG z, 1), he⟩ = 1 from hx, one_mul] at h₃
      exact Subtype.ext (Subtype.ext (Prod.ext ((congrArg ιG h₃).trans ιG.map_one) rfl))
    · obtain ⟨g, hg⟩ := hG.surjective (πH h)
      let e : E := ⟨(g, h), hg⟩
      refine ⟨⟨e * ⟨(ιG (χ e), ιH (χ e)), hδ _⟩ * ⟨(1, ιH (χ e)⁻¹), hκ _⟩, ?_⟩, ?_⟩
      · rw [MonoidHom.mem_ker, map_mul, map_mul, hχδ, hχ', mul_one, mul_inv_cancel]
      · change h * ιH (χ e) * ιH (χ e)⁻¹ = h
        rw [map_inv, mul_inv_cancel_right]
  refine ⟨(MulEquiv.ofBijective f₁ h₁).symm.trans (MulEquiv.ofBijective f₂ h₂), fun x => ?_,
    fun x => ?_⟩
  · obtain ⟨y, rfl⟩ := (MulEquiv.ofBijective f₁ h₁).surjective x
    rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    exact y.1.2.symm
  · have h₃ : j x = MulEquiv.ofBijective f₁ h₁ ⟨⟨(j x, f x), (hπ x).symm⟩, hχ x _⟩ := rfl
    rw [h₃, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    rfl

/-- The lifting lemma without a given partial isomorphism. -/
theorem IsExtension.exists_mulEquiv (hG : IsExtension p πG ιG b q)
    (hH : IsExtension p πH ιH b q) :
    ∃ Φ : G ≃* H, (∀ x, πH (Φ x) = πG x) ∧ ∀ z, Φ (ιG z) = ιH z :=
  hG.exists_mulEquiv_extending hH
    (fun z => ((hH.exact _).2 ⟨z, rfl⟩).trans ((hG.exact _).2 ⟨z, rfl⟩).symm)
    (fun z hz => by rw [hG.injective (hz.trans ιG.map_one.symm), map_one]) fun z => ⟨z, rfl, rfl⟩

/-- **Isomorphisms.** Let `G` and `H` be extensions of the spaces `V` and `W` by the same space `C`,
and let `e` be an isomorphism from `V` to `W` that is compatible with the commutators and with the
`p`-th powers. Then `e` is induced by an isomorphism from `G` to `H`. It can be chosen as an
extension of a given partial isomorphism `j(x) ↦ f(x)` that is compatible with `e` and is the
identity on `C`. -/
theorem IsExtension.exists_mulEquiv_of_addEquiv {W : Type*} [AddCommGroup W]
    {ρ : H →* Multiplicative W} {b' : W → W → C} {q' : W → C} (hG : IsExtension p πG ιG b q)
    (hH : IsExtension p ρ ιH b' q') (e : V ≃+ W) (hb : ∀ u v, b' (e u) (e v) = b u v)
    (hq : ∀ u, q' (e u) = q u) {S : Type*} [Group S] {j : S →* G} {f : S →* H}
    (hπ : ∀ x, ρ (f x) = .ofAdd (e (πG (j x)).toAdd)) (h1 : ∀ x, j x = 1 → f x = 1)
    (hι : ∀ z, ∃ x, j x = ιG z ∧ f x = ιH z) :
    ∃ Φ : G ≃* H, (∀ x, ρ (Φ x) = .ofAdd (e (πG x).toAdd)) ∧ ∀ x, Φ (j x) = f x := by
  -- `H` is an extension of `V` with the same commutators and powers as `G`
  let e' : Multiplicative V ≃* Multiplicative W := e.toMultiplicative
  have h : IsExtension p (e'.symm.toMonoidHom.comp ρ) ιH b q :=
    { surjective := e'.symm.surjective.comp hH.surjective
      injective := hH.injective
      exact := fun x => (MulEquiv.map_eq_one_iff e'.symm).trans (hH.exact x)
      central := hH.central
      commutator := fun x y => by
        rw [hH.commutator, ← hb]
        exact congrArg₂ (fun u v => ιH (Multiplicative.ofAdd (b' u v)))
          (e.apply_symm_apply (ρ x).toAdd).symm (e.apply_symm_apply (ρ y).toAdd).symm
      pow := fun x => by
        rw [hH.pow, ← hq]
        exact congrArg (fun u => ιH (Multiplicative.ofAdd (q' u)))
          (e.apply_symm_apply (ρ x).toAdd).symm }
  obtain ⟨Φ, h₁, h₂⟩ := hG.exists_mulEquiv_extending h
    (fun x => (congrArg e'.symm (hπ x)).trans (e'.symm_apply_apply _)) h1 hι
  exact ⟨Φ, fun x => (e'.symm_apply_eq).1 (h₁ x), h₂⟩

/-- **Homomorphisms.** Let `G` and `H` be extensions of the spaces `V` and `W` by the same space
`C`, and let `s` be a homomorphism from `V` to `W` that is compatible with the commutators and with
the `p`-th powers. Then `s` is induced by a homomorphism from `G` to `H` that is the identity on
`C`. If `s` is injective, then so is this homomorphism. -/
theorem IsExtension.exists_monoidHom {W : Type*} [AddCommGroup W] {ρ : H →* Multiplicative W}
    {b' : W → W → C} {q' : W → C} (hG : IsExtension p πG ιG b q) (hH : IsExtension p ρ ιH b' q')
    (s : V →+ W) (hb : ∀ u v, b' (s u) (s v) = b u v) (hq : ∀ u, q' (s u) = q u) :
    ∃ Φ : G →* H, (∀ x, ρ (Φ x) = .ofAdd (s (πG x).toAdd)) ∧ (∀ z, Φ (ιG z) = ιH z) ∧
      (Function.Injective s → Function.Injective Φ) := by
  -- the pullback of `H` along `s`
  let s' : Multiplicative V →* Multiplicative W := AddMonoidHom.toMultiplicative s
  let E := (s'.comp (MonoidHom.fst (Multiplicative V) H)).eqLocus
    (ρ.comp (MonoidHom.snd (Multiplicative V) H))
  have hE (e : E) : .ofAdd (s e.1.1.toAdd) = ρ e.1.2 := e.2
  let ιE : Multiplicative C →* E := ((1 : Multiplicative C →* Multiplicative V).prod ιH).codRestrict
    E fun z => (map_one s').trans ((hH.exact _).2 ⟨z, rfl⟩).symm
  have h : IsExtension p ((MonoidHom.fst (Multiplicative V) H).comp E.subtype) ιE b q := by
    refine ⟨fun v => ?_, fun z w hzw => ?_, fun e => ⟨fun he => ?_, ?_⟩, fun z e => ?_,
      fun e e' => ?_, fun e => ?_⟩
    · obtain ⟨x, hx⟩ := hH.surjective (s' v)
      exact ⟨⟨(v, x), hx.symm⟩, rfl⟩
    · exact hH.injective (Prod.ext_iff.1 (congrArg Subtype.val hzw)).2
    · have he' : e.1.1 = 1 := he
      obtain ⟨z, hz⟩ := (hH.exact e.1.2).1 ((hE e).symm.trans (by rw [he']; exact map_one s'))
      exact ⟨z, Subtype.ext (Prod.ext he'.symm hz)⟩
    · rintro ⟨z, rfl⟩
      rfl
    · exact Subtype.ext (Prod.ext ((one_mul _).trans (mul_one _).symm) (hH.central z e.1.2))
    · refine Subtype.ext (Prod.ext (commutatorElement_eq_one_iff_commute.2 (mul_comm _ _)) ?_)
      refine (hH.commutator _ _).trans ?_
      rw [← hE, ← hE]
      exact congrArg (fun c => ιH (.ofAdd c)) (hb _ _)
    · refine Subtype.ext (Prod.ext ?_ ?_)
      · obtain ⟨x, hx⟩ := hG.surjective e.1.1
        change e.1.1 ^ p = 1
        rw [← hx, ← map_pow, hG.pow]
        exact (hG.exact _).2 ⟨_, rfl⟩
      · refine (hH.pow _).trans ?_
        rw [← hE]
        exact congrArg (fun c => ιH (.ofAdd c)) (hq _)
  obtain ⟨Ψ, h₁, h₂⟩ := hG.exists_mulEquiv h
  have h₃ (x : G) : ρ (Ψ x).1.2 = .ofAdd (s (πG x).toAdd) :=
    (hE (Ψ x)).symm.trans (congrArg s' (h₁ x))
  have h₄ (z) : (Ψ (ιG z)).1.2 = ιH z := congrArg (fun e : E => e.1.2) (h₂ z)
  refine ⟨((MonoidHom.snd (Multiplicative V) H).comp E.subtype).comp Ψ.toMonoidHom, h₃, h₄,
    fun hs => (injective_iff_map_eq_one _).2 fun x (hx : (Ψ x).1.2 = 1) => ?_⟩
  have h₅ : πG x = 1 := by
    have := h₃ x
    rw [hx, map_one] at this
    exact congrArg Multiplicative.ofAdd (hs ((congrArg Multiplicative.toAdd this).symm.trans
      (map_zero s).symm))
  obtain ⟨z, rfl⟩ := (hG.exact x).1 h₅
  rw [hH.injective (((h₄ z).symm.trans hx).trans ιH.map_one.symm), map_one]

end P0128
