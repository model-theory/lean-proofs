module

public import Formalized.Common.CentralExtension
public import Mathlib.Data.Set.Function
import Mathlib.Tactic.Group

/-!
# Two criteria for the splitting of a central extension

Let `S` be an extension `1 → A → E → K → 1` of abstract groups. We give two conditions under which
`S` splits. In both of them, distinguished lifts of certain elements of `K` are given or
constructed, and the section is built from products of two distinguished lifts.

* `P0109.nonempty_splitting_of_transport` is Lemma 3.5 in version 1 of the paper. The group `K`
  acts transitively on a set `X`, for example on a sphere, and for every pair of points `x`, `y`
  that are related in a certain sense, there are distinguished lifts of the elements that map `x` to
  `y`.
* `P0109.nonempty_splitting_of_factorizations` uses a conjugacy class `C` of `K` such that every
  element is a product of two elements of `C`, essentially in a unique way. It applies to all
  central extensions in which commuting elements have commuting lifts. The kernel is arbitrary. We
  apply it to the class of the square roots of `-1` in the group of unit quaternions. This
  criterion is not in the paper. It replaces an argument with triangles on the sphere in version 1.
-/

@[expose] public section

namespace P0109

open GroupExtension

variable {A E K : Type*} [Group A] [Group E] [Group K]

/-! ### Lifts that are given by the action on a set -/

section Transport

variable {X : Type*} [MulAction K X] [MulAction.IsPretransitive K X] [Nonempty X]

/-- **A criterion for the splitting of extensions** (Lemma 3.5 in version 1 of the paper). Let `S`
be an extension of `K` by `A`, and let `K` act transitively on a nonempty set `X`. Let `r` be a
reflexive, symmetric and `K`-invariant relation on `X` such that for any four points there is a
point that is related to all of them. For related points `x` and `y` let `P x y` be a set of
elements of `E` with the following properties.

* (`hbij`) The projection `E → K` maps `P x y` bijectively onto the set of all `g` with `g x = y`.
* (`hconj`) If `e ∈ E` lies over `g ∈ K`, then `e (P x y) e⁻¹` is contained in `P (g x) (g y)`.
* (`hmul`) If any two of the points `x`, `y`, `z` are related, then `(P y z) (P x y)` is contained
  in `P x z`.

Then the extension splits. -/
theorem nonempty_splitting_of_transport (S : GroupExtension A E K) (r : X → X → Prop)
    (hrefl : ∀ x, r x x) (hsymm : ∀ x y, r x y → r y x)
    (hinv : ∀ (g : K) (x y : X), r x y → r (g • x) (g • y))
    (hcommon : ∀ x₁ x₂ x₃ x₄, ∃ c, r c x₁ ∧ r c x₂ ∧ r c x₃ ∧ r c x₄)
    (P : X → X → Set E)
    (hbij : ∀ x y, r x y → Set.BijOn S.rightHom (P x y) {g | g • x = y})
    (hconj : ∀ x y, r x y → ∀ e : E, ∀ f ∈ P x y,
      e * f * e⁻¹ ∈ P (S.rightHom e • x) (S.rightHom e • y))
    (hmul : ∀ x y z, r x y → r y z → r x z → ∀ f ∈ P x y, ∀ h ∈ P y z, h * f ∈ P x z) :
    Nonempty S.Splitting := by
  -- the distinguished lift of an element that maps `x` to `y`
  have hex : ∀ {x y : X}, r x y → ∀ {g : K}, g • x = y → ∃ f ∈ P x y, S.rightHom f = g :=
    fun h _ hg => (hbij _ _ h).surjOn hg
  have huniq : ∀ {x y : X}, r x y → ∀ {e f : E}, e ∈ P x y → f ∈ P x y →
      S.rightHom e = S.rightHom f → e = f := fun h _ _ he hf hef => (hbij _ _ h).injOn he hf hef
  have hsmul : ∀ {x y : X}, r x y → ∀ {f : E}, f ∈ P x y → S.rightHom f • x = y :=
    fun h _ hf => (hbij _ _ h).mapsTo hf
  -- products of two distinguished lifts, from `x` over `c` to `y`
  let Q : X → X → X → Set E := fun x c y => {e | ∃ f ∈ P x c, ∃ h ∈ P c y, h * f = e}
  -- they do not depend on `c`, if the two values of `c` are related
  have hchange : ∀ x y c c' : X, r c x → r c y → r c' x → r c' y → r c c' →
      ∀ e ∈ Q x c y, e ∈ Q x c' y := by
    rintro x y c c' hx hy hx' hy' hc _ ⟨f, hf, h, hh, rfl⟩
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq K c c'
    obtain ⟨k, hk, -⟩ := hex hc hg
    have h1 : k * f ∈ P x c' := hmul x c c' (hsymm _ _ hx) hc (hsymm _ _ hx') f hf k hk
    obtain ⟨h', hh', h2⟩ := hex hy' (g := S.rightHom (h * k⁻¹)) (by
      rw [map_mul, map_inv, mul_smul, ← hsmul hc hk, inv_smul_smul]
      exact hsmul hy hh)
    refine ⟨k * f, h1, h', hh', ?_⟩
    have h3 : h' * k = h := by
      refine huniq hy (hmul c c' y hc hy' hy k hk h' hh') hh ?_
      rw [map_mul, h2, map_mul, map_inv, inv_mul_cancel_right]
    rw [← mul_assoc, h3]
  -- they are determined by their image in `K`, for a fixed value of `c`
  have huniq₁ : ∀ x y c : X, r c x → r c y → ∀ e ∈ Q x c y, ∀ e' ∈ Q x c y,
      S.rightHom e = S.rightHom e' → e = e' := by
    rintro x y c hx hy _ ⟨f, hf, h, hh, rfl⟩ _ ⟨f', hf', h', hh', rfl⟩ heq
    obtain ⟨m, hm, h1⟩ := hex (hrefl c) (g := S.rightHom (f' * f⁻¹)) (by
      rw [map_mul, map_inv, mul_smul, inv_smul_eq_iff.2 (hsmul (hsymm _ _ hx) hf).symm]
      exact hsmul (hsymm _ _ hx) hf')
    have h2 : m * f = f' := by
      refine huniq (hsymm _ _ hx) (hmul x c c (hsymm _ _ hx) (hrefl c) (hsymm _ _ hx) f hf m hm)
        hf' ?_
      rw [map_mul, h1, map_mul, map_inv, inv_mul_cancel_right]
    have h3 : h' * m = h := by
      refine huniq hy (hmul c c y (hrefl c) hy hy m hm h' hh') hh ?_
      rw [map_mul, h1, map_mul, map_inv, ← mul_assoc, mul_inv_eq_iff_eq_mul, ← map_mul, ← map_mul,
        heq]
    rw [← h2, ← h3, mul_assoc]
  -- the same for two different values of `c`
  have huniq₂ : ∀ x y c c' : X, r c x → r c y → r c' x → r c' y → ∀ e ∈ Q x c y, ∀ e' ∈ Q x c' y,
      S.rightHom e = S.rightHom e' → e = e' := by
    intro x y c c' hx hy hx' hy' e he e' he' heq
    obtain ⟨d, hdx, hdy, hdc, hdc'⟩ := hcommon x y c c'
    exact huniq₁ x y d hdx hdy e (hchange x y c d hx hy hdx hdy (hsymm _ _ hdc) e he)
      e' (hchange x y c' d hx' hy' hdx hdy (hsymm _ _ hdc') e' he') heq
  -- every element of `K` has a lift of this form
  have hexQ : ∀ (x y c : X), r c x → r c y → ∀ g : K, g • x = y →
      ∃ e ∈ Q x c y, S.rightHom e = g := by
    intro x y c hx hy g hg
    obtain ⟨k, hk⟩ := MulAction.exists_smul_eq K x c
    obtain ⟨f, hf, h1⟩ := hex (hsymm _ _ hx) hk
    obtain ⟨h, hh, h2⟩ := hex hy (g := g * k⁻¹) (by rw [mul_smul, ← hk, inv_smul_smul, hg])
    exact ⟨h * f, ⟨f, hf, h, hh, rfl⟩, by rw [map_mul, h1, h2, inv_mul_cancel_right]⟩
  -- the lift of `g` that belongs to the points `o` and `g o`
  obtain ⟨o⟩ := ‹Nonempty X›
  have hs : ∀ g : K, ∃ e : E, S.rightHom e = g ∧
      ∀ c, r c o → r c (g • o) → e ∈ Q o c (g • o) := by
    intro g
    obtain ⟨c, hc, hc', -⟩ := hcommon o (g • o) o o
    obtain ⟨e, he, heg⟩ := hexQ o (g • o) c hc hc' g rfl
    refine ⟨e, heg, fun d hd hd' => ?_⟩
    obtain ⟨e', he', heg'⟩ := hexQ o (g • o) d hd hd' g rfl
    rwa [huniq₂ _ _ c d hc hc' hd hd' e he e' he' (heg.trans heg'.symm)]
  choose s hsg hsQ using hs
  refine ⟨{ MonoidHom.mk' s fun g k => ?_ with rightInverse_rightHom := hsg }⟩
  -- the lifts of `g`, of `k`, and of `g k` are compatible
  obtain ⟨c, hco, hcg, hcgk, -⟩ := hcommon o (g • o) ((g * k) • o) o
  -- the conjugate of the lift of `k` by the lift of `g`
  have hconjQ : s g * s k * (s g)⁻¹ ∈ Q (g • o) c ((g * k) • o) := by
    obtain ⟨d, hdo, hdk, -⟩ := hcommon o (k • o) o o
    obtain ⟨f, hf, h, hh, h1⟩ := hsQ k d hdo hdk
    have h2 : s g * s k * (s g)⁻¹ ∈ Q (g • o) (g • d) (g • k • o) := by
      refine ⟨s g * f * (s g)⁻¹, ?_, s g * h * (s g)⁻¹, ?_, ?_⟩
      · simpa only [hsg] using hconj o d (hsymm _ _ hdo) (s g) f hf
      · simpa only [hsg] using hconj d (k • o) hdk (s g) h hh
      · rw [← h1]
        group
    rw [← mul_smul] at h2
    have h3 : r (g • d) ((g * k) • o) := by
      rw [mul_smul]
      exact hinv g _ _ hdk
    obtain ⟨e', he', heg'⟩ := hexQ (g • o) ((g * k) • o) c hcg hcgk (g * k * g⁻¹) (by
      rw [mul_smul, inv_smul_smul])
    rwa [huniq₂ _ _ (g • d) c (hinv g _ _ hdo) h3 hcg hcgk _ h2 e' he'
      (by rw [heg', map_mul, map_mul, map_inv, hsg, hsg])]
  obtain ⟨f', hf', h', hh', h1⟩ := hconjQ
  obtain ⟨f, hf, h, hh, h2⟩ := hsQ g c hco hcg
  -- the product of the two middle factors belongs to `P c c`
  have h3 : f' * h ∈ P c c := hmul c (g • o) c hcg (hsymm _ _ hcg) (hrefl c) h hh f' hf'
  have h4 : f' * h * f ∈ P o c :=
    hmul o c c (hsymm _ _ hco) (hrefl c) (hsymm _ _ hco) f hf _ h3
  have h5 : s g * s k ∈ Q o c ((g * k) • o) := by
    refine ⟨_, h4, h', hh', ?_⟩
    calc h' * (f' * h * f) = h' * f' * (h * f) := by group
      _ = s g * s k := by rw [h1, h2, inv_mul_cancel_right]
  exact huniq₁ o _ c hco hcgk _ (hsQ (g * k) c hco hcgk) _ h5 (by rw [map_mul, hsg, hsg, hsg])

end Transport

/-! ### Lifts of the elements of a conjugacy class -/

/-- **A criterion for the splitting of extensions with commuting lifts.** Let `C` be a subset of a
group `K` with the following properties.

* (`hconj`, `hinv`) It is invariant under conjugation and contains the inverses of its elements.
* (`hfac`) For all `x` and `y` in `K` there is some `w ∈ C` such that `x w⁻¹` and `w y` are in `C`.
  In particular, every element `x` is a product `u w` of two elements of `C`.
* (`htrans`) Such a product is unique up to conjugation: if `u v = u' v'` with `u`, `v`, `u'`, `v'`
  in `C`, then some element of `K` commutes with `u v` and conjugates `u` to `u'`.

Let `S` be an extension of `K` such that two elements of `E` commute as soon as their images in `K`
commute. Then `S` splits.

For the proof, note that `C` is a conjugacy class. Let `P` be the conjugacy class of a lift of an
element of `C`. The projection is a bijection from `P` onto `C`, because conjugate elements of `E`
with the same image are equal. Let `x = u v` with `u, v ∈ C`, and let `e, f ∈ P` be the elements
over `u` and `v`. Then `e f` depends only on `x`. Indeed, by `htrans` two such products are
conjugate by an element whose image commutes with `x`, and so this element commutes with `e f`. We
write `τ(x) = e f`. For `x` and `y` choose `w` as in `hfac`. Then `x = u w` and `y = w⁻¹ v` with
`u, v ∈ C`, and `x y = u v`. Therefore `τ(x) τ(y) = τ(1) τ(x y)`, and `x ↦ τ(1)⁻¹ τ(x)` is a
homomorphism. -/
theorem nonempty_splitting_of_factorizations {S : GroupExtension A E K}
    (hS : S.HasCommutingLifts) (C : Set K)
    (hconj : ∀ u ∈ C, ∀ g, g * u * g⁻¹ ∈ C) (hinv : ∀ u ∈ C, u⁻¹ ∈ C)
    (hfac : ∀ x y, ∃ w ∈ C, x * w⁻¹ ∈ C ∧ w * y ∈ C)
    (htrans : ∀ u ∈ C, ∀ v ∈ C, ∀ u' ∈ C, ∀ v' ∈ C, u * v = u' * v' →
      ∃ g, Commute g (u * v) ∧ g * u * g⁻¹ = u') :
    Nonempty S.Splitting := by
  obtain ⟨o, ho, -⟩ := hfac 1 1
  obtain ⟨o', ho'⟩ := S.rightHom_surjective o
  -- the conjugacy class `P` of `o'` is mapped bijectively onto `C`
  have hPC : ∀ e, _root_.IsConj o' e → S.rightHom e ∈ C := by
    intro e he
    obtain ⟨g, rfl⟩ := isConj_iff.1 he
    rw [map_mul, map_mul, map_inv, ho']
    exact hconj o ho _
  have hlift : ∀ u ∈ C, ∃ e, _root_.IsConj o' e ∧ S.rightHom e = u := by
    intro u hu
    obtain ⟨g, -, hg⟩ := htrans o ho o⁻¹ (hinv o ho) u hu u⁻¹ (hinv u hu) (by simp)
    obtain ⟨g, rfl⟩ := S.rightHom_surjective g
    exact ⟨g * o' * g⁻¹, isConj_iff.2 ⟨g, rfl⟩, by simp [ho', hg]⟩
  have hinj : ∀ e e', _root_.IsConj o' e → _root_.IsConj o' e' →
      S.rightHom e = S.rightHom e' → e = e' :=
    fun e e' he he' h => hS.eq_of_isConj (he.symm.trans he') h
  -- the product of two elements of `P` depends only on its image in `K`
  have key : ∀ e f e' f', _root_.IsConj o' e → _root_.IsConj o' f → _root_.IsConj o' e' →
      _root_.IsConj o' f' → S.rightHom (e * f) = S.rightHom (e' * f') → e * f = e' * f' := by
    intro e f e' f' he hf he' hf' h
    rw [map_mul, map_mul] at h
    obtain ⟨g, hg, hgu⟩ := htrans _ (hPC e he) _ (hPC f hf) _ (hPC e' he') _ (hPC f' hf') h
    obtain ⟨g, rfl⟩ := S.rightHom_surjective g
    have hgef : Commute g (e * f) := hS _ _ (by simpa using hg)
    have h1 : g * e * g⁻¹ = e' :=
      hinj _ _ (he.trans (isConj_iff.2 ⟨g, rfl⟩)) he' (by simpa using hgu)
    have h4 : g * (e * f) * g⁻¹ = (g * e * g⁻¹) * (g * f * g⁻¹) := by group
    have h2 : g * f * g⁻¹ = f' := by
      refine hinj _ _ (hf.trans (isConj_iff.2 ⟨g, rfl⟩)) hf' ?_
      have h3 : S.rightHom (g * (e * f) * g⁻¹) = S.rightHom e * S.rightHom f := by
        rw [hgef.eq, mul_inv_cancel_right, map_mul]
      rw [h4, h1, map_mul, h] at h3
      exact mul_left_cancel h3
    calc e * f = g * (e * f) * g⁻¹ := by rw [hgef.eq, mul_inv_cancel_right]
      _ = e' * f' := by rw [h4, h1, h2]
  -- the lift `τ(x)` of `x`
  have hτ : ∀ x, ∃ t, S.rightHom t = x ∧ ∀ e f, _root_.IsConj o' e → _root_.IsConj o' f →
      S.rightHom (e * f) = x → e * f = t := by
    intro x
    obtain ⟨w, hw, hxw, -⟩ := hfac x 1
    obtain ⟨e, he, hex⟩ := hlift _ hxw
    obtain ⟨f, hf, hfx⟩ := hlift _ hw
    refine ⟨e * f, by simp [hex, hfx], fun e₁ f₁ he₁ hf₁ h₁ => key _ _ _ _ he₁ hf₁ he hf ?_⟩
    rw [h₁, map_mul, hex, hfx, inv_mul_cancel_right]
  choose τ hτx hτu using hτ
  have hcen : ∀ e, Commute (τ 1) e := fun e => hS _ _ (by rw [hτx]; exact Commute.one_left _)
  have hmul : ∀ x y, τ x * τ y = τ 1 * τ (x * y) := by
    intro x y
    obtain ⟨w, hw, hxw, hwy⟩ := hfac x y
    obtain ⟨e, he, hex⟩ := hlift _ hxw
    obtain ⟨f, hf, hfx⟩ := hlift _ hwy
    obtain ⟨c, hc, hcx⟩ := hlift _ hw
    obtain ⟨d, hd, hdx⟩ := hlift _ (hinv w hw)
    have h1 : e * c = τ x := hτu x e c he hc (by simp [hex, hcx])
    have h2 : d * f = τ y := hτu y d f hd hf (by simp [hdx, hfx])
    have h3 : c * d = τ 1 := hτu 1 c d hc hd (by simp [hcx, hdx])
    have h4 : e * f = τ (x * y) := hτu _ e f he hf (by simp [hex, hfx, mul_assoc])
    calc τ x * τ y = e * (c * d) * f := by rw [← h1, ← h2]; group
      _ = τ 1 * τ (x * y) := by rw [h3, ← (hcen e).eq, mul_assoc, h4]
  refine ⟨{ MonoidHom.mk' (fun x => (τ 1)⁻¹ * τ x) fun x y => ?_ with
            rightInverse_rightHom := fun x => ?_ }⟩
  · have h : Commute (τ 1)⁻¹ (τ x) := (hcen _).inv_left
    calc (τ 1)⁻¹ * τ (x * y) = (τ 1)⁻¹ * ((τ 1)⁻¹ * (τ x * τ y)) := by rw [hmul]; group
      _ = (τ 1)⁻¹ * ((τ 1)⁻¹ * τ x) * τ y := by group
      _ = (τ 1)⁻¹ * τ x * ((τ 1)⁻¹ * τ y) := by
        conv_lhs => rw [h.eq]
        group
  · change S.rightHom ((τ 1)⁻¹ * τ x) = x
    simp [hτx]

end P0109
