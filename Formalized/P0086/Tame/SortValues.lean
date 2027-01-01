module

public import Formalized.P0086.Tame.SortMap
public import Formalized.P0086.Tame.Transfer
import Formalized.Common.ValuedExtension
import Formalized.P0086.Tame.AlgebraicElement
import Formalized.P0086.Tame.AlgebraicallyClosed
import Formalized.P0086.Tame.RelativeClosure

/-!
# P0086: sort maps for extensions with new values

Let `(M, V)` be a valued field, and let `L` be a subfield such that every residue of `M` is the
residue of an element of `L`. Let `t` be an embedding of the valued field `L` into `(T, W)`. We show
that every map that describes the values of `M` and is compatible with `t` gives a sort map from `M`
to `T` that is followed by `t` (`P0086.Tame.exists_isSortMap_of_values`).

If the value group of `L` is divisible and not trivial, then the values of `M` are described by a
map to an ultrapower of `L` (`P0086.Tame.exists_values`).
-/

@[expose] public section

open Filter IntermediateField IsLocalRing ValuationSubring

universe u

namespace P0086.Tame

/-- **Sort maps from values.** Let every residue of `M` be the residue of an element of `L`, and let
`q` be a map from `M` to `T` that describes the values of `M` and is compatible with the embedding
`t` of `L` into `T`. Then there is a sort map from `M` to `T` that is followed by `t`. -/
theorem exists_isSortMap_of_values {L M T : Type*} [Field L] [Field M] [Field T]
    {V : ValuationSubring M} {W : ValuationSubring T} {g : L →+* M} {t : L →+* T}
    (ht : W.comap t = V.comap g) (hres : ∀ m ∈ V, ∃ l : L, V.valuation (m - g l) < 1) {q : M → T}
    (hq0 : q 0 = 0)
    (hqle : ∀ x y, W.valuation (q x) ≤ W.valuation (q y) ↔ V.valuation x ≤ V.valuation y)
    (hqmul : ∀ x y, W.valuation (q (x * y)) = W.valuation (q x * q y))
    (hqt : ∀ l, W.valuation (q (g l)) = W.valuation (t l)) :
    ∃ r : M → T, IsSortMap V W r ∧ Follows V W r g t := by
  classical
  choose! l hl using hres
  have hlt (x : L) : W.valuation (t x) < 1 ↔ V.valuation (g x) < 1 := by
    have h1 : (W.comap t).valuation x < (W.comap t).valuation 1 ↔
        (V.comap g).valuation x < (V.comap g).valuation 1 := by rw [ht]
    rw [W.valuation_comap_lt_iff, V.valuation_comap_lt_iff] at h1
    simpa only [map_one] using h1
  have hmem (x : L) : t x ∈ W ↔ g x ∈ V := by
    have h1 : x ∈ W.comap t ↔ x ∈ V.comap g := by rw [ht]
    exact h1
  have hq1 : W.valuation (q 1) = 1 := by
    have h1 := hqt 1
    rwa [map_one, map_one, map_one] at h1
  have hqeq {x y : M} (h : V.valuation x = V.valuation y) :
      W.valuation (q x) = W.valuation (q y) :=
    le_antisymm ((hqle _ _).2 h.le) ((hqle _ _).2 h.ge)
  let r (m : M) : T := if V.valuation m = 1 then t (l m) else q m
  -- the map `r` has the same values as `q`
  have hr (m : M) : W.valuation (r m) = W.valuation (q m) := by
    by_cases hm : V.valuation m = 1
    · have hmV : m ∈ V := (V.valuation_le_one_iff m).1 hm.le
      have h1 : V.valuation (g (l m)) = V.valuation m :=
        Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, hm]; exact hl m hmV)
      rw [show r m = t (l m) from ite_eq_left hm, ← hqt, hqeq h1]
    · rw [show r m = q m from ite_eq_right hm]
  -- the residues of `r`
  have hrt (m : M) (hm : m ∈ V) (l' : L) (hl' : V.valuation (m - g l') < 1) :
      W.valuation (r m - t l') < 1 := by
    by_cases hm1 : V.valuation m = 1
    · rw [show r m = t (l m) from ite_eq_left hm1, ← map_sub, hlt, map_sub]
      have h1 := Valuation.map_sub_lt V.valuation hl' (hl m hm)
      rwa [sub_sub_sub_cancel_left] at h1
    · have h1 : V.valuation m < 1 := lt_of_le_of_ne ((V.valuation_le_one_iff m).2 hm) hm1
      have h2 : V.valuation (g l') < 1 := by
        have h3 := Valuation.map_sub_lt V.valuation h1 hl'
        rwa [sub_sub_cancel] at h3
      have h3 : W.valuation (r m) < 1 := by
        rw [hr, ← hq1, ← not_le, hqle, not_le, map_one]
        exact h1
      exact Valuation.map_sub_lt W.valuation h3 ((hlt l').2 h2)
  have hrW (m : M) (hm : m ∈ V) : r m ∈ W := by
    rw [← W.valuation_le_one_iff, hr, ← hq1, hqle, map_one]
    exact (V.valuation_le_one_iff m).2 hm
  have hlV (m : M) (hm : m ∈ V) : g (l m) ∈ V := by
    have h1 := V.toSubring.sub_mem hm ((V.valuation_le_one_iff _).1 (hl m hm).le)
    rwa [sub_sub_cancel] at h1
  have hmulV {x y : M} (hx : V.valuation x < 1) (hy : y ∈ V) : V.valuation (x * y) < 1 := by
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le hx ((V.valuation_le_one_iff y).2 hy)
  have hmulW {x y : T} (hx : W.valuation x < 1) (hy : y ∈ W) : W.valuation (x * y) < 1 := by
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le hx ((W.valuation_le_one_iff y).2 hy)
  refine ⟨r, ⟨?_, fun x y => ?_, fun x y => ?_, fun x y hx hy => ?_, fun x y hx hy => ?_, ?_⟩,
    ⟨fun c => ?_, fun c hc => ?_⟩⟩
  · rw [show r 0 = q 0 from ite_eq_right (by rw [map_zero]; exact zero_ne_one), hq0]
  · rw [hr, hr, hqle]
  · rw [hr, hqmul, map_mul, map_mul, hr, hr]
  · have h1 := hrt (x + y) (V.toSubring.add_mem hx hy) (l x + l y) (by
      have h2 := Valuation.map_add_lt V.valuation (hl x hx) (hl y hy)
      rwa [show x - g (l x) + (y - g (l y)) = x + y - g (l x + l y) by rw [map_add]; ring] at h2)
    have h2 := Valuation.map_add_lt W.valuation (hrt x hx _ (hl x hx)) (hrt y hy _ (hl y hy))
    have h3 := Valuation.map_sub_lt W.valuation h1 h2
    rwa [show r (x + y) - t (l x + l y) - (r x - t (l x) + (r y - t (l y))) =
      r (x + y) - (r x + r y) by rw [map_add]; ring] at h3
  · have h1 := hrt (x * y) (V.toSubring.mul_mem hx hy) (l x * l y) (by
      have h2 := Valuation.map_add_lt V.valuation (hmulV (hl x hx) hy)
        (hmulV (hl y hy) (hlV x hx))
      rwa [show (x - g (l x)) * y + (y - g (l y)) * g (l x) = x * y - g (l x * l y) by
        rw [map_mul]; ring] at h2)
    have h2 := Valuation.map_add_lt W.valuation (hmulW (hrt x hx _ (hl x hx)) (hrW y hy))
      (hmulW (hrt y hy _ (hl y hy)) ((hmem _).2 (hlV x hx)))
    have h3 := Valuation.map_sub_lt W.valuation h1 h2
    rwa [show r (x * y) - t (l x * l y) - ((r x - t (l x)) * r y + (r y - t (l y)) * t (l x)) =
      r (x * y) - r x * r y by rw [map_mul]; ring] at h3
  · have h1 := hrt 1 V.one_mem 1 (by rw [map_one, sub_self, map_zero]; exact zero_lt_one)
    rwa [map_one] at h1
  · rw [hr, hqt]
  · rw [Valuation.map_sub_swap]
    exact hrt (g c) hc c (by rw [sub_self, map_zero]; exact zero_lt_one)

/-- **Values in an ultrapower.** Let `(M, V)` be a henselian field, and let `L` be a subfield whose
value group is divisible and not trivial. Then the values of `M` are described by a map from `M` to
an ultrapower of `L` that preserves the values of the elements of `L`. -/
theorem exists_values {L M : Type u} [Field L] [Field M] {V : ValuationSubring M}
    [HenselianLocalRing V] {g : L →+* M} (hg : V.comap g ≠ ⊤)
    (hdiv : ∀ (l : L) (n : ℕ), n ≠ 0 → ∃ l' : L, V.valuation (g l' ^ n) = V.valuation (g l)) :
    ∃ (I : Type u) (D : Ultrafilter I) (q : M → (D : Filter I).Germ L), q 0 = 0 ∧
      (∀ x y, ((V.comap g).germ D).valuation (q x) ≤ ((V.comap g).germ D).valuation (q y) ↔
        V.valuation x ≤ V.valuation y) ∧
      (∀ x y, ((V.comap g).germ D).valuation (q (x * y)) =
        ((V.comap g).germ D).valuation (q x * q y)) ∧
      ∀ l, ((V.comap g).germ D).valuation (q (g l)) =
        ((V.comap g).germ D).valuation (Germ.constRingHom L (D : Filter I) l) := by
  let _ : Algebra L M := g.toAlgebra
  let Ω := AlgebraicClosure M
  let O : ValuationSubring Ω := V.algebraicExtension Ω
  have hO : O.comap (algebraMap M Ω) = V := comap_algebraicExtension _
  let A := algebraicClosure L Ω
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed L
  have : IsAlgClosed A.toSubfield := ‹IsAlgClosed A›
  have hOL : O.comap (algebraMap L Ω) = V.comap g := by
    have h1 : (O.comap (algebraMap M Ω)).comap (algebraMap L M) = V.comap g := by
      rw [hO]
      rfl
    exact h1
  have hA : O.comap A.toSubfield.subtype ≠ ⊤ := by
    intro h
    refine hg ?_
    have h1 : (O.comap (algebraMap A Ω)).comap (algebraMap L A) = V.comap g := hOL
    rw [← h1, show O.comap (algebraMap A Ω) = ⊤ from h]
    exact ValuationSubring.ext _ _ fun _ => iff_of_true trivial trivial
  obtain ⟨I, D, j, hj, hjO, -⟩ := (isElementarySubfield_of_isAlgClosed hA).exists_ringHom_germ
  -- the values of `M` and of the algebraic closure
  have hVO (x y : M) : O.valuation (algebraMap M Ω x) ≤ O.valuation (algebraMap M Ω y) ↔
      V.valuation x ≤ V.valuation y := by
    rw [← O.valuation_comap_le_iff, hO]
  have hVO' (x y : M) : O.valuation (algebraMap M Ω x) = O.valuation (algebraMap M Ω y) ↔
      V.valuation x = V.valuation y := by
    rw [← O.valuation_comap_eq_iff, hO]
  have hval (a : A) : ∃ l : L, (a = 0 → l = 0) ∧
      O.valuation (a : Ω) = O.valuation (algebraMap L Ω l) := by
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨0, fun _ => rfl, by rw [map_zero]; rfl⟩
    · have ha' : (a : Ω) ≠ 0 := fun h => ha (Subtype.ext h)
      obtain ⟨n, hn, c, -, hc⟩ := Valuation.exists_pow_eq_of_isAlgebraic O.valuation
        (mem_algebraicClosure_iff.1 a.2) ha'
      obtain ⟨l, hl⟩ := hdiv c n hn
      refine ⟨l, fun h => absurd h ha, (pow_left_inj₀ zero_le zero_le hn).1 ?_⟩
      have h1 := (hVO' _ _).2 hl
      rw [← map_pow g] at h1
      rw [hc, ← map_pow, ← map_pow]
      exact h1.symm
  choose ν hν0 hν using hval
  have hle (a b : A) : (V.comap g).valuation (ν a) ≤ (V.comap g).valuation (ν b) ↔
      (O.comap A.toSubfield.subtype).valuation a ≤ (O.comap A.toSubfield.subtype).valuation b := by
    rw [← hOL, O.valuation_comap_le_iff, O.valuation_comap_le_iff, ← hν, ← hν]
    rfl
  have hmap (x y : (D : Filter I).Germ A) :
      ((V.comap g).germ D).valuation (Germ.map ν x) ≤
          ((V.comap g).germ D).valuation (Germ.map ν y) ↔
        ((O.comap A.toSubfield.subtype).germ D).valuation x ≤
          ((O.comap A.toSubfield.subtype).germ D).valuation y := by
    refine Germ.inductionOn₂ x y fun a b => ?_
    refine (valuation_germ_le_iff (V.comap g)).trans (Iff.trans ?_
      (valuation_germ_le_iff (O.comap A.toSubfield.subtype)).symm)
    exact eventually_congr (Eventually.of_forall fun n => hle _ _)
  have hjle (x y : M) : ((O.comap A.toSubfield.subtype).germ D).valuation (j (algebraMap M Ω x)) ≤
      ((O.comap A.toSubfield.subtype).germ D).valuation (j (algebraMap M Ω y)) ↔
        V.valuation x ≤ V.valuation y := by
    rw [← ((O.comap A.toSubfield.subtype).germ D).valuation_comap_le_iff j, hjO, hVO]
  refine ⟨I, D, fun m => Germ.map ν (j (algebraMap M Ω m)), ?_, fun x y => ?_, fun x y => ?_,
    fun l => ?_⟩
  · beta_reduce
    rw [map_zero, map_zero]
    exact congrArg _ (funext fun _ => hν0 0 rfl)
  · rw [hmap, hjle]
  · beta_reduce
    rw [map_mul (algebraMap M Ω), map_mul j]
    refine Germ.inductionOn₂ (j (algebraMap M Ω x)) (j (algebraMap M Ω y)) fun a b => ?_
    have h1 (n : I) : (V.comap g).valuation (ν (a n * b n)) =
        (V.comap g).valuation (ν (a n) * ν (b n)) := by
      rw [← hOL, O.valuation_comap_eq_iff, map_mul, map_mul, ← hν, ← hν, ← hν, ← map_mul]
      rfl
    exact le_antisymm
      ((valuation_germ_le_iff (V.comap g)).2 (Eventually.of_forall fun n => (h1 n).le))
      ((valuation_germ_le_iff (V.comap g)).2 (Eventually.of_forall fun n => (h1 n).ge))
  · beta_reduce
    have h1 : j (algebraMap M Ω (g l)) = Germ.constRingHom A.toSubfield (D : Filter I)
        (algebraMap L A l) := hj (algebraMap L A l)
    rw [h1]
    have h2 : (V.comap g).valuation (ν (algebraMap L A l)) = (V.comap g).valuation l := by
      rw [← hOL, O.valuation_comap_eq_iff, ← hν]
      rfl
    exact le_antisymm ((valuation_germ_le_iff (V.comap g)).2 (Eventually.of_forall fun n => h2.le))
      ((valuation_germ_le_iff (V.comap g)).2 (Eventually.of_forall fun n => h2.ge))

end P0086.Tame
