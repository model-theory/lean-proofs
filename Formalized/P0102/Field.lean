module

public import Formalized.P0102.Height
public import Formalized.Common.GaugedLogic.Embedding
public import Mathlib.Algebra.Field.MinimalAxioms

/-!
# Globally valued fields as structures of unbounded continuous logic

This file connects the two descriptions of globally valued fields: a field with a global height,
that is, a term of the type `P0102.GVFHeight e K`, and a structure for the language of globally
valued fields that satisfies the axioms `P0102.IsGVF e`. It also contains the first constructions of
heights.

## Main definitions

* `P0102.GVFHeight.ofLE`, `P0102.GVFHeight.comap`, `P0102.GVFHeight.smul`: the same height with a
  larger Archimedean error, the restriction of a height to a subfield, the multiple of a height by a
  positive real number.
* `P0102.GVFHeight.ofNonzero`: the construction of a height from its values at the tuples different
  from `0`.
* `P0102.GVFHeight.ofLocal`: the construction of a height from heights on subfields.
* `P0102.fieldStructure K h`: the structure that is given by a field `K` and an arbitrary function
  `h` on tuples.
* `P0102.GVFHeight.toStructure`, `P0102.GVFHeight.toStr`: the structure that is given by a field
  with a height.
* `P0102.GVFHeight.toEmb`: a homomorphism of fields that preserves the heights is an embedding of
  structures.
* `P0102.IsGVF.field`, `P0102.IsGVF.gvfHeight`: the field and the height of a structure that
  satisfies the axioms.

## Main results

* `P0102.GVFHeight.isGVF`: a field with a height satisfies the axioms `P0102.IsGVF e`.
* `P0102.IsGVF.toStructure_gvfHeight`, `P0102.IsGVF.toStr_gvfHeight`: every structure that satisfies
  the axioms comes from a field with a height.
-/

@[expose] public section

open FirstOrder GaugedLogic

universe w w'

namespace P0102

/-- The structure for the language of globally valued fields that is given by a field `K` and by an
arbitrary function `h` on the tuples of elements of `K`: the operations are those of the field, the
heights are given by `h`, and the gauge of `x` is `h (x, 1)`. -/
@[implicit_reducible]
def fieldStructure (K : Type w) [Field K] (h : ∀ {n : ℕ}, (Fin n → K) → ℝ) : Structure gvf K where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
  relMap _ x := h x
  gauge x := h ![x, 1]

namespace GVFHeight

variable {e : ℝ} {K : Type w} [Field K] (H : GVFHeight e K) {ι : Type*} [Finite ι]

/-! ### Constructions of heights -/

/-- A height with Archimedean error `e` is a height with Archimedean error `e'` for all `e' ≥ e`. -/
def ofLE {e' : ℝ} (h : e ≤ e') : GVFHeight e' K where
  toFun := H.toFun
  toFun_zero := H.toFun_zero
  toFun_one_one := H.toFun_one_one
  toFun_two_one_le := H.toFun_two_one_le.trans h
  toFun_comp_perm := H.toFun_comp_perm
  toFun_segre := H.toFun_segre
  toFun_le_snoc := H.toFun_le_snoc
  toFun_add_le x y hx hy := (H.toFun_add_le x y hx hy).trans (by gcongr)
  toFun_single := H.toFun_single

/-- The restriction of a height along a homomorphism of fields. -/
def comap {F : Type*} [Field F] (f : F →+* K) : GVFHeight e F where
  toFun x := H.toFun (f ∘ x)
  toFun_zero n := by
    rw [show f ∘ (0 : Fin n → F) = 0 from funext fun _ => map_zero f, H.toFun_zero]
  toFun_one_one := by
    rw [← H.toFun_one_one]
    congr 1
    funext i
    fin_cases i <;> simp
  toFun_two_one_le := by
    refine le_of_eq_of_le ?_ H.toFun_two_one_le
    congr 1
    funext i
    fin_cases i <;> simp
  toFun_comp_perm σ x := H.toFun_comp_perm σ (f ∘ x)
  toFun_segre {n m} x y hx hy := by
    rw [← H.toFun_segre]
    · congr 1
      funext i
      exact map_mul f _ _
    · exact fun h => hx (funext fun i => f.injective ((congrFun h i).trans (map_zero f).symm))
    · exact fun h => hy (funext fun i => f.injective ((congrFun h i).trans (map_zero f).symm))
  toFun_le_snoc x y := by
    rw [Fin.comp_snoc]
    exact H.toFun_le_snoc _ _
  toFun_add_le {n} x y hx hy := by
    have h : f ∘ Fin.append x y = Fin.append (f ∘ x) (f ∘ y) := funext fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left, Function.comp_apply, Fin.append_left, Function.comp_apply]
      · rw [Fin.append_right, Function.comp_apply, Fin.append_right, Function.comp_apply]
    rw [show f ∘ (x + y) = f ∘ x + f ∘ y from funext fun i => map_add f _ _, h]
    refine H.toFun_add_le _ _ ?_ ?_
    · exact fun h => hx (funext fun i => f.injective ((congrFun h i).trans (map_zero f).symm))
    · exact fun h => hy (funext fun i => f.injective ((congrFun h i).trans (map_zero f).symm))
  toFun_single x hx := by
    rw [← H.toFun_single (f x) (by simpa using hx)]
    congr 1
    funext i
    fin_cases i
    simp

@[simp]
theorem comap_toFun {F : Type*} [Field F] (f : F →+* K) {n : ℕ} (x : Fin n → F) :
    (H.comap f).toFun x = H.toFun (f ∘ x) := rfl

@[simp]
theorem comap_height {F : Type*} [Field F] (f : F →+* K) (x : ι → F) :
    (H.comap f).height x = H.height (f ∘ x) := rfl

@[simp]
theorem comap_ht {F : Type*} [Field F] (f : F →+* K) (x : F) :
    (H.comap f).ht x = H.ht (f x) := by
  rw [ht, ht, comap_toFun]
  congr 1
  funext i
  fin_cases i <;> simp

/-- Every function `h` on tuples that satisfies the axioms of global heights for the tuples
different from `0` gives a global height, which has the value `-1` at the tuple `0`. -/
noncomputable def ofNonzero (h : ∀ {n : ℕ}, (Fin n → K) → ℝ)
    (nonneg : ∀ {n : ℕ} (x : Fin n → K), x ≠ 0 → 0 ≤ h x)
    (one_one : h ![(1 : K), 1] = 0)
    (two_one_le : h ![(1 + 1 : K), 1] ≤ e)
    (comp_perm : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → K), x ≠ 0 → h (x ∘ σ) = h x)
    (segre : ∀ {n m : ℕ} (x : Fin n → K) (y : Fin m → K), x ≠ 0 → y ≠ 0 →
      h (segre x y) = h x + h y)
    (le_snoc : ∀ {n : ℕ} (x : Fin n → K) (y : K), x ≠ 0 →
      h x ≤ h (Fin.snoc x y : Fin (n + 1) → K))
    (add_le : ∀ {n : ℕ} (x y : Fin n → K), x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
      h (x + y) ≤ h (Fin.append x y) + e)
    (single : ∀ x : K, x ≠ 0 → h ![x] = 0) : GVFHeight e K where
  toFun x := open Classical in if x = 0 then -1 else h x
  toFun_zero n := ite_eq_left rfl
  toFun_one_one := by
    rwa [ite_eq_right (Function.ne_iff.2 ⟨1, by simp⟩)]
  toFun_two_one_le := by
    rwa [ite_eq_right (Function.ne_iff.2 ⟨1, by simp⟩)]
  toFun_comp_perm {n} σ x := by
    have h : x ∘ σ = 0 ↔ x = 0 :=
      ⟨fun h => funext fun i => by simpa using congrFun h (σ.symm i), fun h => by rw [h]; rfl⟩
    by_cases hx : x = 0
    · rw [ite_eq_left hx, ite_eq_left (h.2 hx)]
    · rw [ite_eq_right hx, ite_eq_right (h.not.2 hx), comp_perm σ x hx]
  toFun_segre {n m} x y hx hy := by
    have h : P0102.segre x y ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
      exact Function.ne_iff.2 ⟨finProdFinEquiv (i, j), by simpa [P0102.segre] using ⟨hi, hj⟩⟩
    rw [ite_eq_right h, ite_eq_right hx, ite_eq_right hy, segre x y hx hy]
  toFun_le_snoc {n} x y := by
    by_cases hx : x = 0
    · rw [ite_eq_left hx]
      split_ifs with h'
      · exact le_rfl
      · linarith [nonneg _ h']
    · have h' : (Fin.snoc x y : Fin (n + 1) → K) ≠ 0 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
        exact Function.ne_iff.2 ⟨i.castSucc, by simpa using hi⟩
      rw [ite_eq_right hx, ite_eq_right h']
      exact le_snoc x y hx
  toFun_add_le {n} x y hx hy := by
    have h' : Fin.append x y ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      exact Function.ne_iff.2 ⟨Fin.castAdd n i, by simpa using hi⟩
    rw [ite_eq_right h']
    split_ifs with h
    · linarith [nonneg _ h', (nonneg _ (Function.ne_iff.2 ⟨1, by simp⟩)).trans two_one_le]
    · exact add_le x y hx hy h
  toFun_single x hx := by
    rw [ite_eq_right (Function.ne_iff.2 ⟨0, by simpa using hx⟩), single x hx]

/-- The height that is obtained by multiplying a height by a positive real number `a`. The value at
the tuple `0` remains `-1`. -/
noncomputable def smul {a : ℝ} (ha : 0 < a) : GVFHeight (a * e) K :=
  ofNonzero (fun x => a * H.toFun x)
    (fun x hx => mul_nonneg ha.le (by simpa using H.height_nonneg hx))
    (by rw [H.toFun_one_one, mul_zero])
    (mul_le_mul_of_nonneg_left H.toFun_two_one_le ha.le)
    (fun σ x _ => by rw [H.toFun_comp_perm])
    (fun x y hx hy => by rw [H.toFun_segre x y hx hy, mul_add])
    (fun x y _ => mul_le_mul_of_nonneg_left (H.toFun_le_snoc x y) ha.le)
    (fun x y hx hy _ => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (H.toFun_add_le x y hx hy) ha.le)
    (fun x hx => by rw [H.toFun_single x hx, mul_zero])

theorem smul_toFun {a : ℝ} (ha : 0 < a) {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    (H.smul ha).toFun x = a * H.toFun x := ite_eq_right hx

theorem smul_ht {a : ℝ} (ha : 0 < a) (x : K) : (H.smul ha).ht x = a * H.ht x :=
  H.smul_toFun ha (Function.ne_iff.2 ⟨1, by simp⟩)

/-- Let `h` be a function on the tuples of elements of `K` such that every finite subset of `K` is
contained in a subfield on which `h` is a global height. Then `h` is a global height. In this way
heights on the finitely generated subfields of a field are put together. -/
def ofLocal (h : ∀ {n : ℕ}, (Fin n → K) → ℝ)
    (H : ∀ s : Set K, s.Finite → ∃ (F : Type w') (_ : Field F) (H : GVFHeight e F) (f : F →+* K),
      s ⊆ Set.range f ∧ ∀ {n : ℕ} (x : Fin n → F), h (f ∘ x) = H.toFun x) : GVFHeight e K where
  toFun := h
  toFun_zero n := by
    obtain ⟨F, _, H, f, -, hf⟩ := H ∅ Set.finite_empty
    rw [← H.toFun_zero, ← hf]
    exact congrArg h (funext fun _ => (map_zero f).symm)
  toFun_one_one := by
    obtain ⟨F, _, H, f, -, hf⟩ := H ∅ Set.finite_empty
    rw [← H.toFun_one_one, ← hf]
    congr 1
    funext i
    fin_cases i <;> simp
  toFun_two_one_le := by
    obtain ⟨F, _, H, f, -, hf⟩ := H ∅ Set.finite_empty
    refine le_of_eq_of_le ?_ H.toFun_two_one_le
    rw [← hf]
    congr 1
    funext i
    fin_cases i <;> simp
  toFun_comp_perm σ x := by
    obtain ⟨F, _, H, f, hs, hf⟩ := H _ (Set.finite_range x)
    choose y hy using fun i => hs ⟨i, rfl⟩
    obtain rfl : f ∘ y = x := funext hy
    rw [hf, Function.comp_assoc, hf, H.toFun_comp_perm]
  toFun_segre {n m} x y hx hy := by
    obtain ⟨F, _, H, f, hs, hf⟩ := H _ ((Set.finite_range x).union (Set.finite_range y))
    choose x' hx' using fun i => hs (.inl ⟨i, rfl⟩)
    choose y' hy' using fun i => hs (.inr ⟨i, rfl⟩)
    obtain rfl : f ∘ x' = x := funext hx'
    obtain rfl : f ∘ y' = y := funext hy'
    rw [hf, hf, ← H.toFun_segre, ← hf]
    · exact congrArg h (funext fun i => (map_mul f _ _).symm)
    · rintro rfl
      exact hx (funext fun _ => map_zero f)
    · rintro rfl
      exact hy (funext fun _ => map_zero f)
  toFun_le_snoc {n} x y := by
    obtain ⟨F, _, H, f, hs, hf⟩ := H _ ((Set.finite_range x).union (Set.finite_singleton y))
    choose x' hx' using fun i => hs (.inl ⟨i, rfl⟩)
    obtain ⟨y, rfl⟩ := hs (.inr rfl)
    obtain rfl : f ∘ x' = x := funext hx'
    rw [← Fin.comp_snoc, hf, hf]
    exact H.toFun_le_snoc _ _
  toFun_add_le {n} x y hx hy := by
    obtain ⟨F, _, H, f, hs, hf⟩ := H _ ((Set.finite_range x).union (Set.finite_range y))
    choose x' hx' using fun i => hs (.inl ⟨i, rfl⟩)
    choose y' hy' using fun i => hs (.inr ⟨i, rfl⟩)
    obtain rfl : f ∘ x' = x := funext hx'
    obtain rfl : f ∘ y' = y := funext hy'
    have h1 : f ∘ Fin.append x' y' = Fin.append (f ∘ x') (f ∘ y') := funext fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left, Function.comp_apply, Fin.append_left, Function.comp_apply]
      · rw [Fin.append_right, Function.comp_apply, Fin.append_right, Function.comp_apply]
    rw [← h1, hf, show f ∘ x' + f ∘ y' = f ∘ (x' + y') from
      funext fun i => (map_add f _ _).symm, hf]
    refine H.toFun_add_le _ _ ?_ ?_
    · rintro rfl
      exact hx (funext fun _ => map_zero f)
    · rintro rfl
      exact hy (funext fun _ => map_zero f)
  toFun_single x hx := by
    obtain ⟨F, _, H, f, hs, hf⟩ := H _ (Set.finite_singleton x)
    obtain ⟨x, rfl⟩ := hs rfl
    rw [← H.toFun_single x (by rintro rfl; exact hx (map_zero f)), ← hf]
    congr 1
    funext i
    fin_cases i
    simp

/-! ### The structure of a field with a height -/

/-- A field with a global height, as a structure for the language of globally valued fields. -/
@[implicit_reducible]
def toStructure : Structure gvf K := fieldStructure K H.toFun

/-- The gauge moduli of the language of globally valued fields are correct. -/
theorem isGauged : @IsGauged gvf (moduli e) K H.toStructure :=
  let _ := H.toStructure
  { gauge_nonneg := H.ht_nonneg
    gauge_funMap_le := fun {n} f r hr x hx => by
      match n, f with
      | _, .zero => exact H.ht_zero.le
      | _, .one => exact H.ht_one.le
      | _, .add =>
        have h0 : H.ht (x 0) < r := hx 0
        have h1 : H.ht (x 1) < r := hx 1
        exact (H.ht_add_le (x 0) (x 1)).trans (by simp only [moduli]; linarith)
      | _, .mul =>
        have h0 : H.ht (x 0) < r := hx 0
        have h1 : H.ht (x 1) < r := hx 1
        have he := H.error_nonneg
        exact (H.ht_mul_le (x 0) (x 1)).trans (by simp only [moduli]; linarith)
    abs_relMap_le := fun {n} R r hr x hx => by
      have h1 : H.toFun x ≤ n * r := by
        have h := H.height_le_sum_ht x
        rw [height_fin] at h
        refine h.trans ((Finset.sum_le_sum fun i _ => (hx i).le).trans (le_of_eq ?_))
        simp
      have h2 : -1 ≤ H.toFun x := by simpa using H.neg_one_le_height x
      have h3 : 0 ≤ n * r := by positivity
      change |H.toFun x| ≤ 1 + n * r
      exact abs_le.2 ⟨by linarith, by linarith⟩ }

/-- A field with a global height satisfies the axioms of globally valued fields. -/
theorem isGVF : @IsGVF e K H.toStructure :=
  let _ := H.toStructure
  { add_assoc := fun x y z => _root_.add_assoc (G := K) x y z
    add_comm := fun x y => _root_.add_comm (G := K) x y
    zero_add := fun x => _root_.zero_add (M := K) x
    exists_neg := fun x => ⟨-x, add_neg_cancel (G := K) x⟩
    mul_assoc := fun x y z => _root_.mul_assoc (G := K) x y z
    mul_comm := fun x y => _root_.mul_comm (G := K) x y
    one_mul := fun x => _root_.one_mul (M := K) x
    exists_inv := fun x hx => ⟨x⁻¹, mul_inv_cancel₀ (G₀ := K) hx⟩
    left_distrib := fun x y z => mul_add (R := K) x y z
    zero_ne_one := _root_.zero_ne_one (α := K)
    height_eq_neg_one_iff := fun x => by
      have h := H.height_eq_neg_one_iff (x := x)
      rwa [height_fin] at h
    height_one_one := H.toFun_one_one
    height_two_one_le := H.toFun_two_one_le
    height_comp_perm := H.toFun_comp_perm
    height_segre := H.toFun_segre
    height_le_snoc := H.toFun_le_snoc
    height_add_le := H.toFun_add_le
    height_single := H.toFun_single
    ht_eq := fun _ _ => rfl }

/-- The structure that is given by a field with a global height. -/
def toStr : Str.{0, 0, w} (moduli e) := @Str.mk _ _ K H.toStructure H.isGauged

/-- A homomorphism of fields that preserves the heights is an embedding of structures. -/
def toEmb {L : Type w'} [Field L] (H' : GVFHeight e L) (f : K →+* L)
    (hf : ∀ {n : ℕ} (x : Fin n → K), H'.toFun (f ∘ x) = H.toFun x) : Emb gvf H.toStr H'.toStr where
  toFun := f
  injective' := f.injective
  map_funMap' {n} F x := by
    match n, F with
    | _, .zero => exact map_zero f
    | _, .one => exact map_one f
    | _, .add => exact map_add f (x 0) (x 1)
    | _, .mul => exact map_mul f (x 0) (x 1)
  relMap_map' _ x := hf x
  gauge_map' x := by
    change H'.toFun ![f x, 1] = H.toFun ![x, 1]
    rw [← hf]
    congr 1
    funext i
    fin_cases i <;> simp

section

variable {H} {L : Type w'} [Field L] {H' : GVFHeight e L}

/-- An embedding of structures that are given by fields with heights is a homomorphism of fields. -/
def ringHomOfEmb (f : Emb gvf H.toStr H'.toStr) : K →+* L where
  toFun := f
  map_zero' := f.map_funMap (n := 0) Func.zero ![]
  map_one' := f.map_funMap (n := 0) Func.one ![]
  map_add' x y := f.map_funMap (n := 2) Func.add ![x, y]
  map_mul' x y := f.map_funMap (n := 2) Func.mul ![x, y]

theorem toFun_ringHomOfEmb (f : Emb gvf H.toStr H'.toStr) {n : ℕ} (x : Fin n → K) :
    H'.toFun (ringHomOfEmb f ∘ x) = H.toFun x := by
  obtain _ | n := n
  · rw [Subsingleton.elim x 0, H.toFun_zero, ← H'.toFun_zero 0]
    exact congrArg _ (Subsingleton.elim _ _)
  · exact f.relMap_comp (n := n + 1) (Pred.height (n + 1)) x

theorem toEmb_ringHomOfEmb (f : Emb gvf H.toStr H'.toStr) :
    H.toEmb H' (ringHomOfEmb f) (toFun_ringHomOfEmb f) = f := rfl

end

end GVFHeight

/-! ### The field and the height of a structure -/

namespace IsGVF

variable {e : ℝ} {M : Type w} [Structure gvf M]

/-- The field that is given by a structure that satisfies the axioms of globally valued fields. The
operations `0`, `1`, `+` and `·` are those of the structure. -/
noncomputable abbrev field (hM : IsGVF e M) : Field M :=
  let _ : Neg M := ⟨fun x => (hM.exists_neg x).choose⟩
  let _ : Inv M := ⟨fun x =>
    open Classical in if h : x = 0 then 0 else (hM.exists_inv x h).choose⟩
  Field.ofMinimalAxioms M hM.add_assoc hM.zero_add
    (fun x => (hM.add_comm _ _).trans (hM.exists_neg x).choose_spec) hM.mul_assoc hM.mul_comm
    hM.one_mul
    (fun x hx => by
      rw [show x⁻¹ = (hM.exists_inv x hx).choose from dite_eq_right hx]
      exact (hM.exists_inv x hx).choose_spec)
    (dite_eq_left rfl) hM.left_distrib ⟨0, 1, hM.zero_ne_one⟩

/-- The height that is given by a structure that satisfies the axioms of globally valued fields. -/
noncomputable def gvfHeight (hM : IsGVF e M) : @GVFHeight e M hM.field :=
  let _ := hM.field
  { toFun := fun {n} x => if h : n = 0 then -1 else haveI : NeZero n := ⟨h⟩; height x
    toFun_zero := fun n => by
      split_ifs with h
      · rfl
      · have : NeZero n := ⟨h⟩
        exact (hM.height_eq_neg_one_iff _).2 rfl
    toFun_one_one := hM.height_one_one
    toFun_two_one_le := hM.height_two_one_le
    toFun_comp_perm := fun {n} σ x => by
      split_ifs with h
      · rfl
      · have : NeZero n := ⟨h⟩
        exact hM.height_comp_perm σ x
    toFun_segre := fun {n m} x y hx hy => by
      have hn : n ≠ 0 := by
        rintro rfl
        exact hx (Subsingleton.elim _ _)
      have hm : m ≠ 0 := by
        rintro rfl
        exact hy (Subsingleton.elim _ _)
      have : NeZero n := ⟨hn⟩
      have : NeZero m := ⟨hm⟩
      rw [dite_eq_right (mul_ne_zero hn hm), dite_eq_right hn, dite_eq_right hm]
      exact hM.height_segre x y hx hy
    toFun_le_snoc := fun {n} x y => by
      rw [dite_eq_right (Nat.succ_ne_zero n)]
      split_ifs with h
      · subst h
        by_cases hy : y = 0
        · refine le_of_eq (Eq.symm ((hM.height_eq_neg_one_iff _).2 (funext fun i => ?_)))
          fin_cases i
          exact hy
        · have h : (Fin.snoc x y : Fin 1 → M) = ![y] := by
            funext i
            fin_cases i
            rfl
          rw [h, hM.height_single y hy]
          norm_num
      · have : NeZero n := ⟨h⟩
        exact hM.height_le_snoc x y
    toFun_add_le := fun {n} x y hx hy => by
      have hn : n ≠ 0 := by
        rintro rfl
        exact hx (Subsingleton.elim _ _)
      have : NeZero n := ⟨hn⟩
      rw [dite_eq_right hn, dite_eq_right (by omega)]
      exact hM.height_add_le x y hx hy
    toFun_single := hM.height_single }

theorem gvfHeight_toFun (hM : IsGVF e M) {n : ℕ} [NeZero n] (x : Fin n → M) :
    let _ := hM.field
    hM.gvfHeight.toFun x = height x := dite_eq_right (NeZero.ne n)

/-- The gauge of an element is determined by the height. -/
theorem gvfHeight_ht (hM : IsGVF e M) (h : IsGauged (moduli e) M) (x : M) :
    let _ := hM.field
    hM.gvfHeight.ht x = ht x := by
  let _ := hM.field
  by_cases hx : x = 0
  · rw [hx]
    exact hM.gvfHeight.ht_zero.trans (le_antisymm (h.gauge_nonneg _)
      (h.gauge_funMap_le Func.zero 1 one_pos ![] fun i => i.elim0))
  · exact (hM.ht_eq x hx).symm

/-- Every structure that satisfies the axioms of globally valued fields is given by a field with a
global height. -/
theorem toStructure_gvfHeight (hM : IsGVF e M) (h : IsGauged (moduli e) M) :
    (let _ := hM.field; hM.gvfHeight.toStructure) = ‹Structure gvf M› := by
  let _ := hM.field
  refine Structure.ext ?_ ?_ ?_
  · funext n f x
    match n, f with
    | _, .zero =>
      change funMap (L := gvf) (M := M) Func.zero ![] = _
      rw [Subsingleton.elim x ![] ]
    | _, .one =>
      change funMap (L := gvf) (M := M) Func.one ![] = _
      rw [Subsingleton.elim x ![] ]
    | _, .add =>
      change funMap (L := gvf) (M := M) Func.add ![x 0, x 1] = _
      congr 1
      funext i
      fin_cases i <;> rfl
    | _, .mul =>
      change funMap (L := gvf) (M := M) Func.mul ![x 0, x 1] = _
      congr 1
      funext i
      fin_cases i <;> rfl
  · funext n R x
    cases R
    exact hM.gvfHeight_toFun x
  · funext x
    exact hM.gvfHeight_ht h x

/-- Every structure that satisfies the axioms of globally valued fields is given by a field with a
global height. -/
theorem toStr_gvfHeight (M : Str.{0, 0, w} (moduli e)) (hM : IsGVF e M) :
    (let _ := hM.field; hM.gvfHeight.toStr) = M := by
  obtain ⟨M, hM'⟩ := M
  have key (S T : Structure gvf M) (h : S = T) (hS hT) :
      (@Str.mk _ (moduli e) M S hS) = @Str.mk _ _ M T hT := by
    subst h
    rfl
  exact key _ _ (hM.toStructure_gvfHeight hM') _ _

end IsGVF

end P0102
