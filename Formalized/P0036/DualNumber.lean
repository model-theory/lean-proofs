module

public import Formalized.Common.Hyperimaginary.Simple
public import Formalized.P0036.Field
public import Mathlib.Algebra.DualNumber
public import Mathlib.ModelTheory.Algebra.Ring.Basic

/-!
# Automorphisms of the ring of dual numbers

Let `K` be a field. The ring of dual numbers `K[ε]` consists of the elements `x + yε` with `x` and
`y` in `K`, and `ε² = 0`. We consider it as a structure in the language of rings. The element `x` is
the *residue* of `x + yε`. The elements with residue `0` are the elements with square `0`. So the
relation "`a` and `b` have the same residue" is definable without parameters, and the residues can
be considered as imaginaries (`P0036.res` in `Formalized.P0036.Residue`).

There are two kinds of automorphisms.

* `P0036.mapEquiv`: an automorphism `θ` of `K` gives the automorphism `x + yε ↦ θ(x) + θ(y)ε`.
* `P0036.shift`: a derivation `d` of `K` gives the automorphism `x + yε ↦ x + (y + d(x))ε`. It fixes
  all residues and `ε`. Conversely, every automorphism with these two properties has this form
  (`P0036.exists_shift_eq`).

For a subfield `k` of `K` let `P0036.pts k` be the set `k[ε]`. Suppose that `K` is algebraically
closed of characteristic zero and that `k` is algebraically closed, too.

* `P0036.exists_fixes_pts_of_fst_notMem`: all elements with a residue outside of `k` are conjugate
  over `k[ε]`.
* `P0036.exists_fixes_pts_of_snd_notMem`: for each `x ∈ k`, all elements `x + yε` with `y` outside
  of `k` are conjugate over `k[ε]`.

The automorphisms that are given by derivations are used in the same way in E. Hrushovski,
D. Palacín, A. Pillay, *On the canonical base property*, Lemma 3.2, and in M. Loesch, D. Palacín,
*Rings of finite Morley rank without the canonical base property*, Lemma 3.4.
-/

@[expose] public section

universe w l

open FirstOrder FirstOrder.Language FirstOrder.Ring TrivSqZeroExt

namespace P0036

variable {K : Type w} [Field K]

/-- The ring of dual numbers as a structure in the language of rings. -/
noncomputable instance : CompatibleRing (DualNumber K) := compatibleRingOfRing _

/-! ### The two kinds of automorphisms -/

/-- The isomorphism `x + yε ↦ θ(x) + θ(y)ε` that is given by an isomorphism `θ` of fields. -/
noncomputable def mapEquiv {K' : Type*} [Field K'] (θ : K ≃+* K') :
    DualNumber K ≃[Language.ring] DualNumber K' :=
  languageEquivEquivRingEquiv.symm
    { toFun := fun z => inl (θ z.fst) + inr (θ z.snd)
      invFun := fun z => inl (θ.symm z.fst) + inr (θ.symm z.snd)
      left_inv := fun z => by ext <;> simp
      right_inv := fun z => by ext <;> simp
      map_mul' := fun z z' => by ext <;> simp
      map_add' := fun z z' => by ext <;> simp }

@[simp] theorem fst_mapEquiv (θ : K ≃+* K) (z : DualNumber K) :
    (mapEquiv θ z).fst = θ z.fst := by
  change (inl (θ z.fst) + inr (θ z.snd) : DualNumber K).fst = _
  simp

@[simp] theorem snd_mapEquiv (θ : K ≃+* K) (z : DualNumber K) :
    (mapEquiv θ z).snd = θ z.snd := by
  change (inl (θ z.fst) + inr (θ z.snd) : DualNumber K).snd = _
  simp

/-- The automorphism `x + yε ↦ x + (y + d(x))ε` that is given by a derivation `d` of the field. -/
noncomputable def shift (d : Derivation ℤ K K) : DualNumber K ≃[Language.ring] DualNumber K :=
  languageEquivEquivRingEquiv.symm
    { toFun := fun z => inl z.fst + inr (z.snd + d z.fst)
      invFun := fun z => inl z.fst + inr (z.snd - d z.fst)
      left_inv := fun z => by ext <;> simp
      right_inv := fun z => by ext <;> simp
      map_mul' := fun z z' => by
        ext
        · simp
        · simp
          ring
      map_add' := fun z z' => by
        ext
        · simp
        · simp
          ring }

@[simp] theorem fst_shift (d : Derivation ℤ K K) (z : DualNumber K) : (shift d z).fst = z.fst := by
  change (inl z.fst + inr (z.snd + d z.fst) : DualNumber K).fst = _
  simp

@[simp] theorem snd_shift (d : Derivation ℤ K K) (z : DualNumber K) :
    (shift d z).snd = z.snd + d z.fst := by
  change (inl z.fst + inr (z.snd + d z.fst) : DualNumber K).snd = _
  simp

theorem shift_eq_self_iff {d : Derivation ℤ K K} {z : DualNumber K} :
    shift d z = z ↔ d z.fst = 0 := by
  rw [TrivSqZeroExt.ext_iff, fst_shift, snd_shift]
  simp

theorem shift_add (d d' : Derivation ℤ K K) (z : DualNumber K) :
    shift (d + d') z = shift d (shift d' z) := by
  ext
  · simp
  · simp
    ring

theorem shift_zero (z : DualNumber K) : shift (0 : Derivation ℤ K K) z = z := by
  ext <;> simp

/-! ### Arbitrary automorphisms -/

section Automorphism

variable (g : DualNumber K ≃[Language.ring] DualNumber K)

theorem equiv_add (z z' : DualNumber K) : g (z + z') = g z + g z' :=
  (languageEquivEquivRingEquiv g).map_add z z'

theorem equiv_mul (z z' : DualNumber K) : g (z * z') = g z * g z' :=
  (languageEquivEquivRingEquiv g).map_mul z z'

theorem equiv_sub (z z' : DualNumber K) : g (z - z') = g z - g z' :=
  (languageEquivEquivRingEquiv g).map_sub z z'

theorem equiv_zero : g 0 = 0 := (languageEquivEquivRingEquiv g).map_zero

/-- Two elements have the same residue if and only if their difference has square zero. -/
theorem fst_eq_fst_iff {z z' : DualNumber K} : z.fst = z'.fst ↔ (z - z') * (z - z') = 0 := by
  constructor
  · intro h
    ext <;> simp [h]
  · intro h
    have := congrArg TrivSqZeroExt.fst h
    simpa [sub_eq_zero] using this

/-- Automorphisms preserve and reflect that two elements have the same residue. -/
theorem fst_equiv_eq_iff {z z' : DualNumber K} : (g z).fst = (g z').fst ↔ z.fst = z'.fst := by
  rw [fst_eq_fst_iff, fst_eq_fst_iff, ← equiv_sub, ← equiv_mul]
  exact ⟨fun h => g.injective (h.trans (equiv_zero g).symm), fun h => h ▸ equiv_zero g⟩

/-- An automorphism that fixes `ε` and all residues is given by a derivation. -/
theorem exists_shift_eq (hg : ∀ z, (g z).fst = z.fst) (hε : g (inr 1) = inr 1) :
    ∃ d : Derivation ℤ K K, ∀ z, g z = shift d z := by
  have hadd (x y : K) : (g (inl (x + y))).snd = (g (inl x)).snd + (g (inl y)).snd := by
    rw [inl_add, equiv_add, snd_add]
  let D : K →+ K := ⟨⟨fun x => (g (inl x)).snd, by rw [inl_zero, equiv_zero, snd_zero]⟩, hadd⟩
  have hmul (x y : K) : D (x * y) = x • D y + y • D x := by
    change (g (inl (x * y))).snd = _
    rw [inl_mul, equiv_mul, DualNumber.snd_mul, hg, hg, fst_inl, fst_inl]
    change _ = x * (g (inl y)).snd + y * (g (inl x)).snd
    ring
  refine ⟨Derivation.mk' D.toIntLinearMap hmul, fun z => ?_⟩
  have hz : z = inl z.fst + inl z.snd * inr 1 := by ext <;> simp
  have h : g z = g (inl z.fst) + g (inl z.snd) * inr 1 := by
    conv_lhs => rw [hz, equiv_add, equiv_mul, hε]
  ext
  · rw [hg, fst_shift]
  · rw [h, snd_shift, snd_add, DualNumber.snd_mul, hg]
    change _ = z.snd + (g (inl z.fst)).snd
    simp [add_comm]

end Automorphism

/-! ### The elements with coordinates in a subfield -/

/-- The elements `x + yε` with `x` and `y` in the subfield `k`. -/
def pts (k : Subfield K) : Set (DualNumber K) := {z | z.fst ∈ k ∧ z.snd ∈ k}

variable {k : Subfield K}

theorem pts_mono {k k' : Subfield K} (h : k ≤ k') : pts k ⊆ pts k' := fun _ hz =>
  ⟨h hz.1, h hz.2⟩

theorem inl_mem_pts {x : K} (hx : x ∈ k) : (inl x : DualNumber K) ∈ pts k := by
  simpa [pts] using hx

theorem eps_mem_pts : (inr 1 : DualNumber K) ∈ pts k := by
  simp [pts]

theorem mapEquiv_fixes {θ : K ≃+* K} (h : ∀ x ∈ k, θ x = x) : (mapEquiv θ).Fixes (pts k) :=
  fun z hz => by ext <;> simp [h _ hz.1, h _ hz.2]

theorem shift_fixes {d : Derivation ℤ K K} (h : ∀ x ∈ k, d x = 0) : (shift d).Fixes (pts k) :=
  fun _ hz => shift_eq_self_iff.2 (h _ hz.1)

/-- An automorphism that fixes the elements of `k[ε]` does not change whether the residue of an
element belongs to `k`. -/
theorem fst_mem_iff_of_fixes {g : DualNumber K ≃[Language.ring] DualNumber K} (hg : g.Fixes (pts k))
    {z : DualNumber K} : (g z).fst ∈ k ↔ z.fst ∈ k := by
  constructor
  · intro h
    have := (fst_equiv_eq_iff g (z := z) (z' := inl (g z).fst)).1 (by
      rw [hg _ (inl_mem_pts h), fst_inl])
    rwa [this, fst_inl]
  · intro h
    have := (fst_equiv_eq_iff g (z := z) (z' := inl z.fst)).2 (by rw [fst_inl])
    rw [this, hg _ (inl_mem_pts h), fst_inl]
    exact h

/-- Conjugation with an automorphism `g` over `k[ε]` maps the automorphisms that are given by
derivations over `k` to automorphisms of the same kind. -/
theorem exists_shift_conj {g : DualNumber K ≃[Language.ring] DualNumber K} (hg : g.Fixes (pts k))
    {d : Derivation ℤ K K} (hd : ∀ x ∈ k, d x = 0) :
    ∃ d' : Derivation ℤ K K, (∀ z, g (shift d' z) = shift d (g z)) ∧
      ∀ z, d' z.fst = 0 ↔ d (g z).fst = 0 := by
  have hε : g.symm (inr 1) = inr 1 := by
    conv_lhs => rw [← hg _ eps_mem_pts]
    exact g.symm_apply_apply _
  obtain ⟨d', hd'⟩ := exists_shift_eq (g.symm.comp ((shift d).comp g))
    (fun z => (fst_equiv_eq_iff g).1 (by
      change (g (g.symm (shift d (g z)))).fst = _
      rw [g.apply_symm_apply, fst_shift]))
    (by
      change g.symm (shift d (g (inr 1))) = _
      rw [hg _ eps_mem_pts, shift_fixes hd _ eps_mem_pts, hε])
  have h (z) : g (shift d' z) = shift d (g z) := by
    rw [← hd']
    exact g.apply_symm_apply _
  refine ⟨d', h, fun z => ?_⟩
  rw [← shift_eq_self_iff, ← shift_eq_self_iff, ← h]
  exact g.injective.eq_iff.symm

/-! ### Orbits -/

section Orbits

variable [IsAlgClosed K] [CharZero K] [IsAlgClosed k]

omit [CharZero K] in
/-- Any two elements of `K` outside of `k` are conjugate under an automorphism over `k`. -/
theorem exists_ringEquiv_of_notMem {x y : K} (hx : x ∉ k) (hy : y ∉ k) :
    ∃ θ : K ≃+* K, (∀ x ∈ k, θ x = x) ∧ θ x = y := by
  obtain ⟨θ, hθ, h⟩ := exists_ringEquiv (k := k) (v := fun _ : Fin 1 => x) (w := fun _ => y)
    (algebraicIndependent_unique_type_iff.2 (transcendental_of_notMem hx))
    (algebraicIndependent_unique_type_iff.2 (transcendental_of_notMem hy))
  exact ⟨θ, hθ, h 0⟩

omit [CharZero K] in
/-- For each `x ∈ k`, all elements `x + yε` with `y ∉ k` are conjugate over `k[ε]`. -/
theorem exists_fixes_pts_of_snd_notMem {z z' : DualNumber K} (h : z.fst = z'.fst) (hz : z.fst ∈ k)
    (hy : z.snd ∉ k) (hy' : z'.snd ∉ k) :
    ∃ σ : DualNumber K ≃[Language.ring] DualNumber K, σ.Fixes (pts k) ∧ σ z = z' := by
  obtain ⟨θ, hθ, hθy⟩ := exists_ringEquiv_of_notMem hy hy'
  exact ⟨mapEquiv θ, mapEquiv_fixes hθ, by ext <;> simp [hθ _ hz, hθy, ← h]⟩

/-- All elements with a residue outside of `k` are conjugate over `k[ε]`. -/
theorem exists_fixes_pts_of_fst_notMem {z z' : DualNumber K} (hz : z.fst ∉ k) (hz' : z'.fst ∉ k) :
    ∃ σ : DualNumber K ≃[Language.ring] DualNumber K, σ.Fixes (pts k) ∧ σ z = z' := by
  obtain ⟨θ, hθ, hθz⟩ := exists_ringEquiv_of_notMem hz hz'
  obtain ⟨d, hd, hdz⟩ := exists_derivation (v := fun _ : Fin 1 => z'.fst)
    (algebraicIndependent_unique_type_iff.2 (transcendental_of_notMem hz'))
    fun _ => z'.snd - θ z.snd
  refine ⟨(shift d).comp (mapEquiv θ), (shift_fixes hd).comp (mapEquiv_fixes hθ), ?_⟩
  rw [Language.Equiv.comp_apply]
  ext <;> simp [hθz, hdz 0]

end Orbits

end P0036
