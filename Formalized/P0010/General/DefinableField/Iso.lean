module

public import Formalized.P0010.General.DefinableField.Derivative
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Formalized.Common.OMinimalRealClosed
import Formalized.P0010.Identification
import Formalized.P0010.Slopes

/-!
# A definable field in which every element is a square is `K[i]`

Let `K` be a saturated o-minimal expansion of an ordered field, and let `F` be a field that is
definable in `K`, in the sense of `P0010.FieldPoints`. Suppose that every element of `F` is a
square. We show that `F` is isomorphic to the field `K[i]`, and that the isomorphism is definable in
`K` (`P0010.FieldPoints.exists_ringEquiv`).

By `P0010.FieldPoints.exists_ringHom` the field `F` is isomorphic to a field of matrices. The set
of all `r` such that the scalar matrix `r` belongs to this field is a definable infinite subgroup of
the additive group of `K`, and so it is `K`. Hence `F` is a field extension of `K` of finite degree.
Since `K` is real closed and `-1` is a square in `F`, this extension is `K[i]`. Every element of `F`
is of the form `x + j y`, where `x` and `y` belong to scalar matrices and `j ^ 2 = -1`, and it
follows that the isomorphism is definable.
-/

@[expose] public section

open Set Filter Topology Cardinal FirstOrder FirstOrder.Language CoordSpace

universe u v w

namespace P0010.FieldPoints

variable {L : Language.{u, v}} {K : Type w} [Field K] [TopologicalSpace K] [L.Structure K]
  [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {κ : Cardinal.{w}} {d : ℕ} {F : Type w} [Field F]
  (P : FieldPoints L K d F)

/-- The map `z ↦ a + t (z - a)` as a function of the points `p` and `z`, where the point `p` is
given by the element `t`. -/
def scalePoint (a : F) (p z : Fin d → K) : Fin d → K :=
  P.add (P.mul (p, z), P.mul (P.sub (P.emb 1, p), P.emb a))

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] [Field K] in
theorem scalePoint_emb (a t : F) : P.scalePoint a (P.emb t) = P.scale a t := by
  funext z
  rw [scalePoint, scale, P.sub_emb, P.mul_emb]

omit [OrderTopology K] [L.IsOMinimal K] in
/-- It is a definable condition on a number `r` and a point `p` that `p` is an element `t` of the
field for which the derivative of `z ↦ a + t (z - a)` at `a` is the scalar matrix `r`. -/
theorem definableOver_isScalar (a : F) : L.DefinableOver (univ : Set K)
    fun z : K × (Fin d → K) => z.2 ∈ range P.emb ∧ HasSD (K := K) (P.scalePoint a z.2)
      (algebraMap K (Matrix (Idx K (Fin d → K)) (Idx K (Fin d → K)) K) z.1) (P.emb a) := by
  have hpt (x : F) {Z : Type w} [PlotSpace L K Z] :
      L.DefinableOver (univ : Set K) fun _ : Z => P.emb x :=
    .const_point ((subset_univ _).trans ((L.dcl K).le_closure _))
  refine .and ((P.definable_range.mono (subset_univ _)).comp .snd) (.hasSD
    (F := fun (z : K × (Fin d → K)) => P.scalePoint a z.2)
    (A := fun z => algebraMap K (Matrix (Idx K (Fin d → K)) (Idx K (Fin d → K)) K) z.1)
      ?_ (fun j i => ?_) (hpt a))
  · refine (P.definable_add.mono (subset_univ _)).comp (.prodMk
      ((P.definable_mul.mono (subset_univ _)).comp (.prodMk (.comp .snd .fst) .snd))
      ((P.definable_mul.mono (subset_univ _)).comp (.prodMk
        ((P.definable_sub.mono (subset_univ _)).comp (.prodMk (hpt 1) (.comp .snd .fst)))
          (hpt a))))
  · by_cases h : j = i
    · subst h
      simpa [Matrix.algebraMap_matrix_apply] using DefinableOver.fst
    · simpa [Matrix.algebraMap_matrix_apply, h] using DefinableOver.zero

/-- **Identification of the field.** A definable field in which every element is a square is
isomorphic to `K[i]`, by an isomorphism that is definable in `K`. -/
theorem exists_ringEquiv (hK : IsBig L K κ) (hsq : ∀ x : F, ∃ y, y * y = x) :
    ∃ θ : F ≃+* QuadraticAlgebra K (-1) 0, L.IsDefinableSetOver (univ : Set K)
      {z : (Fin d → K) × (K × K) | ∃ x, P.emb x = z.1 ∧ θ x = ⟨z.2.1, z.2.2⟩} := by
  obtain ⟨a, ha⟩ := P.exists_isGen hK (mk_empty_lt hK)
  obtain ⟨Λ, hΛ⟩ := P.exists_ringHom hK ha
  have _ : IsRealClosed K := IsOMinimal.isRealClosed (L := L)
  have hdef := P.definableOver_isScalar a
  have hiff (r : K) (t : F) : HasSD (K := K) (P.scalePoint a (P.emb t))
      (algebraMap K (Matrix (Idx K (Fin d → K)) (Idx K (Fin d → K)) K) r) (P.emb a) ↔
        Λ t = algebraMap K _ r := by
    rw [scalePoint_emb]
    exact ⟨fun h => (hΛ t).unique h, fun h => h ▸ hΛ t⟩
  -- every scalar matrix belongs to an element of the field
  have hscalar : ∀ r : K, ∃ t, Λ t = algebraMap K _ r := by
    let H : AddSubgroup K := Λ.range.toAddSubgroup.comap
      (algebraMap K (Matrix (Idx K (Fin d → K)) (Idx K (Fin d → K)) K)).toAddMonoidHom
    have hH : L.IsDefinableSetOver (univ : Set K) (H : Set K) := by
      refine (congrArg (L.DefinableOver (univ : Set K)) (funext fun r => propext ?_)).mp
        (.exists_tuple (P := fun (r : K) (p : Fin d → K) => p ∈ range P.emb ∧
          HasSD (K := K) (P.scalePoint a p)
            (algebraMap K (Matrix (Idx K (Fin d → K)) (Idx K (Fin d → K)) K) r) (P.emb a)) hdef)
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, h⟩
        exact ⟨t, (hiff r t).1 h⟩
      · rintro ⟨t, h⟩
        exact ⟨_, ⟨t, rfl⟩, (hiff r t).2 h⟩
    have h : H = ⊤ := addSubgroup_eq_top H hH (infinite_of_injective_forall_mem
      (f := fun n : ℕ => (n : K)) Nat.cast_injective fun n => ⟨n, by simp⟩)
    exact fun r => (h ▸ AddSubgroup.mem_top r : r ∈ H)
  obtain ⟨θ, hθ⟩ := exists_ringEquiv_quadraticAlgebra hsq P.d_pos Λ hscalar
  refine ⟨θ, ?_⟩
  -- the element `j` of the field that corresponds to `i`
  obtain ⟨j, hj⟩ := θ.surjective ⟨0, 1⟩
  have hsum (r s : K) (x y : F) (hx : Λ x = algebraMap K _ r) (hy : Λ y = algebraMap K _ s) :
      θ (x + j * y) = ⟨r, s⟩ := by
    rw [map_add, map_mul, hj, hθ x r hx, hθ y s hy]
    ext <;> simp
  have hjpt : L.DefinableOver (univ : Set K)
      fun _ : ((Fin d → K) × (K × K)) × ((Fin d → K) × (Fin d → K)) => P.emb j :=
    .const_point ((subset_univ _).trans ((L.dcl K).le_closure _))
  have h₁ : L.DefinableOver (univ : Set K) fun z : (Fin d → K) × (K × K) =>
      ∃ q : (Fin d → K) × (Fin d → K), ((q.1 ∈ range P.emb ∧ HasSD (K := K) (P.scalePoint a q.1)
        (algebraMap K (Matrix (Idx K (Fin d → K)) (Idx K (Fin d → K)) K) z.2.1) (P.emb a)) ∧
          (q.2 ∈ range P.emb ∧ HasSD (K := K) (P.scalePoint a q.2)
            (algebraMap K (Matrix (Idx K (Fin d → K)) (Idx K (Fin d → K)) K) z.2.2) (P.emb a))) ∧
              P.add (q.1, P.mul (P.emb j, q.2)) = z.1 := by
    refine .exists_point (.and (.and ?_ ?_) (.eq_tuple ((P.definable_add.mono (subset_univ _)).comp
      (.prodMk (.comp .fst .snd) ((P.definable_mul.mono (subset_univ _)).comp
        (.prodMk hjpt (.comp .snd .snd))))) (.comp .fst .fst)))
    · exact hdef.comp (g := fun p : ((Fin d → K) × (K × K)) × ((Fin d → K) × (Fin d → K)) =>
        (p.1.2.1, p.2.1)) (by fun_prop)
    · exact hdef.comp (g := fun p : ((Fin d → K) × (K × K)) × ((Fin d → K) × (Fin d → K)) =>
        (p.1.2.2, p.2.2)) (by fun_prop)
  refine (congrArg (L.DefinableOver (univ : Set K)) (funext fun z => propext ?_)).mp h₁
  constructor
  · rintro ⟨⟨_, _⟩, ⟨⟨⟨x, rfl⟩, hx⟩, ⟨y, rfl⟩, hy⟩, h⟩
    refine ⟨x + j * y, ?_, hsum _ _ x y ((hiff _ _).1 hx) ((hiff _ _).1 hy)⟩
    rw [← h, P.mul_emb, P.add_emb]
  · rintro ⟨v, hv, hθv⟩
    obtain ⟨x, hx⟩ := hscalar z.2.1
    obtain ⟨y, hy⟩ := hscalar z.2.2
    refine ⟨(P.emb x, P.emb y), ⟨⟨⟨x, rfl⟩, (hiff _ _).2 hx⟩, ⟨y, rfl⟩, (hiff _ _).2 hy⟩, ?_⟩
    have h₂ : v = x + j * y := θ.injective (hθv.trans (hsum _ _ x y hx hy).symm)
    rw [P.mul_emb, P.add_emb, ← h₂, hv]

end P0010.FieldPoints
