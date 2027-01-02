module

public import Formalized.P0160.LowerBound
public import Formalized.P0160.Positions

/-!
# Reflection of the positions of a system

Reversing the order of the positions interchanges the two sides of zero and preserves the
hypotheses used in the estimate for small vectors.
-/

@[expose] public section

universe w

namespace P0160.System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ}

/-- Conjugate a shift by negation. -/
def reflectShift (σ : ℚ ↪o ℚ) : ℚ ↪o ℚ :=
  OrderEmbedding.ofStrictMono (fun x => -σ (-x))
    fun _ _ h => neg_lt_neg (σ.strictMono (neg_lt_neg h))

theorem reflectShift_apply (σ : ℚ ↪o ℚ) (i : ℚ) : reflectShift σ i = -σ (-i) := rfl

/-- The system with all positions reflected across zero. -/
@[reducible] noncomputable def reflect (S : System.{w} e) : System.{w} e where
  L := S.L
  H := S.H
  shift σ := S.shift (reflectShift σ)
  supp F := S.supp (F.image fun x => -x)
  toFun_shift σ _ x := S.toFun_shift (reflectShift σ) x
  shift_shift σ τ c := by
    rw [S.shift_shift]
    congr 2
    ext i
    simp [reflectShift_apply]
  supp_mono _ _ h := S.supp_mono (Finset.image_mono _ h)
  exists_mem_supp c := by
    obtain ⟨F, hF⟩ := S.exists_mem_supp c
    refine ⟨F.image (fun x => -x), ?_⟩
    simpa [Finset.image_image] using hF
  shift_mem_supp σ _ _ hc := by
    refine mem_supp_of_subset ?_ (S.shift_mem_supp (reflectShift σ) hc)
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
    refine Finset.mem_image.2 ⟨_, Finset.mem_map_of_mem _ hk, ?_⟩
    change -σ k = reflectShift σ (-k)
    rw [reflectShift_apply, neg_neg]
  shift_congr hc h := by
    refine S.shift_congr hc fun i hi => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    rw [reflectShift_apply, reflectShift_apply, neg_neg, h j hj]

theorem IsClosed.reflect (hS : S.IsClosed) : S.reflect.IsClosed := fun F => hS (F.image (-·))

theorem HasSmallBases.reflect (hsb : S.HasSmallBases) : S.reflect.HasSmallBases :=
  fun F => hsb (F.image (-·))

theorem exists_pos_reflect (hpos : ∃ c ∈ S.supp ∅, 0 < S.H.ht c) :
    ∃ c ∈ S.reflect.supp ∅, 0 < S.reflect.H.ht c := by
  obtain ⟨c, hc, hc'⟩ := hpos
  exact ⟨c, by simpa [reflect] using hc, hc'⟩

theorem IsOuter.reflect {F : Finset ℚ} (hF : IsOuter a b F) :
    IsOuter (-b) (-a) (F.image fun x => -x) := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
  exact (hF j hj).elim (fun h => .inr (neg_lt_neg h)) (fun h => .inl (neg_lt_neg h))

/-- Reflection takes the sector for the reflected interval to the sector for the original one. -/
theorem reflect_sector (S : System.{w} e) (J : Finset ℚ) :
    S.reflect.sector (-b) (-a) J = S.sector a b (J.image fun x => -x) := by
  ext c
  rw [mem_sector, mem_sector]
  constructor
  · rintro ⟨F, hF, hc⟩
    refine ⟨F.image (fun x => -x), by simpa using hF.reflect, ?_⟩
    change c ∈ S.supp ((J ∪ F).image fun x => -x) at hc
    rwa [Finset.image_union] at hc
  · rintro ⟨F, hF, hc⟩
    refine ⟨_, hF.reflect, ?_⟩
    change c ∈ S.supp ((J ∪ F.image (fun x => -x)).image fun x => -x)
    simpa [Finset.image_union, Finset.image_image] using hc

end P0160.System
