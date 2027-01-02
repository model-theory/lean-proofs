module

public import Formalized.P0096.Bridge

/-!
# Uniformly clearing denominators in relative volume forms

For a family of valuations containing a ring of parameters B, take the
ultrafilter limit and invert all nonzero elements of B. Local witnesses
in that localization can be lifted after multiplication by a single
element of B, uniformly for all valuations containing B.
-/

@[expose] public section
noncomputable section

open Filter

namespace P0096.Cover

variable {Ω : Type} [Field Ω]

abbrev Factors (B : Subring Ω) := Finset {b : B // b ≠ 0}

def denominator {B : Subring Ω} (s : Factors B) : B := ∏ b ∈ s, b.val

theorem denominator_ne {B : Subring Ω} (s : Factors B) : denominator s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun b _ => b.property

variable (B : Subring Ω) (U : Ultrafilter (Factors B))
  (V : Factors B → Subring Ω) (hB : ∀ i, B ≤ V i)

/-- The limit valuation with all parameters inverted. -/
def localLimit (hB : ∀ i, B ≤ V i) : Subring Ω where
  carrier := {x | ∃ b : B, b ≠ 0 ∧ ∀ᶠ i in U, (b : Ω) * x ∈ V i}
  zero_mem' := ⟨1, one_ne_zero, Eventually.of_forall fun i => by simp⟩
  one_mem' := ⟨1, one_ne_zero, Eventually.of_forall fun i => by simp⟩
  neg_mem' := by
    rintro x ⟨b,hb,hx⟩
    refine ⟨b,hb,hx.mono fun i hi => ?_⟩
    rw [mul_neg]
    exact (V i).neg_mem hi
  add_mem' := by
    rintro x y ⟨b,hb,hx⟩ ⟨c,hc,hy⟩
    refine ⟨b*c,mul_ne_zero hb hc, ?_⟩
    filter_upwards [hx,hy] with i hi hj
    have he : ((↑(b*c) : Ω) * (x+y)) =
        c * ((b : Ω) * x) + b * ((c : Ω) * y) := by
      rw [Subring.coe_mul]
      ring
    rw [he]
    exact (V i).add_mem ((V i).mul_mem (hB i c.property) hi) ((V i).mul_mem (hB i b.property) hj)
  mul_mem' := by
    rintro x y ⟨b,hb,hx⟩ ⟨c,hc,hy⟩
    refine ⟨b*c,mul_ne_zero hb hc, ?_⟩
    filter_upwards [hx,hy] with i hi hj
    rw [Subring.coe_mul, mul_mul_mul_comm]
    exact (V i).mul_mem hi hj

theorem mem_localLimit {x : Ω} (h : ∀ᶠ i in U, x ∈ V i) : x ∈ localLimit B U V hB :=
  ⟨1,one_ne_zero,h.mono fun i hi => by simpa using hi⟩

theorem le_localLimit : B ≤ localLimit B U V hB :=
  fun _ hx => mem_localLimit B U V hB (Eventually.of_forall fun i => hB i hx)

theorem inv_mem_localLimit {x : Ω} (hx : x ∈ B) : x⁻¹ ∈ localLimit B U V hB := by
  by_cases h : x = 0
  · simp [h]
  refine ⟨⟨x,hx⟩, fun he => h (congrArg Subtype.val he), ?_⟩
  exact Eventually.of_forall fun i => by simp [mul_inv_cancel₀ h]

theorem localLimit_val {E : Subfield Ω} (hV : ∀ i, IsValRing E (V i)) :
    IsValRing E (localLimit B U V hB) where
  le := by
    rintro x ⟨b,hb,hx⟩
    obtain ⟨i,hi⟩ := hx.exists
    have hb' : (b : Ω) ≠ 0 := fun h => hb (Subtype.ext h)
    simpa [hb'] using E.div_mem ((hV i).le _ hi) ((hV i).le _ (hB i b.property))
  total x hx := by
    have h : ∀ᶠ i in U, x ∈ V i ∨ x⁻¹ ∈ V i :=
      Eventually.of_forall fun i => (hV i).total x hx
    exact (Ultrafilter.eventually_or.mp h).imp (mem_localLimit B U V hB)
      (mem_localLimit B U V hB)

theorem localLimit_clear
    (hU : (U : Filter (Factors B)) ≤ atTop)
    {x : Ω} (hx : x ∈ localLimit B U V hB) :
    ∀ᶠ i in U, (denominator i : Ω) * x ∈ V i := by
  classical
  obtain ⟨b,hb,hx⟩ := hx
  let t : {b : B // b ≠ 0} := ⟨b,hb⟩
  filter_upwards [hx, (eventually_ge_atTop ({t} : Factors B)).filter_mono hU] with i hi ht
  have hi' : b ∣ denominator i :=
    Finset.dvd_prod_of_mem (fun z => z.val) (show t ∈ i from ht (by simp))
  obtain ⟨c,hc⟩ := hi'
  rw [hc, Subring.coe_mul, mul_right_comm]
  exact (V i).mul_mem hi (hB i c.property)

variable {B} {F E : Subfield Ω} {d m : ℕ} {δ : Fin d → Ω → Ω}

/-- A local expression for a top form. -/
def At (V : Subring Ω) (δ : Fin d → Ω → Ω) (m : ℕ) (g : Ω) : Prop :=
  ∃ h ∈ V, ∃ u : Fin d → Ω, (∀ j, u j ∈ V) ∧ g = h * jac δ u ^ m

theorem At.left_mul {W : Subring Ω} {g c : Ω} (hg : At W δ m g) (hc : c ∈ W) :
    At W δ m (c * g) := by
  obtain ⟨h,hh,u,hu,rfl⟩ := hg
  exact ⟨_, W.mul_mem hc hh,u,hu,(mul_assoc ..).symm⟩

theorem jac_scale {t : Fin d → Ω} (hC : Coord F E t δ) {a : Ω} (ha : a ∈ F)
    {u : Fin d → Ω} (hu : ∀ j, u j ∈ E) :
    jac δ (fun j => a * u j) = a ^ d * jac δ u := by
  have h : Matrix.of (fun i j => δ i (a * u j)) =
      a • Matrix.of (fun i j => δ i (u j)) := by
    ext i j
    simp only [Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
    rw [(hC.der i).mul a (hC.le ha) _ (hu j),(hC.der i).const _ ha,mul_zero,add_zero]
  rw [jac,h,Matrix.det_smul,Fintype.card_fin,jac]

/-- A uniform denominator for a finite family of relative forms.
Here B has fraction field F in the ambient field. -/
theorem clear_family {t : Fin d → Ω} (hC : Coord F E t δ)
    (hBF : B ≤ F.toSubring)
    (hfield : ∀ W : Subring Ω, B ≤ W → (∀ z ∈ B, z⁻¹ ∈ W) → ∀ z ∈ F, z ∈ W)
    {ι : Type} [Finite ι] (g : ι → Ω)
    (hg : ∀ W : Subring Ω, IsValRing E W → (∀ z ∈ F, z ∈ W) → ∀ l, At W δ m (g l)) :
    ∃ b ∈ B, b ≠ 0 ∧ ∀ W : Subring Ω, IsValRing E W → B ≤ W →
      ∀ l, At W δ m (b * g l) := by
  classical
  by_contra h
  push Not at h
  have hk (s : Factors B) : ((denominator s : B) : Ω) ≠ 0 :=
    fun eq => denominator_ne s (Subtype.ext eq)
  choose W hW hB hbad using fun s : Factors B =>
    h (denominator s ^ (d*m+1) : Ω) (B.pow_mem (denominator s).property _)
      (pow_ne_zero _ (hk s))
  let U := Ultrafilter.of (atTop : Filter (Factors B))
  let L := localLimit B U W hB
  have hL : IsValRing E L := localLimit_val B U W hB hW
  have hF : ∀ z ∈ F, z ∈ L :=
    hfield L (le_localLimit B U W hB) (fun _ hz => inv_mem_localLimit B U W hB hz)
  have hgood : ∀ᶠ s in U, ∀ l, At (W s) δ m ((denominator s : Ω) ^ (d*m+1) * g l) := by
    refine eventually_all.mpr fun l => ?_
    obtain ⟨a,ha,u,hu,he⟩ := hg L hL hF l
    have hc := localLimit_clear B U W hB (Ultrafilter.of_le _) ha
    have hu' : ∀ᶠ s in U, ∀ j, (denominator s : Ω) * u j ∈ W s :=
      eventually_all.mpr fun j => localLimit_clear B U W hB (Ultrafilter.of_le _) (hu j)
    filter_upwards [hc,hu'] with s hs hsu
    refine ⟨_,hs,_,hsu,?_⟩
    rw [jac_scale hC (hBF (denominator s).property) (fun j => hL.le _ (hu j)), he,
      mul_pow,pow_succ,pow_mul]
    ring
  obtain ⟨s,hs⟩ := hgood.exists
  obtain ⟨l,hl⟩ := hbad s
  exact hl (hs l)

end P0096.Cover
