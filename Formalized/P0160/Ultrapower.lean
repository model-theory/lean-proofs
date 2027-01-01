module

public import Formalized.P0102.UltraproductField
public import Formalized.P0160.System

/-!
# The iterated ultrapowers of a globally valued field

Let `K` be a field with a global height and let `D` be an ultrafilter on a set `J`. Let `U` be the
ultrafilter on the functions `x : ℚ → J` whose limits are the iterated limits along `D`
(`Ultrafilter.iter`). In the bounded ultrapower of `K` with respect to `U` we consider the classes
of the families `(a x)` that depend only on the values of `x` at the numbers in a finite set `F`.
They form a subfield, and an embedding `σ` of the order `ℚ` maps the class of `x ↦ a x` to the class
of `x ↦ a (x ∘ σ)`. So the union of these subfields is a system in the sense of `P0160.System`.

## Main definitions and results

* `P0160.iteratedUltrapower H D`: the system.
* `P0160.isClosed_iteratedUltrapower`: if `K` is algebraically closed, then the fields `S F` are
  algebraically closed.
* `P0160.coord`: for a family `c : J → K` of bounded height and a rational number `t` the class of
  `x ↦ c (x t)`, an element with support in `{t}`.
-/

@[expose] public section

open P0102 GaugedLogic Filter Topology Function MvPolynomial

universe w

namespace P0160

variable {e : ℝ} {K : Type w} [Field K] (H : GVFHeight e K) {J : Type} (D : Ultrafilter J)

/-- The families of bounded height that represent the elements of the ultrapower. -/
abbrev Fam : Type w := BddSeq (fun _ : ℚ → J => H.toStr) (D.iter ℚ)

/-- The bounded ultrapower. -/
abbrev Ultra : Type w := Ultraproduct (fun _ : ℚ → J => H.toStr) (D.iter ℚ)

/-- The height on the bounded ultrapower. -/
noncomputable abbrev ultraHeight : GVFHeight e (Ultra H D) :=
  GVFHeight.ultraproduct (fun _ : ℚ → J => H) (D.iter ℚ)

variable {H D}

/-- The value of a family at a function `x`, as an element of the field. -/
noncomputable def famVal (a : Fam H D) (x : ℚ → J) : K := a.eval x

/-- The family `a` depends only on the coordinates in the finite set `F`. -/
def HasSupp (a : Fam H D) (F : Finset ℚ) : Prop := DependsOn (famVal a) (F : Set ℚ)

/-- The class of a family. -/
noncomputable def cls (a : Fam H D) : Ultra H D := Ultraproduct.mk a

theorem cls_eq_cls {a b : Fam H D} :
    cls a = cls b ↔ ∀ᶠ x in (D.iter ℚ : Filter (ℚ → J)), famVal a x = famVal b x :=
  Ultraproduct.mk_eq_mk

theorem cls_surjective : Surjective (cls : Fam H D → Ultra H D) :=
  Ultraproduct.mk_surjective

theorem cls_eq_zero_iff {a : Fam H D} :
    cls a = 0 ↔ ∀ᶠ x in (D.iter ℚ : Filter (ℚ → J)), famVal a x = 0 :=
  GVFHeight.mk_eq_zero_iff (H := fun _ : ℚ → J => H) (D := D.iter ℚ) a

/-- A family of elements whose heights are bounded almost everywhere. -/
noncomputable def famOf (f : (ℚ → J) → K)
    (hf : ∃ C : ℝ, ∀ᶠ x in (D.iter ℚ : Filter (ℚ → J)), H.ht (f x) ≤ C) : Fam H D :=
  ⟨f, hf⟩

theorem famVal_famOf (f : (ℚ → J) → K)
    (hf : ∃ C : ℝ, ∀ᶠ x in (D.iter ℚ : Filter (ℚ → J)), H.ht (f x) ≤ C) :
    famVal (famOf (H := H) (D := D) f hf) = f :=
  rfl

theorem exists_ht_famVal_le (a : Fam H D) :
    ∃ C : ℝ, ∀ᶠ x in (D.iter ℚ : Filter (ℚ → J)), H.ht (famVal a x) ≤ C :=
  a.2

theorem HasSupp.mono {a : Fam H D} {F G : Finset ℚ} (ha : HasSupp a F) (h : F ⊆ G) :
    HasSupp a G :=
  fun _ _ hxy => ha fun i hi => hxy i (h hi)

/-- The value of a polynomial with integer coefficients at the classes of families is the class of
the family of the values. -/
theorem exists_cls_eq_aeval {τ : Type} (a : τ → Fam H D) (p : MvPolynomial τ ℤ) :
    ∃ b : Fam H D, cls b = aeval (fun s => cls (a s)) p ∧
      (∀ x, famVal b x = aeval (fun s => famVal (a s) x) p) ∧
        ∀ F : Finset ℚ, (∀ s, HasSupp (a s) F) → HasSupp b F := by
  obtain ⟨b, hb, hb'⟩ := GVFHeight.exists_mk_eq_aeval (H := fun _ : ℚ → J => H)
    (D := D.iter ℚ) (σ := τ) a p
  have h (x : ℚ → J) : famVal b x = aeval (fun s => famVal (a s) x) p := hb' x
  refine ⟨b, hb, h, fun F hF x y hxy => ?_⟩
  exact (h x).trans
    ((congrArg (fun v => aeval v p) (funext fun s => hF s hxy)).trans (h y).symm)

/-- The case of two families. -/
theorem exists_cls_eq_aeval_two (a b : Fam H D) (p : MvPolynomial Bool ℤ) :
    ∃ c : Fam H D, cls c = aeval (fun i => bif i then cls a else cls b) p ∧
      (∀ x, famVal c x = aeval (fun i => bif i then famVal a x else famVal b x) p) ∧
        ∀ F : Finset ℚ, HasSupp a F → HasSupp b F → HasSupp c F := by
  obtain ⟨c, h1, h2, h3⟩ := exists_cls_eq_aeval (fun i : Bool => bif i then a else b) p
  refine ⟨c, h1.trans ?_, fun x => (h2 x).trans ?_, fun F ha hb => h3 F fun i => ?_⟩
  · exact congrArg (fun v => aeval v p) (funext fun i => by cases i <;> rfl)
  · exact congrArg (fun v => aeval v p) (funext fun i => by cases i <;> rfl)
  · cases i
    exacts [hb, ha]

/-! ### The subfields -/

variable (H D) in
/-- The subfield of the classes of families that depend only on the coordinates in `F`. -/
noncomputable def ultraSupp (F : Finset ℚ) : Subfield (Ultra H D) where
  carrier := {z | ∃ a : Fam H D, HasSupp a F ∧ cls a = z}
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    obtain ⟨c, h1, -, h3⟩ := exists_cls_eq_aeval_two a b (X true + X false)
    exact ⟨c, h3 F ha hb, h1.trans (by simp)⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    obtain ⟨c, h1, -, h3⟩ := exists_cls_eq_aeval_two a b (X true * X false)
    exact ⟨c, h3 F ha hb, h1.trans (by simp)⟩
  zero_mem' := by
    obtain ⟨c, h1, -, h3⟩ := exists_cls_eq_aeval (H := H) (D := D) Empty.elim 0
    exact ⟨c, h3 F nofun, h1.trans (map_zero _)⟩
  one_mem' := by
    obtain ⟨c, h1, -, h3⟩ := exists_cls_eq_aeval (H := H) (D := D) Empty.elim 1
    exact ⟨c, h3 F nofun, h1.trans (map_one _)⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨c, h1, -, h3⟩ := exists_cls_eq_aeval (fun _ : Unit => a) (-X ())
    exact ⟨c, h3 F fun _ => ha, h1.trans (by simp)⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    by_cases h0 : cls a = 0
    · refine ⟨a, ha, ?_⟩
      rw [h0, inv_zero]
    let b : Fam H D := famOf (fun x => (famVal a x)⁻¹) (by
      obtain ⟨C, hC⟩ := exists_ht_famVal_le a
      exact ⟨C, hC.mono fun x hx => (H.ht_inv _).trans_le hx⟩)
    refine ⟨b, fun x y hxy => congrArg (·⁻¹) (ha hxy), ?_⟩
    obtain ⟨c, h1, h2, -⟩ := exists_cls_eq_aeval_two a b (X true * X false)
    obtain ⟨d, h3, h4, -⟩ := exists_cls_eq_aeval (H := H) (D := D) Empty.elim 1
    have h5 : cls a * cls b = 1 := by
      have h6 : cls c = cls d := by
        rw [cls_eq_cls]
        have h7 : ∀ᶠ x in (D.iter ℚ : Filter (ℚ → J)), famVal a x ≠ 0 :=
          Ultrafilter.eventually_not.2 fun h => h0 (cls_eq_zero_iff.2 h)
        refine h7.mono fun x hx => ?_
        have h8 : famVal b x = (famVal a x)⁻¹ := rfl
        rw [h2, h4]
        simp [h8, hx]
      have h8 := h1.symm.trans (h6.trans h3)
      simpa using h8
    exact eq_inv_of_mul_eq_one_right h5

theorem mem_ultraSupp {F : Finset ℚ} {z : Ultra H D} :
    z ∈ ultraSupp H D F ↔ ∃ a : Fam H D, HasSupp a F ∧ cls a = z :=
  Iff.rfl

theorem ultraSupp_mono : Monotone (ultraSupp H D) := by
  rintro F G h _ ⟨a, ha, rfl⟩
  exact ⟨a, ha.mono h, rfl⟩

variable (H D) in
/-- The subfield of the classes of families that depend only on finitely many coordinates. -/
noncomputable def ultraFin : Subfield (Ultra H D) := ⨆ F, ultraSupp H D F

theorem mem_ultraFin {z : Ultra H D} :
    z ∈ ultraFin H D ↔ ∃ (F : Finset ℚ) (a : Fam H D), HasSupp a F ∧ cls a = z :=
  Subfield.mem_iSup_of_directed ultraSupp_mono.directed_le

theorem cls_mem_ultraFin {a : Fam H D} {F : Finset ℚ} (ha : HasSupp a F) : cls a ∈ ultraFin H D :=
  mem_ultraFin.2 ⟨F, a, ha, rfl⟩

/-! ### The shifts -/

/-- The family `x ↦ a (x ∘ σ)`. -/
noncomputable def famShift (σ : ℚ ↪o ℚ) (a : Fam H D) {F : Finset ℚ} (ha : HasSupp a F) : Fam H D :=
  famOf (fun x => famVal a (x ∘ σ)) (by
    obtain ⟨C, hC⟩ := exists_ht_famVal_le a
    refine ⟨C, (Ultrafilter.eventually_iter_comp_iff (F := F)
      (P := fun x => H.ht (famVal a x) ≤ C) (fun x y hxy => ?_) σ).2 hC⟩
    simp only [ha hxy])

theorem famVal_famShift (σ : ℚ ↪o ℚ) (a : Fam H D) {F : Finset ℚ} (ha : HasSupp a F) (x : ℚ → J) :
    famVal (famShift σ a ha) x = famVal a (x ∘ σ) :=
  rfl

theorem hasSupp_famShift (σ : ℚ ↪o ℚ) {a : Fam H D} {F : Finset ℚ} (ha : HasSupp a F) :
    HasSupp (famShift σ a ha) (F.map σ.toEmbedding) :=
  Ultrafilter.dependsOn_comp_orderEmbedding ha σ

theorem cls_famShift_congr (σ : ℚ ↪o ℚ) {a b : Fam H D} {F G : Finset ℚ} (ha : HasSupp a F)
    (hb : HasSupp b G) (h : cls a = cls b) : cls (famShift σ a ha) = cls (famShift σ b hb) := by
  rw [cls_eq_cls] at h ⊢
  refine (Ultrafilter.eventually_iter_comp_iff (F := F ∪ G)
    (P := fun x => famVal a x = famVal b x) (fun x y hxy => ?_) σ).2 h
  have h1 : famVal a x = famVal a y := ha.mono Finset.subset_union_left hxy
  have h2 : famVal b x = famVal b y := hb.mono Finset.subset_union_right hxy
  simp only [h1, h2]

/-- The image of an element under a shift, by a choice of a representing family. -/
noncomputable def shiftFun (σ : ℚ ↪o ℚ) (z : ultraFin H D) : ultraFin H D :=
  ⟨cls (famShift σ _ (mem_ultraFin.1 z.2).choose_spec.choose_spec.1),
    cls_mem_ultraFin (hasSupp_famShift σ _)⟩

theorem coe_shiftFun (σ : ℚ ↪o ℚ) {z : ultraFin H D} {a : Fam H D} {F : Finset ℚ}
    (ha : HasSupp a F) (h : cls a = z) : (shiftFun σ z : Ultra H D) = cls (famShift σ a ha) :=
  cls_famShift_congr σ _ ha ((mem_ultraFin.1 z.2).choose_spec.choose_spec.2.trans h.symm)

/-- Finitely many elements are represented by families with a common finite support. -/
theorem exists_common_supp {τ : Type} [Finite τ] (z : τ → ultraFin H D) :
    ∃ (F : Finset ℚ) (a : τ → Fam H D), ∀ s, HasSupp (a s) F ∧ cls (a s) = z s := by
  have := Fintype.ofFinite τ
  choose F a ha using fun s => mem_ultraFin.1 (z s).2
  exact ⟨Finset.univ.biUnion F, a, fun s =>
    ⟨(ha s).1.mono (Finset.subset_biUnion_of_mem F (Finset.mem_univ s)), (ha s).2⟩⟩

/-- A shift is compatible with every operation that is given by a polynomial in two variables. -/
theorem cls_famShift_aeval_two (σ : ℚ ↪o ℚ) {a b c : Fam H D} {F : Finset ℚ} (ha : HasSupp a F)
    (hb : HasSupp b F) (hc : HasSupp c F) (p : MvPolynomial Bool ℤ)
    (h : ∀ x, famVal c x = aeval (fun i => bif i then famVal a x else famVal b x) p) :
    cls (famShift σ c hc) =
      aeval (fun i => bif i then cls (famShift σ a ha) else cls (famShift σ b hb)) p := by
  obtain ⟨d, h1, h2, -⟩ := exists_cls_eq_aeval_two (famShift σ a ha) (famShift σ b hb) p
  rw [← h1, cls_eq_cls]
  refine .of_forall fun x => ?_
  rw [h2, famVal_famShift, h]
  rfl

theorem exists_common_supp_two (z w : ultraFin H D) : ∃ (F : Finset ℚ) (a b : Fam H D),
    HasSupp a F ∧ cls a = z ∧ HasSupp b F ∧ cls b = w := by
  obtain ⟨F, a, ha⟩ := exists_common_supp fun i : Bool => bif i then z else w
  exact ⟨F, a true, a false, (ha true).1, (ha true).2, (ha false).1, (ha false).2⟩

theorem shiftFun_one (σ : ℚ ↪o ℚ) : shiftFun σ (1 : ultraFin H D) = 1 := by
  obtain ⟨c, h1, h2, h3⟩ := exists_cls_eq_aeval (H := H) (D := D) Empty.elim 1
  have hc : HasSupp c ∅ := h3 ∅ nofun
  have h4 : cls c = ((1 : ultraFin H D) : Ultra H D) := h1.trans (map_one _)
  refine Subtype.ext ((coe_shiftFun σ hc h4).trans (Eq.trans ?_ h4))
  rw [cls_eq_cls]
  refine .of_forall fun x => ?_
  rw [famVal_famShift, h2, h2, map_one, map_one]

theorem shiftFun_mul (σ : ℚ ↪o ℚ) (z w : ultraFin H D) :
    shiftFun σ (z * w) = shiftFun σ z * shiftFun σ w := by
  obtain ⟨F, a, b, ha, haz, hb, hbw⟩ := exists_common_supp_two z w
  obtain ⟨c, h1, h2, h3⟩ := exists_cls_eq_aeval_two a b (X true * X false)
  have h4 : cls c = ((z * w : ultraFin H D) : Ultra H D) := by
    simpa [haz, hbw] using h1
  refine Subtype.ext ?_
  change (shiftFun σ (z * w) : Ultra H D) = shiftFun σ z * shiftFun σ w
  rw [coe_shiftFun σ (h3 F ha hb) h4, coe_shiftFun σ ha haz, coe_shiftFun σ hb hbw,
    cls_famShift_aeval_two σ ha hb _ _ h2]
  simp

theorem shiftFun_add (σ : ℚ ↪o ℚ) (z w : ultraFin H D) :
    shiftFun σ (z + w) = shiftFun σ z + shiftFun σ w := by
  obtain ⟨F, a, b, ha, haz, hb, hbw⟩ := exists_common_supp_two z w
  obtain ⟨c, h1, h2, h3⟩ := exists_cls_eq_aeval_two a b (X true + X false)
  have h4 : cls c = ((z + w : ultraFin H D) : Ultra H D) := by
    simpa [haz, hbw] using h1
  refine Subtype.ext ?_
  change (shiftFun σ (z + w) : Ultra H D) = shiftFun σ z + shiftFun σ w
  rw [coe_shiftFun σ (h3 F ha hb) h4, coe_shiftFun σ ha haz, coe_shiftFun σ hb hbw,
    cls_famShift_aeval_two σ ha hb _ _ h2]
  simp

variable (H D) in
/-- The shift by an embedding of the order, as a homomorphism of rings. -/
noncomputable def shiftHom (σ : ℚ ↪o ℚ) : ultraFin H D →+* ultraFin H D where
  toFun := shiftFun σ
  map_one' := shiftFun_one σ
  map_mul' := shiftFun_mul σ
  map_zero' := by
    have h := shiftFun_add σ (0 : ultraFin H D) 0
    rw [add_zero] at h
    exact (add_eq_left.1 h.symm)
  map_add' := shiftFun_add σ

theorem coe_shiftHom (σ : ℚ ↪o ℚ) {z : ultraFin H D} {a : Fam H D} {F : Finset ℚ}
    (ha : HasSupp a F) (h : cls a = z) : (shiftHom H D σ z : Ultra H D) = cls (famShift σ a ha) :=
  coe_shiftFun σ ha h

/-- Limits along the iterated ultrafilter are invariant under the shifts. -/
theorem tendsto_comp_orderEmbedding {g : (ℚ → J) → ℝ} {F : Finset ℚ}
    (hg : DependsOn g (F : Set ℚ)) (σ : ℚ ↪o ℚ) {r : ℝ}
    (h : Tendsto g (D.iter ℚ : Filter (ℚ → J)) (𝓝 r)) :
    Tendsto (fun x => g (x ∘ σ)) (D.iter ℚ : Filter (ℚ → J)) (𝓝 r) := by
  intro s hs
  refine (Ultrafilter.eventually_iter_comp_iff (F := F) (P := fun x => g x ∈ s)
    (fun x y hxy => ?_) σ).2 (h hs)
  simp only [hg hxy]

/-- The shifts preserve the height. -/
theorem toFun_shiftHom (σ : ℚ ↪o ℚ) {n : ℕ} (z : Fin n → ultraFin H D) :
    (ultraHeight H D).toFun (fun j => (shiftHom H D σ (z j) : Ultra H D)) =
      (ultraHeight H D).toFun fun j => (z j : Ultra H D) := by
  obtain ⟨F, a, ha⟩ := exists_common_supp z
  have h1 : Tendsto (fun x => H.toFun fun j => famVal (a j) x) (D.iter ℚ : Filter (ℚ → J))
      (𝓝 ((ultraHeight H D).toFun fun j => cls (a j))) :=
    GVFHeight.tendsto_toFun_mk (H := fun _ : ℚ → J => H) (D := D.iter ℚ) a
  have h2 : Tendsto (fun x => H.toFun fun j => famVal (famShift σ (a j) (ha j).1) x)
      (D.iter ℚ : Filter (ℚ → J))
      (𝓝 ((ultraHeight H D).toFun fun j => cls (famShift σ (a j) (ha j).1))) :=
    GVFHeight.tendsto_toFun_mk (H := fun _ : ℚ → J => H) (D := D.iter ℚ)
      fun j => famShift σ (a j) (ha j).1
  have h3 := tendsto_comp_orderEmbedding (F := F) (fun x y hxy =>
    congrArg H.toFun (funext fun j => (ha j).1 hxy)) σ h1
  have h4 := tendsto_nhds_unique h2 h3
  rw [show (fun j => (shiftHom H D σ (z j) : Ultra H D)) =
      fun j => cls (famShift σ (a j) (ha j).1) from
        funext fun j => coe_shiftHom σ (ha j).1 (ha j).2, h4]
  exact congrArg _ (funext fun j => (ha j).2)

/-! ### The system -/

variable (H D) in
/-- **The iterated ultrapower of a globally valued field along the rational numbers.** -/
noncomputable def iteratedUltrapower : System.{w} e where
  L := ultraFin H D
  H := (ultraHeight H D).comap (ultraFin H D).subtype
  shift := shiftHom H D
  supp F := (ultraSupp H D F).comap (ultraFin H D).subtype
  toFun_shift σ _ z := toFun_shiftHom σ z
  shift_shift σ τ z := by
    obtain ⟨F, a, ha, hz⟩ := mem_ultraFin.1 z.2
    refine Subtype.ext ?_
    rw [coe_shiftHom σ (hasSupp_famShift τ ha) (coe_shiftHom τ ha hz).symm,
      coe_shiftHom (τ.trans σ) ha hz]
    exact cls_eq_cls.2 (.of_forall fun x => rfl)
  supp_mono _ _ h _ hz := ultraSupp_mono h hz
  exists_mem_supp z := mem_ultraFin.1 z.2
  shift_mem_supp σ F z hz := by
    obtain ⟨a, ha, hz⟩ := hz
    exact ⟨famShift σ a ha, hasSupp_famShift σ ha, (coe_shiftHom σ ha hz).symm⟩
  shift_congr {σ τ F z} hz h := by
    obtain ⟨a, ha, hz⟩ := hz
    refine Subtype.ext ?_
    rw [coe_shiftHom σ ha hz, coe_shiftHom τ ha hz]
    refine cls_eq_cls.2 (.of_forall fun x => ?_)
    rw [famVal_famShift, famVal_famShift]
    exact ha fun i hi => congrArg x (h i hi)

/-! ### Algebraically closed fields -/

private theorem exists_root_of_ne_zero {E : Type*} [Field E] [IsAlgClosed E] {n : ℕ} (hn : n ≠ 0)
    (c : Fin n → E) : ∃ z : E, z ^ n + ∑ j, c j * z ^ (j : ℕ) = 0 := by
  have h1 := Polynomial.degree_sum_fin_lt c
  have h2 := (Polynomial.degree_add_eq_left_of_degree_lt
    (h1.trans_eq (Polynomial.degree_X_pow (R := E) n).symm)).trans (Polynomial.degree_X_pow n)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ (h2.trans_ne (Nat.cast_ne_zero.2 hn))
  exact ⟨z, by simpa [Polynomial.IsRoot, Polynomial.eval_finsetSum] using hz⟩

theorem isAlgClosed_ultraSupp [IsAlgClosed K] (F : Finset ℚ) : IsAlgClosed (ultraSupp H D F) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hp' => ?_
  obtain ⟨n, hn⟩ : ∃ n, p.natDegree = n := ⟨_, rfl⟩
  have hn0 : n ≠ 0 := hn ▸ hp'.natDegree_pos.ne'
  choose c hcs hc using fun j : Fin n => mem_ultraSupp.1 (p.coeff j).2
  -- a root of a polynomial over `K` is chosen as a function of the coefficients
  choose root hroot using fun c : Fin n → K => exists_root_of_ne_zero hn0 c
  choose C hC using fun j => exists_ht_famVal_le (c j)
  have hz : ∃ C : ℝ, ∀ᶠ x in (D.iter ℚ : Filter (ℚ → J)),
      H.ht (root fun j => famVal (c j) x) ≤ C := by
    refine ⟨∑ j, C j + Real.logb 2 n * e, (eventually_all.2 hC).mono fun x hx => ?_⟩
    refine (H.ht_le_of_root _ (hroot _)).trans (add_le_add_left ?_ _)
    exact (H.height_option_le_sum_ht _).trans (Finset.sum_le_sum fun j _ => hx j)
  let z : Fam H D := famOf _ hz
  have hzs : HasSupp z F := fun x y hxy =>
    congrArg root (funext fun j => hcs j hxy)
  refine ⟨⟨cls z, z, hzs, rfl⟩, Subtype.ext ?_⟩
  -- the class of these roots is a root
  obtain ⟨d, h1, h2, -⟩ := exists_cls_eq_aeval (fun o : Option (Fin n) => o.elim z c)
    (X none ^ n + ∑ j : Fin n, X (some j) * X none ^ (j : ℕ))
  have h3 : cls d = 0 := by
    refine cls_eq_zero_iff.2 (.of_forall fun x => ?_)
    rw [h2]
    simp only [map_add, map_pow, map_sum, map_mul, aeval_X]
    exact hroot _
  rw [h3] at h1
  have h4 : ((p.eval ⟨cls z, z, hzs, rfl⟩ : ultraSupp H D F) : Ultra H D) =
      (p.map (ultraSupp H D F).subtype).eval (cls z) :=
    (Polynomial.eval_map_apply (ultraSupp H D F).subtype
      (⟨cls z, z, hzs, rfl⟩ : ultraSupp H D F)).symm
  rw [h4, hp.as_sum, hn, Finset.sum_range]
  simpa [Polynomial.map_sum, Polynomial.eval_finsetSum, hc] using h1.symm

/-- If `K` is algebraically closed, then the fields of the elements with support in a given finite
set are algebraically closed. -/
theorem isClosed_iteratedUltrapower [IsAlgClosed K] : (iteratedUltrapower H D).IsClosed := by
  intro F
  have := isAlgClosed_ultraSupp (H := H) (D := D) F
  let f : ultraSupp H D F →+* (iteratedUltrapower H D).supp F :=
    ((ultraSupp H D F).subtype.codRestrict (ultraFin H D) fun z =>
      mem_ultraFin.2 ⟨F, z.2⟩).codRestrict ((iteratedUltrapower H D).supp F) fun z => z.2
  have hf : Bijective f := ⟨f.injective, fun z => ⟨⟨z.1.1, z.2⟩, rfl⟩⟩
  exact IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective f hf)

/-! ### The elements of the indiscernible sequence -/

section Coord

variable (c : J → K) {C : ℝ} (hc : ∀ j, H.ht (c j) ≤ C)

/-- The family `x ↦ c (x t)`. -/
noncomputable def coordFam (t : ℚ) : Fam H D :=
  famOf (fun x => c (x t)) ⟨C, .of_forall fun x => hc (x t)⟩

theorem hasSupp_coordFam (t : ℚ) : HasSupp (coordFam (D := D) c hc t) {t} :=
  fun _ _ h => congrArg c (h t (by simp))

/-- The class of the family `x ↦ c (x t)`. For different `t` these elements form an indiscernible
sequence. -/
noncomputable def coord (t : ℚ) : (iteratedUltrapower H D).L :=
  ⟨cls (coordFam c hc t), cls_mem_ultraFin (hasSupp_coordFam c hc t)⟩

theorem coord_mem_supp (t : ℚ) : coord c hc t ∈ (iteratedUltrapower H D).supp {t} :=
  ⟨coordFam c hc t, hasSupp_coordFam c hc t, rfl⟩

theorem shift_coord (σ : ℚ ↪o ℚ) (t : ℚ) :
    (iteratedUltrapower H D).shift σ (coord c hc t) = coord c hc (σ t) := by
  refine Subtype.ext ((coe_shiftHom σ (hasSupp_coordFam c hc t) rfl).trans ?_)
  exact cls_eq_cls.2 (.of_forall fun x => rfl)

end Coord

/-- The value of a formula without quantifiers at the elements `coord` is the limit of its values
along the iterated ultrafilter. -/
theorem tendsto_value_coord {τ : Type} [Finite τ] (c : τ → J → K) {C : ℝ}
    (hc : ∀ s j, H.ht (c s j) ≤ C) (t : τ → ℚ) {φ : Formula gvf τ} (hφ : φ.IsQF) :
    Tendsto (fun x : ℚ → J => φ.value (M := H.toStr) fun s => c s (x (t s)))
      (D.iter ℚ : Filter (ℚ → J))
      (𝓝 (φ.value (M := (iteratedUltrapower H D).H.toStr) fun s => coord (c s) (hc s) (t s))) := by
  let f : Emb gvf (iteratedUltrapower H D).H.toStr (ultraHeight H D).toStr :=
    (iteratedUltrapower H D).H.toEmb (ultraHeight H D) (ultraFin H D).subtype fun _ => rfl
  have h1 := Ultraproduct.tendsto_value (M := fun _ : ℚ → J => H.toStr) (D := D.iter ℚ) φ
    fun s => coordFam (c s) (hc s) (t s)
  have h2 := hφ.value_comp f fun s => coord (c s) (hc s) (t s)
  have h3 (v : τ → Ultra H D) : @Formula.value gvf (Ultra H D) (ultraHeight H D).toStructure τ φ v =
      φ.value v := by
    rw [GVFHeight.toStructure_ultraproduct]
  rw [← h2]
  exact (h3 _).symm ▸ h1

end P0160
