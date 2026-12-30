module

public import Formalized.P0038.Frame.Finsupp
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Independent families over division subrings

Let `Q` and `L` be division rings with a homomorphism `ι : Q → L`. This file has the basic facts on
families in a vector space over `L` that are left independent over `Q` (`P0038.Indep`), and three
results that are used for frames.

* `P0038.Indep.exists_extend`: an additive map that is linear over `Q` can be prescribed on an
  independent family.
* `P0038.exists_indep_basis`: there is a basis.
* `P0038.indep_of_fixed`: let `E₀ → E` be division rings. If a set of semilinear automorphisms has
  no fixed elements in `E` outside of `E₀`, then a family of fixed elements that is independent over
  `E₀` is independent over `E`.
* `P0038.indep_switch`: let `A` and `C` be division subrings of `M` that contain `E`. If the right
  independent families over `E` in `A` stay right independent over `C`, then the left independent
  families over `E` in `C` stay left independent over `A`.
* `P0038.Frame.Strong.indep`: in a faithful frame the images of representatives of different right
  cosets of a strong subgroup `H` are left independent over the division subring that is generated
  by `Q` and `H`.
-/

@[expose] public section

namespace P0038

open MulOpposite

section General

variable {Q L V W I : Type*} [DivisionRing Q] [DivisionRing L] [AddCommGroup V] [Module L V]
  [AddCommGroup W] [Module Q W] {ι : Q →+* L} {v : I → V}

/-- Independence is linear independence for the module structure that is given by `ι`. -/
theorem indep_iff_linearIndependent : Indep ι v ↔
    (letI : Module Q V := Module.compHom V ι
     LinearIndependent Q v) :=
  letI : Module Q V := Module.compHom V ι
  (linearIndependent_iff (R := Q) (v := v)).symm

/-- An additive map that is linear over `Q` can be prescribed on an independent family. -/
theorem Indep.exists_extend (hv : Indep ι v) (w : I → W) :
    ∃ f : V →+ W, (∀ q x, f (ι q • x) = q • f x) ∧ ∀ i, f (v i) = w i := by
  let _ : Module Q V := Module.compHom V ι
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination Q v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (indep_iff_linearIndependent.1 hv))
  refine ⟨((Finsupp.linearCombination Q w).comp g).toAddMonoidHom,
    fun q x => ((Finsupp.linearCombination Q w).comp g).map_smul q x, fun i => ?_⟩
  have h1 := LinearMap.congr_fun hg (Finsupp.single i 1)
  rw [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul] at h1
  change Finsupp.linearCombination Q w (g (v i)) = w i
  rw [h1, LinearMap.id_apply, Finsupp.linearCombination_single, one_smul]

/-- Every vector space over `L` has a basis over `Q`. -/
theorem exists_indep_basis (ι : Q →+* L) (V : Type*) [AddCommGroup V] [Module L V] :
    ∃ s : Set V, Indep ι (fun x : s => (x : V)) ∧
      ∀ x : V, ∃ a : s →₀ Q, x = a.sum fun i q => ι q • (i : V) := by
  let _ : Module Q V := Module.compHom V ι
  let b := Module.Basis.ofVectorSpace Q V
  refine ⟨_, indep_iff_linearIndependent.2 (Module.Basis.ofVectorSpaceIndex.linearIndependent Q V),
    fun x => ⟨b.repr x, ?_⟩⟩
  conv_lhs => rw [← b.linearCombination_repr x]
  rw [Finsupp.linearCombination_apply]
  exact Finsupp.sum_congr fun i _ => congrArg (_ • ·) (Module.Basis.ofVectorSpace_apply_self Q V i)

/-- Independence over the image of a homomorphism and extension of the ambient space. -/
theorem Indep.map {V' : Type*} {L' : Type*} [DivisionRing L'] [AddCommGroup V'] [Module L' V']
    {ε : L →+* L'} (hv : Indep ι v) {f : V →+ V'} (hf : Function.Injective f)
    (hfl : ∀ x y, f (x • y) = ε x • f y) : Indep (ε.comp ι) fun i => f (v i) := fun a ha =>
  hv a (hf (by
    rw [map_finsuppSum, map_zero, ← ha]
    exact Finsupp.sum_congr fun i _ => hfl _ _))

theorem Indep.ne_zero (hv : Indep ι v) (i : I) : v i ≠ 0 := fun h =>
  one_ne_zero (α := Q) ((Finsupp.single_eq_zero (a := i)).1 (hv (Finsupp.single i 1) (by simp [h])))

/-- **Fixed elements.** Let `κ : E₀ → E` be a homomorphism of division rings and `θ p` additive maps
that are semilinear over `E`, such that every element of `E` that is fixed by all `e p` comes from
`E₀`. If a family of vectors that are fixed by all `θ p` is independent over `E₀`, then it is
independent over `E`. -/
theorem indep_of_fixed {E₀ E : Type*} [DivisionRing E₀] [DivisionRing E] {κ : E₀ →+* E}
    {i : E →+* L} {Θ : Type*} (θ : Θ → V →+ V) (e : Θ → E → E)
    (hθ : ∀ p x w, θ p (i x • w) = i (e p x) • θ p w)
    (hfix : ∀ x, (∀ p, e p x = x) → ∃ y, κ y = x) (hv : ∀ p k, θ p (v k) = v k)
    (h : Indep (i.comp κ) v) : Indep i v := by
  have key : ∀ (n : ℕ) (a : I →₀ E), a.support.card = n →
      (a.sum fun k x => i x • v k) = 0 → a = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a hn ha
      by_contra h0
      obtain ⟨k₀, hk₀⟩ := Finsupp.ne_iff.1 h0
      rw [zero_apply] at hk₀
      have hvk : v k₀ ≠ 0 := h.ne_zero k₀
      -- values of `e p`
      have he0 (p : Θ) : e p 0 = 0 := by
        have h1 := hθ p 0 (v k₀)
        rw [map_zero, zero_smul, map_zero, hv] at h1
        exact (map_eq_zero i).1 ((smul_eq_zero.1 h1.symm).resolve_right hvk)
      have he1 (p : Θ) : e p 1 = 1 := by
        have h1 := hθ p 1 (v k₀)
        rw [map_one, one_smul, hv] at h1
        refine i.injective (sub_eq_zero.1 ((smul_eq_zero.1 ?_).resolve_right hvk))
        rw [map_one, sub_smul, one_smul, ← h1, sub_self]
      -- normalize the relation
      let b : I →₀ E := (a k₀)⁻¹ • a
      have hb1 : b k₀ = 1 := inv_mul_cancel₀ hk₀
      have hbs : b.support = a.support := Finsupp.support_smul_eq (inv_ne_zero hk₀)
      have hb : (b.sum fun k x => i x • v k) = 0 := by
        rw [Finsupp.sum_smul_index (by simp)]
        have := congrArg (i (a k₀)⁻¹ • ·) ha
        simp only [smul_zero, Finsupp.smul_sum] at this
        simpa only [map_mul, mul_smul] using this
      have hfixb (p : Θ) (k : I) : e p (b k) = b k := by
        have h2 : ((b.mapRange (e p) (he0 p)).sum fun k x => i x • v k) = 0 := by
          rw [Finsupp.sum_mapRange_index (by simp), ← map_zero (θ p), ← hb, map_finsuppSum]
          exact Finsupp.sum_congr fun k _ => by rw [hθ, hv]
        have h3 : ((b.mapRange (e p) (he0 p) - b).sum fun k x => i x • v k) = 0 := by
          rw [Finsupp.sum_sub_index (fun k x y => by rw [map_sub, sub_smul]), h2, hb, sub_zero]
        have hsub : (b.mapRange (e p) (he0 p) - b).support ⊂ a.support := by
          refine (Finset.ssubset_iff_of_subset fun k hk => ?_).2
            ⟨k₀, Finsupp.mem_support_iff.2 hk₀, fun hk => ?_⟩
          · rw [← hbs]
            by_contra hkb
            rw [Finsupp.notMem_support_iff] at hkb
            refine Finsupp.mem_support_iff.1 hk ?_
            rw [sub_apply, Finsupp.mapRange_apply, hkb, he0, sub_zero]
          · refine Finsupp.mem_support_iff.1 hk ?_
            rw [sub_apply, Finsupp.mapRange_apply, hb1, he1, sub_self]
        have h4 := ih _ (hn ▸ Finset.card_lt_card hsub) _ rfl h3
        have h5 := DFunLike.congr_fun h4 k
        rwa [sub_apply, Finsupp.mapRange_apply, zero_apply, sub_eq_zero] at h5
      -- the coefficients come from `E₀`
      have hinv0 : Function.invFun κ 0 = 0 := by
        conv_lhs => rw [← map_zero κ]
        exact Function.leftInverse_invFun κ.injective 0
      have hy : b.mapRange (Function.invFun κ) hinv0 = 0 := h _ (by
        rw [Finsupp.sum_mapRange_index (by simp), ← hb]
        exact Finsupp.sum_congr fun k _ => by
          rw [RingHom.comp_apply, Function.invFun_eq (hfix (b k) fun p => hfixb p k)])
      have h6 := congrArg κ (DFunLike.congr_fun hy k₀)
      rw [Finsupp.mapRange_apply, Function.invFun_eq (hfix (b k₀) fun p => hfixb p k₀), hb1,
        zero_apply, map_zero] at h6
      exact one_ne_zero h6
  exact fun a ha => key _ a rfl ha

/-- **Change of the side**, general form. Let `μ : X × Y → Z` be a biadditive map that is balanced
over a division ring. If the values of `μ` on an independent family in `X` are independent for
coefficients in `Y`, then the values of `μ` on an independent family in `Y` are independent for
coefficients in `X`. -/
theorem eq_zero_of_switch {K K' X Y Z : Type*} [DivisionRing K] [DivisionRing K']
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K' Y] [AddCommGroup Z] (τ : K ≃+ K')
    (μ : X →+ Y →+ Z) (hμ : ∀ r x y, μ (r • x) y = μ x (τ r • y))
    (H : ∀ s : Set X, LinearIndependent K (fun x : s => (x : X)) →
      ∀ y : s →₀ Y, (y.sum fun b y => μ b y) = 0 → y = 0) {w : I → Y}
    (hw : LinearIndependent K' w) (x : I →₀ X) (hx : (x.sum fun k x => μ x (w k)) = 0) :
    x = 0 := by
  let b := Module.Basis.ofVectorSpace K X
  let R (k : I) : Module.Basis.ofVectorSpaceIndex K X →₀ Y :=
    (b.repr (x k)).mapRange (fun r => τ r • w k) (by simp)
  have hR (k : I) : ((R k).sum fun b y => μ b y) = μ (x k) (w k) := by
    rw [Finsupp.sum_mapRange_index (by simp)]
    conv_rhs => rw [← b.linearCombination_repr (x k), Finsupp.linearCombination_apply,
      map_finsuppSum, AddMonoidHom.finsuppSum_apply]
    refine Finsupp.sum_congr fun i _ => ?_
    rw [hμ, Module.Basis.ofVectorSpace_apply_self]
  have hy : (∑ k ∈ x.support, R k) = 0 := by
    refine H _ (Module.Basis.ofVectorSpaceIndex.linearIndependent K X) _ ?_
    have h1 : ∀ y : Module.Basis.ofVectorSpaceIndex K X →₀ Y, (y.sum fun b y => μ b y) =
        Finsupp.liftAddHom (fun b : Module.Basis.ofVectorSpaceIndex K X => μ (b : X)) y :=
      fun _ => rfl
    rw [h1, map_sum, ← hx]
    exact Finset.sum_congr rfl fun k _ => hR k
  ext k
  by_contra hk
  refine hk (b.repr.injective (Finsupp.ext fun i => ?_))
  have h2 := DFunLike.congr_fun hy i
  rw [sum_apply, zero_apply] at h2
  have h3 := linearIndependent_iff'.1 hw x.support (fun k => τ (b.repr (x k) i)) h2 k
    (Finsupp.mem_support_iff.2 hk)
  rw [zero_apply, map_zero, zero_apply]
  exact τ.injective (h3.trans (map_zero τ).symm)

/-- **Change of the side.** Let `A` and `C` be division rings over `E` with homomorphisms to `M`
that agree on `E`. If the right independent families over `E` in `A` stay right independent over
`C`, then the left independent families over `E` in `C` stay left independent over `A`. -/
theorem indep_switch {E A C M : Type} [DivisionRing E] [DivisionRing A] [DivisionRing C]
    [DivisionRing M] {a : E →+* A} {c : E →+* C} {i : A →+* M} {j : C →+* M}
    (hij : ∀ e, i (a e) = j (c e))
    (H : ∀ (I : Type) (v : I → A), Indep a.op v → Indep j.op fun k => i (v k))
    {I : Type} {w : I → C} (hw : Indep c w) : Indep i fun k => j (w k) := by
  let _ : Module Eᵐᵒᵖ A := Module.compHom A a.op
  let _ : Module E C := Module.compHom C c
  refine eq_zero_of_switch (opAddEquiv.symm : Eᵐᵒᵖ ≃+ E)
    ((AddMonoidHom.mul.comp i.toAddMonoidHom).compl₂ j.toAddMonoidHom) (fun r x y => ?_)
    (fun s hs y hy => ?_) (indep_iff_linearIndependent.1 hw)
  · change i (x * a r.unop) * j y = i x * j (c r.unop * y)
    rw [map_mul, map_mul, hij, mul_assoc]
  · have h1 := H s _ (indep_iff_linearIndependent.2 hs) (y.mapRange op rfl) (by
      rw [Finsupp.sum_mapRange_index (by simp)]
      exact hy)
    exact Finsupp.ext fun b => op_injective (DFunLike.congr_fun h1 b)

/-- **Change of the side**, the opposite version. -/
theorem indep_switch_op {E A C M : Type} [DivisionRing E] [DivisionRing A] [DivisionRing C]
    [DivisionRing M] {a : E →+* A} {c : E →+* C} {i : A →+* M} {j : C →+* M}
    (hij : ∀ e, i (a e) = j (c e))
    (H : ∀ (I : Type) (v : I → A), Indep a v → Indep j fun k => i (v k))
    {I : Type} {w : I → C} (hw : Indep c.op w) : Indep i.op fun k => j (w k) := fun x hx => by
  let _ : Module E A := Module.compHom A a
  let _ : Module Eᵐᵒᵖ C := Module.compHom C c.op
  have h1 := eq_zero_of_switch (opAddEquiv : E ≃+ Eᵐᵒᵖ)
    ((AddMonoidHom.mul.comp j.toAddMonoidHom).compl₂ i.toAddMonoidHom).flip (fun r x y => ?_)
    (fun s hs y hy => H s _ (indep_iff_linearIndependent.2 hs) y hy)
    (indep_iff_linearIndependent.1 hw) (x.mapRange unop rfl) (by
      rw [Finsupp.sum_mapRange_index (by simp)]
      exact hx)
  · exact Finsupp.ext fun k => unop_injective (DFunLike.congr_fun h1 k)
  · change j y * i (a r * x) = j (y * c r) * i x
    rw [map_mul, map_mul, hij, mul_assoc]

end General

variable {G H : Type} [Group G] [Group H] {F : Frame G}

/-- Independence over the coefficients in the generated division subring and in the ambient division
ring is the same. -/
theorem Frame.indep_genι_iff {I : Type*} {l : I → F.gen} :
    Indep F.genι l ↔ Indep F.ι fun i => (l i : F.L) :=
  ⟨fun h => h.map (ε := F.gen.subtype) (f := F.gen.subtype.toAddMonoidHom)
    Subtype.val_injective fun _ _ => rfl, fun h a ha => h a (by
      have := congrArg F.gen.subtype ha
      rwa [map_finsuppSum, map_zero] at this)⟩

/-- The linear combinations of the elements of the group, as a linear map. -/
noncomputable def Frame.comb (F : Frame G) : (G →₀ F.Q) →+ F.L :=
  Finsupp.liftAddHom fun g => (AddMonoidHom.mulRight (F.γ g)).comp F.ι.toAddMonoidHom

@[simp] theorem Frame.comb_single (F : Frame G) (g : G) (q : F.Q) :
    F.comb (Finsupp.single g q) = F.ι q * F.γ g := Finsupp.liftAddHom_apply_single _ _ _

theorem Frame.isLin_comb (F : Frame G) : (F.coeff.finsupp G).IsLin (F.space F.L) F.comb :=
  SMod.isLin_liftAddHom (fun y r x => by
    change F.ι (r * x) * F.γ y = F.ι r * (F.ι x * F.γ y)
    rw [map_mul, mul_assoc]) fun a y x => by
    change F.ι (F.act a x) * F.γ (a * y) = F.γ a * (F.ι x * F.γ y)
    rw [map_mul, ← mul_assoc, ← mul_assoc, F.conj]

theorem Frame.Faithful.comb_injective (hF : F.Faithful) : Function.Injective F.comb :=
  (injective_iff_map_eq_zero _).2 fun a ha => hF a ha

/-- A linear map on the linear combinations of the elements of the group is a multiplication from
the right. -/
theorem Frame.eq_comb_mul {h : (G →₀ F.Q) →+ F.L}
    (hh : (F.coeff.finsupp G).IsLin (F.space F.L) h) (u : G →₀ F.Q) :
    h u = F.comb u * h (Finsupp.single 1 1) := by
  refine DFunLike.congr_fun (f := h)
    (g := (AddMonoidHom.mulRight (h (Finsupp.single 1 1))).comp F.comb)
    (Finsupp.addHom_ext fun g q => ?_) u
  have h1 := hh.map_g g (Finsupp.single 1 1)
  have h2 := hh.map_q q (Finsupp.single g 1)
  rw [SMod.finsupp_g_single, Frame.coeff_g, map_one, smul_eq_mul, mul_one, Frame.space_g] at h1
  rw [SMod.finsupp_q_single, Frame.coeff_q, mul_one, h1, Frame.space_q] at h2
  rw [h2, AddMonoidHom.comp_apply, Frame.comb_single, AddMonoidHom.mulRight_apply, smul_eq_mul,
    smul_eq_mul, mul_assoc]

/-- The projection of the linear combinations of the elements of the group to a set that is stable
under the image of `φ : H → G` is linear for `H`. -/
theorem Frame.isLin_filter (φ : H →* G) (S : Set G) [DecidablePred (· ∈ S)]
    (hS : ∀ h g, φ h * g ∈ S ↔ g ∈ S) :
    ((F.coeff.finsupp G).res φ).IsLin ((F.coeff.finsupp G).res φ)
      (Finsupp.filterAddHom (· ∈ S)) := by
  constructor
  · intro r u
    ext y
    change (Finsupp.filter (· ∈ S) ((F.coeff.finsupp G).q r u)) y =
      r * Finsupp.filter (· ∈ S) u y
    rw [Finsupp.filter_apply, Finsupp.filter_apply]
    split_ifs
    · rfl
    · rw [mul_zero]
  · intro a u
    ext y
    change (Finsupp.filter (· ∈ S) ((F.coeff.finsupp G).g (φ a) u)) y =
      F.act (φ a) (Finsupp.filter (· ∈ S) u ((φ a)⁻¹ * y))
    rw [Finsupp.filter_apply, Finsupp.filter_apply]
    have h1 : (φ a)⁻¹ * y ∈ S ↔ y ∈ S := by rw [← map_inv]; exact hS _ _
    by_cases hy : y ∈ S
    · rw [ite_eq_left hy, ite_eq_left (h1.2 hy)]
      rfl
    · rw [ite_eq_right hy, ite_eq_right fun h => hy (h1.1 h), map_zero]

/-- **Strong independence.** Let the frame be faithful and the homomorphism `φ : H → G` strong. If
elements of `G` are in different right cosets of the image of `φ`, then their images in `L` are left
independent over the division subring that is generated by the coefficients and `H`. -/
theorem Frame.Strong.indep {φ : H →* G} (hφ : F.Strong φ) (hF : F.Faithful) {I : Type}
    {x : I → G} (hx : ∀ i j, i ≠ j → ∀ h, φ h * x i ≠ x j) :
    Indep (F.res φ).gen.subtype fun i => F.γ (x i) := by
  classical
  intro e he
  ext i₀
  let S : Set G := {g | ∃ h, φ h * x i₀ = g}
  have hS (h : H) (g : G) : φ h * g ∈ S ↔ g ∈ S := by
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨h⁻¹ * k, by rw [map_mul, mul_assoc, hk, map_inv, inv_mul_cancel_left]⟩
    · rintro ⟨k, hk⟩
      exact ⟨h * k, by rw [map_mul, mul_assoc, hk]⟩
  obtain ⟨g, h, hg, hh, hgh⟩ := hφ _ F.L (F.coeff.finsupp G) F.comb hF.comb_injective F.isLin_comb
    (F.comb.comp (Finsupp.filterAddHom (· ∈ S))) ((F.isLin_comb.res φ).comp (F.isLin_filter φ S hS))
  let g' : F.L →+ F.L := g + AddMonoidHom.mulRight (h (Finsupp.single 1 1))
  have hg' (z : (F.res φ).gen) (b : F.L) : g' (z * b) = z * g' b := by
    have h1 := (F.res φ).map_smul_of_mem_gen hg z.2 b
    change g (z * b) + z * b * _ = z * (g b + b * _)
    rw [mul_add, ← mul_assoc]
    exact congrArg (· + _) h1
  have hval (i : I) : g' (F.γ (x i)) = if i = i₀ then F.γ (x i₀) else 0 := by
    have h1 := hgh (Finsupp.single (x i) 1)
    rw [F.eq_comb_mul hh, Frame.comb_single, map_one, one_mul] at h1
    refine h1.symm.trans ?_
    change F.comb (Finsupp.filter (· ∈ S) (Finsupp.single (x i) 1)) = _
    split_ifs with hi
    · subst hi
      rw [Finsupp.filter_single_of_pos _ ⟨1, by rw [map_one, one_mul]⟩, Frame.comb_single, map_one,
        one_mul]
    · rw [Finsupp.filter_single_of_neg _ fun ⟨k, hk⟩ => hx i₀ i (Ne.symm hi) k hk, map_zero]
  have h2 := congrArg g' he
  rw [map_finsuppSum, map_zero] at h2
  have h3 : (e.sum fun i z => (z : F.L) * if i = i₀ then F.γ (x i₀) else 0) = 0 :=
    (Finsupp.sum_congr fun i _ => by rw [← hval, ← hg']; rfl).trans h2
  rw [Finsupp.sum_eq_single i₀ (fun i _ hi => by rw [ite_eq_right hi, mul_zero]) (by simp),
    ite_eq_left rfl] at h3
  exact (mul_eq_zero.1 h3).resolve_right (F.γ_ne_zero _)

end P0038
