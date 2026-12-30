module

public import Formalized.P0038.Frame.Basic

/-!
# Cocycles, and the extension property

Let `(Q, L)` be a frame for the group `G`, let `X` be a module and `V` a vector space over `L`. A
cocycle is a map `c` from `G` to the additive maps `X → V` that are linear over `Q`, such that
`c (a b) = c a + a · c b`, where `(a · u) x = a (u (a⁻¹ x))`. For an additive map `u : X → V` that
is linear over `Q`, the map `a ↦ a · u - u` is a cocycle, the coboundary of `u`.

* `P0038.Frame.IsCocycle`: cocycles.
* `P0038.Frame.star_iff_cocycle`: the frame has the extension property if and only if every cocycle
  on a module `X` with values in `L` is a coboundary, if the linear maps to `L` separate the points
  of `X`.
* `P0038.Frame.Star.exists_coboundary`: the same for cocycles with values in a vector space.
-/

@[expose] public section

namespace P0038.Frame

variable {G H : Type} [Group G] [Group H] {F : Frame G}

/-- The map `c` from `G` to the additive maps `X → V` is a **cocycle**: its values are linear over
the coefficients, and `c (a b) x = c a x + a (c b (a⁻¹ x))`. -/
structure IsCocycle (F : Frame G) {X V : Type} [AddCommGroup X] [AddCommGroup V] [Module F.L V]
    (A : SMod F.act X) (c : G → X →+ V) : Prop where
  map_q : ∀ a r x, c a (A.q r x) = F.ι r • c a x
  map_mul : ∀ a b x, c (a * b) x = c a x + F.γ a • c b (A.g a⁻¹ x)

/-- The map `c` is the **coboundary** of `u`: the additive map `u` is linear over the coefficients,
and `c a x = a (u (a⁻¹ x)) - u x`. -/
structure IsCoboundary (F : Frame G) {X V : Type} [AddCommGroup X] [AddCommGroup V] [Module F.L V]
    (A : SMod F.act X) (c : G → X →+ V) (u : X →+ V) : Prop where
  map_q : ∀ r x, u (A.q r x) = F.ι r • u x
  eq : ∀ a x, c a x = F.γ a • u (A.g a⁻¹ x) - u x

section

variable {X V : Type} [AddCommGroup X] [AddCommGroup V] [Module F.L V] {A : SMod F.act X}
  {c c' : G → X →+ V} {u : X →+ V}

/-- The coboundary of a map that is linear over the coefficients. -/
def coboundary (F : Frame G) (A : SMod F.act X) [Module F.L V] (u : X →+ V) (a : G) : X →+ V :=
  ((F.space V).g a).comp (u.comp (A.g a⁻¹)) - u

theorem isCoboundary_coboundary (hu : ∀ r x, u (A.q r x) = F.ι r • u x) :
    F.IsCoboundary A (F.coboundary A u) u :=
  ⟨hu, fun _ _ => rfl⟩

/-- The elements of the group act on the coefficients by conjugation. -/
theorem γ_smul_ι_smul (F : Frame G) [Module F.L V] (a : G) (r : F.Q) (v : V) :
    F.γ a • F.ι r • v = F.ι (F.act a r) • F.γ a • v := by
  rw [smul_smul, smul_smul, F.conj]

theorem γ_smul_ι_inv_smul (F : Frame G) [Module F.L V] (a : G) (r : F.Q) (v : V) :
    F.γ a • F.ι (F.act a⁻¹ r) • v = F.ι r • F.γ a • v := by
  have h : F.act a (F.act a⁻¹ r) = r := by
    rw [map_inv]
    exact (F.act a).apply_symm_apply r
  rw [γ_smul_ι_smul, h]

theorem IsCoboundary.isCocycle (h : F.IsCoboundary A c u) : F.IsCocycle A c where
  map_q a r x := by
    rw [h.eq, h.eq, A.comm, h.map_q, h.map_q, F.γ_smul_ι_inv_smul, smul_sub]
  map_mul a b x := by
    rw [h.eq, h.eq, h.eq, mul_inv_rev, A.g_mul_apply, map_mul, mul_smul, smul_sub]
    abel

theorem IsCocycle.add (hc : F.IsCocycle A c) (hc' : F.IsCocycle A c') :
    F.IsCocycle A fun a => c a + c' a where
  map_q a r x := by
    rw [AddMonoidHom.add_apply, AddMonoidHom.add_apply, hc.map_q, hc'.map_q, smul_add]
  map_mul a b x := by
    simp only [AddMonoidHom.add_apply, hc.map_mul a b x, hc'.map_mul a b x, smul_add]
    abel

theorem IsCocycle.sub (hc : F.IsCocycle A c) (hc' : F.IsCocycle A c') :
    F.IsCocycle A fun a => c a - c' a where
  map_q a r x := by
    rw [AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, hc.map_q, hc'.map_q, smul_sub]
  map_mul a b x := by
    simp only [AddMonoidHom.sub_apply, hc.map_mul a b x, hc'.map_mul a b x, smul_sub]
    abel

/-- Restriction of the group. -/
theorem IsCocycle.res (hc : F.IsCocycle A c) (φ : H →* G) :
    (F.res φ).IsCocycle (A.res φ) fun a => c (φ a) where
  map_q a := hc.map_q (φ a)
  map_mul a b x := by
    have h := hc.map_mul (φ a) (φ b) x
    rw [← _root_.map_mul, ← map_inv] at h
    exact h

/-- The restriction of a coboundary is a coboundary. -/
theorem IsCoboundary.res (hc : F.IsCoboundary A c u) (φ : H →* G) :
    (F.res φ).IsCoboundary (A.res φ) (fun a => c (φ a)) u where
  map_q := hc.map_q
  eq a x := by
    have h := hc.eq (φ a) x
    rw [← map_inv] at h
    exact h

/-- The coboundary of a difference. -/
theorem IsCoboundary.sub {u' : X →+ V} (hc : F.IsCoboundary A c u)
    (hc' : F.IsCoboundary A c' u') : F.IsCoboundary A (fun a => c a - c' a) (u - u') where
  map_q r x := by
    rw [AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, hc.map_q, hc'.map_q, smul_sub]
  eq a x := by
    simp only [AddMonoidHom.sub_apply, hc.eq, hc'.eq, smul_sub]
    abel

theorem IsCocycle.map_one (hc : F.IsCocycle A c) : c 1 = 0 := by
  ext x
  have h := hc.map_mul 1 1 x
  rw [mul_one, _root_.map_one, one_smul, inv_one, A.g_one_apply] at h
  exact left_eq_add.1 h

/-- The zero set of a cocycle is a subgroup. -/
def IsCocycle.zeros (hc : F.IsCocycle A c) : Subgroup G where
  carrier := {a | c a = 0}
  mul_mem' {a b} (ha : c a = 0) (hb : c b = 0) := by
    ext x
    rw [hc.map_mul, ha, hb, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, smul_zero, add_zero]
  one_mem' := hc.map_one
  inv_mem' {a} (ha : c a = 0) := by
    ext x
    have h := hc.map_mul a a⁻¹ (A.g a x)
    rw [mul_inv_cancel, hc.map_one, ha, AddMonoidHom.zero_apply, zero_add, A.g_inv_apply] at h
    exact (smul_eq_zero.1 h.symm).resolve_left (F.γ_ne_zero a)

@[simp] theorem IsCocycle.mem_zeros (hc : F.IsCocycle A c) {a : G} : a ∈ hc.zeros ↔ c a = 0 :=
  Iff.rfl

/-- If the coboundary of `u` vanishes on the image of `φ : H → G`, then `u` is linear for `H`. -/
theorem IsCoboundary.isLin (h : F.IsCoboundary A c u) {φ : H →* G} (h0 : ∀ a, c (φ a) = 0) :
    (A.res φ).IsLin ((F.res φ).space V) u where
  map_q := h.map_q
  map_g a x := by
    have h1 := h.eq (φ a) (A.g (φ a) x)
    rw [h0, AddMonoidHom.zero_apply, A.g_inv_apply] at h1
    exact (sub_eq_zero.1 h1.symm).symm

/-- The coboundary of a map that is linear for `H` vanishes on the image of `φ : H → G`. -/
theorem IsCoboundary.eq_zero (h : F.IsCoboundary A c u) {φ : H →* G}
    (hu : (A.res φ).IsLin ((F.res φ).space V) u) (a : H) : c (φ a) = 0 := by
  ext x
  have h1 := hu.map_g a (A.g (φ a)⁻¹ x)
  rw [SMod.res_g, MonoidHom.comp_apply, A.g_apply_inv] at h1
  rw [h.eq, h1]
  exact sub_self _

/-- The extension of the module `X` by the vector space `V` that belongs to a cocycle: the group
acts on `V × X` by `a (v, x) = (a v + c a (a x), a x)`. -/
def IsCocycle.extension (hc : F.IsCocycle A c) : SMod F.act (V × X) where
  q :=
    { toFun := fun r => AddMonoidHom.prodMap ((F.space V).q r) (A.q r)
      map_one' := AddMonoidHom.ext fun x => Prod.ext
        (DFunLike.congr_fun (_root_.map_one (F.space V).q) x.1)
        (DFunLike.congr_fun (_root_.map_one A.q) x.2)
      map_mul' := fun r s => AddMonoidHom.ext fun x => Prod.ext
        (DFunLike.congr_fun (_root_.map_mul (F.space V).q r s) x.1)
        (DFunLike.congr_fun (_root_.map_mul A.q r s) x.2)
      map_zero' := AddMonoidHom.ext fun x => Prod.ext
        (DFunLike.congr_fun (_root_.map_zero (F.space V).q) x.1)
        (DFunLike.congr_fun (_root_.map_zero A.q) x.2)
      map_add' := fun r s => AddMonoidHom.ext fun x => Prod.ext
        (DFunLike.congr_fun (_root_.map_add (F.space V).q r s) x.1)
        (DFunLike.congr_fun (_root_.map_add A.q r s) x.2) }
  g :=
    { toFun := fun a => AddMonoidHom.mk' (fun x : V × X =>
        (F.γ a • x.1 + c a (A.g a x.2), A.g a x.2)) fun x y => by
          refine Prod.ext ?_ (_root_.map_add (A.g a) x.2 y.2)
          change F.γ a • (x.1 + y.1) + c a (A.g a (x.2 + y.2)) =
            F.γ a • x.1 + c a (A.g a x.2) + (F.γ a • y.1 + c a (A.g a y.2))
          rw [_root_.map_add, _root_.map_add, smul_add]
          abel
      map_one' := AddMonoidHom.ext fun x => by
        refine Prod.ext ?_ (A.g_one_apply x.2)
        change F.γ 1 • x.1 + c 1 (A.g 1 x.2) = x.1
        rw [_root_.map_one, one_smul, hc.map_one, AddMonoidHom.zero_apply, add_zero]
      map_mul' := fun a b => AddMonoidHom.ext fun x => by
        refine Prod.ext ?_ (A.g_mul_apply a b x.2)
        change F.γ (a * b) • x.1 + c (a * b) (A.g (a * b) x.2) =
          F.γ a • (F.γ b • x.1 + c b (A.g b x.2)) + c a (A.g a (A.g b x.2))
        rw [hc.map_mul, A.g_mul_apply, A.g_inv_apply, _root_.map_mul, mul_smul, smul_add]
        abel }
  comm a r x := by
    refine Prod.ext ?_ (A.comm a r x.2)
    change F.γ a • F.ι r • x.1 + c a (A.g a (A.q r x.2)) =
      F.ι (F.act a r) • (F.γ a • x.1 + c a (A.g a x.2))
    rw [A.comm, hc.map_q, F.γ_smul_ι_smul, smul_add]

@[simp] theorem IsCocycle.extension_q (hc : F.IsCocycle A c) (r : F.Q) (x : V × X) :
    hc.extension.q r x = (F.ι r • x.1, A.q r x.2) := rfl

@[simp] theorem IsCocycle.extension_g (hc : F.IsCocycle A c) (a : G) (x : V × X) :
    hc.extension.g a x = (F.γ a • x.1 + c a (A.g a x.2), A.g a x.2) := rfl

end

/-- In a frame with the extension property every cocycle on a module `X` with values in a vector
space over `L` is a coboundary, if the linear maps to `L` separate the points of `X`. -/
theorem Star.exists_coboundary (hF : F.Star) {X V : Type} [AddCommGroup X] [AddCommGroup V]
    [Module F.L V] {A : SMod F.act X} (hA : F.TF A) {c : G → X →+ V} (hc : F.IsCocycle A c) :
    ∃ u, F.IsCoboundary A c u := by
  have hj : (F.space V).IsLin hc.extension (AddMonoidHom.inl V X) :=
    ⟨fun r v => Prod.ext rfl (map_zero (A.q r)).symm, fun a v => Prod.ext (by
      change F.γ a • v = F.γ a • v + c a (A.g a 0)
      rw [map_zero, map_zero, add_zero]) (map_zero (A.g a)).symm⟩
  have hsnd : hc.extension.IsLin A (AddMonoidHom.snd V X) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hTF : F.TFQuot hc.extension (AddMonoidHom.inl V X) := fun x hx => by
    obtain ⟨f, hf, hfx⟩ := hA x.2 fun h => hx ⟨x.1, Prod.ext rfl h.symm⟩
    exact ⟨f.comp (AddMonoidHom.snd V X), hf.comp hsnd, fun v => map_zero f, hfx⟩
  obtain ⟨r, hr, hrv⟩ := hF.exists_extend (V := V) (fun _ _ h => congrArg Prod.fst h) hj hTF
    (SMod.IsLin.id (F.space V))
  refine ⟨r.comp (AddMonoidHom.inr V X), fun s x => ?_, fun a x => ?_⟩
  · have h1 := hr.map_q s (0, x)
    rw [IsCocycle.extension_q, smul_zero] at h1
    exact h1
  · have h1 := hr.map_g a (0, A.g a⁻¹ x)
    rw [IsCocycle.extension_g, smul_zero, zero_add, A.g_apply_inv] at h1
    have h2 : r (c a x, x) = c a x + r (0, x) :=
      (congrArg r (Prod.ext (add_zero _).symm (zero_add _).symm)).trans
        ((map_add r (c a x, 0) (0, x)).trans (congrArg (· + r (0, x)) (hrv (c a x))))
    exact eq_sub_of_add_eq (h2.symm.trans h1)

/-- A frame has the extension property if and only if the cocycles with values in `L` on all modules
whose points are separated by the linear maps to `L` are coboundaries. -/
theorem star_iff_cocycle : F.Star ↔ ∀ (X : Type) [AddCommGroup X] (A : SMod F.act X), F.TF A →
    ∀ c : G → X →+ F.L, F.IsCocycle A c → ∃ u, F.IsCoboundary A c u := by
  refine ⟨fun hF X _ A hA c hc => hF.exists_coboundary hA hc, fun h P M _ _ A B j hj hjl hTF f hf =>
    ?_⟩
  obtain ⟨f₀, hf₀, hfj⟩ := exists_extend_of_injective A.q B.q (F.space F.L).q hj hjl.map_q
    (f := f) hf.map_q
  have hb := F.isCoboundary_coboundary (A := B) hf₀
  -- the coboundary of `f₀` vanishes on the submodule
  have h0 (a : G) (p : P) : F.coboundary B f₀ a (j p) = 0 := by
    rw [hb.eq, ← hjl.map_g, hfj, hfj, hf.map_g, F.space_g, smul_smul, ← map_mul, mul_inv_cancel,
      map_one, one_smul, sub_self]
  let c (a : G) : M ⧸ j.range →+ F.L :=
    QuotientAddGroup.lift j.range (F.coboundary B f₀ a) (by rintro _ ⟨p, rfl⟩; exact h0 a p)
  have hc : F.IsCocycle (B.quot hjl) c :=
    ⟨fun a r x => QuotientAddGroup.induction_on x fun x => hb.isCocycle.map_q a r x,
      fun a b x => QuotientAddGroup.induction_on x fun x => hb.isCocycle.map_mul a b x⟩
  obtain ⟨u, hu⟩ := h _ (B.quot hjl) ((tf_quot_iff hjl).2 hTF) c hc
  have hu' : F.IsCoboundary B (F.coboundary B f₀) (u.comp (QuotientAddGroup.mk' j.range)) :=
    ⟨fun r x => hu.map_q r x, fun a x => hu.eq a x⟩
  refine ⟨f₀ - u.comp (QuotientAddGroup.mk' j.range),
    (hb.sub hu').isLin (φ := MonoidHom.id G) fun a => sub_self _, fun p => ?_⟩
  have h1 : (QuotientAddGroup.mk' j.range) (j p) = 0 :=
    (QuotientAddGroup.eq_zero_iff (j p)).2 ⟨p, rfl⟩
  rw [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, h1, map_zero, sub_zero, hfj]

/-- For the trivial group every frame has the extension property. -/
theorem star_of_subsingleton [Subsingleton G] (F : Frame G) : F.Star := by
  intro P M _ _ A B j hj hjl _ f hf
  obtain ⟨f', hf', hfj⟩ := exists_extend_of_injective A.q B.q (F.space F.L).q hj hjl.map_q
    (f := f) hf.map_q
  refine ⟨f', ⟨hf', fun a x => ?_⟩, hfj⟩
  rw [Subsingleton.elim a 1, B.g_one_apply, SMod.g_one_apply]

end P0038.Frame
