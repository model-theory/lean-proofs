module

public import Formalized.P0038.Frame.Fixed
public import Formalized.P0038.Frame.Induced

/-!
# Good frames

* `P0038.Reach.trans`, `P0038.Frame.Good.of_reach`, `P0038.Frame.TowerStrong.of_reach`: the notions
  pass to all frames that can be reached.
* `P0038.Reach.exists_equiv`: if a frame can be reached from `F'` and `F` is equivalent to `F'`,
  then an equivalent frame can be reached from `F`.
* `P0038.Frame.Equiv.good_iff`, `P0038.Frame.Equiv.towerStrong_iff`: the notions agree for
  equivalent frames.
* `P0038.Frame.good_of_class`, `P0038.Frame.towerStrong_of_class`: a class of faithful frames with
  the extension property in which every frame has a step for every bimodule consists of good frames.
* `P0038.Frame.Good.tf_finsupp`: for a good frame and a `G`-set `T` the linear maps to `L` separate
  the finitely supported functions on `T` with values in `L`.
* `P0038.Frame.Good.star_res`, `P0038.Frame.Good.reach_res`: restriction of good frames to
  subgroups.
* `P0038.Frame.TowerStrong.comp`: transitivity of tower-strong homomorphisms.
-/

@[expose] public section

namespace P0038

open MulOpposite

variable {G H K : Type} [Group G] [Group H] [Group K] {F F' F'' : Frame G}

theorem Reach.trans (h : Reach F F') (h' : Reach F' F'') : Reach F F'' := by
  induction h' with
  | refl => exact h
  | tail _ N s ih => exact ih.tail N s

/-- A frame that can be reached from a frame with the extension property has it, too. -/
theorem Reach.star (h : Reach F F') (hF : F.Star) : F'.Star := by
  cases h with
  | refl => exact hF
  | tail _ N s => exact s.star

namespace Frame

theorem Good.of_reach (hF : F.Good) (h : Reach F F') : F'.Good where
  star := h.star hF.star
  faithful h' := hF.faithful (h.trans h')
  exists_step h' := hF.exists_step (h.trans h')

theorem TowerStrong.of_reach {φ : H →* G} (hφ : F.TowerStrong φ) (h : Reach F F') :
    F'.TowerStrong φ := fun _ h' => hφ _ (h.trans h')

end Frame

/-- A step for a bimodule is a step for every isomorphic bimodule. -/
noncomputable def Step.ofBimodEquiv {N N' : Bimod F.act} (s : Step F F' N) (m : N'.N ≃+ N.N)
    (h₁ : ∀ (q : F.Q) n, m (q • n) = q • m n) (h₂ : ∀ (q : F.Q) n, m (op q • n) = op q • m n)
    (h₃ : ∀ g n, m (N'.g g n) = N.g g (m n)) : Step F F' N' where
  κ := s.κ
  t := s.t.comp (m : N'.N →+ N.N)
  ε := s.ε
  star := s.star
  isTensorField := s.isTensorField.comp (RingEquiv.refl F.Q) m h₁ h₂
  κ_act := s.κ_act
  t_act g n := (congrArg s.t (h₃ g n)).trans (s.t_act g (m n))
  ε_ι := s.ε_ι
  ε_γ := s.ε_γ

/-- Let `E` be an equivalence from `F` to `F'`. A step of `F` for the bimodule with the transported
actions is a step of `F'` for the original bimodule. -/
theorem Step.nonempty_of_equiv (E : F.Equiv F') (N : Bimod F'.act)
    (s : Step F F'' (N.comap (E.e : F.Q →+* F'.Q) E.e_act).pow) : Nonempty (Step F' F'' N.pow) := by
  refine ⟨(s.ofEquivBase E.symm).ofBimodEquiv (N' := N.pow) (AddEquiv.refl N.pow.N)
    (fun q n => ?_) (fun q n => ?_) fun _ _ => rfl⟩
  · refine Finsupp.ext fun k => ?_
    change q • n k = E.e (E.e.symm q) • n k
    rw [E.e.apply_symm_apply]
  · refine Finsupp.ext fun k => ?_
    change op q • n k = op (E.e (E.e.symm q)) • n k
    rw [E.e.apply_symm_apply]

/-- If `F` is equivalent to `F'` and `F''` can be reached from `F'`, then a frame that is equivalent
to `F''` can be reached from `F`. -/
theorem Reach.exists_equiv (E : F.Equiv F') (h : Reach F' F'') :
    ∃ F₀ : Frame G, Reach F F₀ ∧ Nonempty (F₀.Equiv F'') := by
  induction h with
  | refl => exact ⟨F, .refl, ⟨E⟩⟩
  | tail _ N s ih =>
    obtain ⟨F₀, h₀, ⟨E₀⟩⟩ := ih
    exact ⟨_, h₀.tail (N.comap (E₀.e : F₀.Q →+* _) E₀.e_act) (s.ofEquivBase E₀), ⟨.refl _⟩⟩

namespace Frame

/-- Every frame that can be reached from a frame in a class with steps is equivalent to a frame in
the class. -/
theorem exists_equiv_of_class (C : Frame G → Prop)
    (h₃ : ∀ F, C F → ∀ N : Bimod F.act, ∃ F', C F' ∧ Nonempty (Step F F' N.pow)) (hF : C F)
    (h : Reach F F') : ∃ F₁, C F₁ ∧ Nonempty (F₁.Equiv F') := by
  induction h with
  | refl => exact ⟨F, hF, ⟨.refl F⟩⟩
  | tail _ N s ih =>
    obtain ⟨F₁, hF₁, ⟨E⟩⟩ := ih
    obtain ⟨F₂, hF₂, ⟨s₂⟩⟩ := h₃ F₁ hF₁ (N.comap (E.e : F₁.Q →+* _) E.e_act)
    obtain ⟨E', -⟩ := s₂.exists_equiv (s.ofEquivBase E)
    exact ⟨F₂, hF₂, ⟨E'⟩⟩

/-- **Classes of frames.** Let `C` be a class of faithful frames with the extension property such
that every frame of the class has for every bimodule a step for the finitely supported sequences
that belongs to the class. Then all frames in the class are good. -/
theorem good_of_class (C : Frame G → Prop) (h₁ : ∀ F, C F → F.Faithful) (h₂ : ∀ F, C F → F.Star)
    (h₃ : ∀ F, C F → ∀ N : Bimod F.act, ∃ F', C F' ∧ Nonempty (Step F F' N.pow)) (hF : C F) :
    F.Good where
  star := h₂ F hF
  faithful h := by
    obtain ⟨F₁, hF₁, ⟨E⟩⟩ := exists_equiv_of_class C h₃ hF h
    exact E.faithful_iff.1 (h₁ F₁ hF₁)
  exists_step h N := by
    obtain ⟨F₁, hF₁, ⟨E⟩⟩ := exists_equiv_of_class C h₃ hF h
    obtain ⟨F₂, -, ⟨s⟩⟩ := h₃ F₁ hF₁ (N.comap (E.e : F₁.Q →+* _) E.e_act)
    exact ⟨F₂, Step.nonempty_of_equiv E N s⟩

/-- If a homomorphism is strong in all frames of a class as in `P0038.Frame.good_of_class`, then it
is tower-strong in all of them. -/
theorem towerStrong_of_class (C : Frame G → Prop)
    (h₃ : ∀ F, C F → ∀ N : Bimod F.act, ∃ F', C F' ∧ Nonempty (Step F F' N.pow)) {φ : H →* G}
    (h₄ : ∀ F, C F → F.Strong φ) (hF : C F) : F.TowerStrong φ := fun _ h => by
  obtain ⟨F₁, hF₁, ⟨E⟩⟩ := exists_equiv_of_class C h₃ hF h
  exact (E.strong_iff φ).1 (h₄ F₁ hF₁)

theorem Equiv.good_of (E : F.Equiv F') (hF : F.Good) : F'.Good where
  star := E.star_iff.1 hF.star
  faithful h := by
    obtain ⟨F₀, h₀, ⟨E₀⟩⟩ := h.exists_equiv E
    exact E₀.faithful_iff.1 (hF.faithful h₀)
  exists_step h N := by
    obtain ⟨F₀, h₀, ⟨E₀⟩⟩ := h.exists_equiv E
    obtain ⟨F₂, ⟨s⟩⟩ := hF.exists_step h₀ (N.comap (E₀.e : F₀.Q →+* _) E₀.e_act)
    exact ⟨F₂, Step.nonempty_of_equiv E₀ N s⟩

theorem Equiv.good_iff (E : F.Equiv F') : F.Good ↔ F'.Good := ⟨E.good_of, E.symm.good_of⟩

theorem Equiv.towerStrong_of (E : F.Equiv F') {φ : H →* G} (hF : F.TowerStrong φ) :
    F'.TowerStrong φ := fun _ h => by
  obtain ⟨F₀, h₀, ⟨E₀⟩⟩ := h.exists_equiv E
  exact (E₀.strong_iff φ).1 (hF F₀ h₀)

theorem Equiv.towerStrong_iff (E : F.Equiv F') (φ : H →* G) :
    F.TowerStrong φ ↔ F'.TowerStrong φ := ⟨E.towerStrong_of, E.symm.towerStrong_of⟩

/-- The property to be tower-strong depends only on the image of the homomorphism. -/
theorem TowerStrong.of_range_eq {φ : H →* G} {φ' : K →* G} (hφ : F.TowerStrong φ)
    (h : φ.range = φ'.range) : F.TowerStrong φ' := fun _ h' => (hφ _ h').of_range_eq h

theorem towerStrong_of_surjective {φ : H →* G} (hφ : Function.Surjective φ) :
    F.TowerStrong φ := fun _ _ => strong_of_surjective hφ

theorem towerStrong_one : F.TowerStrong (1 : H →* G) := fun _ _ => strong_one

/-- The bimodule of the finitely supported functions on a `G`-set with values in the coefficients of
a frame. -/
noncomputable def finsuppBimod (F : Frame G) (T : Type) [MulAction G T] : Bimod F.act where
  N := T →₀ F.Q
  g := (F.coeff.finsupp T).g
  g_smul := (F.coeff.finsupp T).comm
  g_op_smul a r n := Finsupp.ext fun y => map_mul (F.act a) (n (a⁻¹ • y)) r

/-- For a good frame and a `G`-set `T` the linear maps to `L` separate the points of the module of
the finitely supported functions on `T` with values in `L`. -/
theorem Good.tf_finsupp (hF : F.Good) (T : Type) [MulAction G T] :
    F.TF ((F.space F.L).finsupp T) := by
  intro u hu
  obtain ⟨y₀, hy₀⟩ := Finsupp.ne_iff.1 hu
  obtain ⟨l, hl, hl1⟩ := exists_left_functional F.gen.subtype hy₀
  obtain ⟨F', ⟨s⟩⟩ := hF.exists_step .refl (F.finsuppBimod T)
  let _ : Module F.gen F'.L := Module.compHom F'.L s.ε
  -- the symbols of the points of `T`
  let δ (y : T) (q : F.Q) : (F.finsuppBimod T).pow.N := Finsupp.single 0 (Finsupp.single y q)
  have hδl (y : T) (q : F.Q) : δ y q = q • δ y 1 := by
    change Finsupp.single 0 (Finsupp.single y q) = q • Finsupp.single 0 (Finsupp.single y (1 : F.Q))
    rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hδr (y : T) (q : F.Q) : δ y q = op q • δ y 1 := by
    change Finsupp.single 0 (Finsupp.single y q) =
      op q • Finsupp.single 0 (Finsupp.single y (1 : F.Q))
    rw [Finsupp.smul_single, Finsupp.smul_single, op_smul_eq_mul, one_mul]
  have hδg (g : G) (y : T) : (F.finsuppBimod T).pow.g g (δ y 1) = δ (g • y) 1 := by
    refine (Finsupp.mapRange_single (hf := map_zero ((F.finsuppBimod T).g g))).trans ?_
    refine congrArg (Finsupp.single 0) ((SMod.finsupp_g_single g y (1 : F.Q)).trans ?_)
    rw [coeff_g, map_one]
  let Θ : (T →₀ F.gen) →+ F'.L := Finsupp.liftAddHom fun y =>
    (AddMonoidHom.mulLeft (F'.ι (s.t (δ y 1)))).comp s.ε.toAddMonoidHom
  have hΘ : ((F.toGen.space F.gen).finsupp T).IsLin (F.toGen.space F'.L) Θ := by
    refine SMod.isLin_liftAddHom (fun y r x => ?_) fun a y x => ?_
    · change F'.ι (s.t (δ y 1)) * s.ε (F.genι r * x) =
        s.ε (F.genι r) * (F'.ι (s.t (δ y 1)) * s.ε x)
      rw [map_mul, ← mul_assoc, ← mul_assoc, ← s.ι_t_smul, ← s.ι_t_op_smul, ← hδl, ← hδr]
    · change F'.ι (s.t (δ (a • y) 1)) * s.ε (F.genγ a * x) =
        s.ε (F.genγ a) * (F'.ι (s.t (δ y 1)) * s.ε x)
      rw [map_mul, ← mul_assoc, ← mul_assoc, ← hδg, s.ι_t_g_mul]
  -- the symbols are right independent
  have hind : Indep s.κ.op fun y => s.t (δ y 1) := fun a ha => by
    let τ : (T →₀ F.Q) →+ F'.Q := s.t.comp (Finsupp.singleAddHom 0)
    have h1 : τ (a.mapRange unop rfl) = 0 := by
      rw [← ha]
      conv_lhs => rw [← Finsupp.sum_single (a.mapRange unop rfl)]
      rw [map_finsuppSum, Finsupp.sum_mapRange_index (fun y => by simp)]
      refine Finsupp.sum_congr fun y _ => ?_
      refine (congrArg s.t (hδr y (a y).unop)).trans ?_
      exact s.isTensorField.symb_op_smul _ _
    have h2 : a.mapRange unop rfl = (0 : T →₀ F.Q) := Finsupp.single_eq_zero.1
      (s.isTensorField.injective (h1.trans (map_zero s.t).symm))
    exact Finsupp.ext fun y => unop_injective (DFunLike.congr_fun h2 y)
  have hne : Θ (u.mapRange l (map_zero l)) ≠ 0 := fun h => by
    have h1 := s.indep_coeff_op hind ((u.mapRange l (map_zero l)).mapRange op rfl) (by
      rw [Finsupp.sum_mapRange_index (fun y => by simp)]
      exact h)
    have h2 := congrArg unop (DFunLike.congr_fun h1 y₀)
    exact one_ne_zero (hl1.symm.trans h2)
  obtain ⟨l', hl', hl1'⟩ := exists_left_functional s.ε hne
  have hlin : (F.space F.L).IsLin (F.toGen.space F.gen) l :=
    ⟨fun r x => hl (F.genι r) x, fun a x => hl (F.genγ a) x⟩
  have hlin' : (F.toGen.space F'.L).IsLin (F.toGen.space F.gen) l' :=
    ⟨fun r x => hl' (F.genι r) x, fun a x => hl' (F.genγ a) x⟩
  exact ⟨_, F.isLin_subtype.comp (hlin'.comp (hΘ.comp (hlin.finsupp T))),
    fun h => one_ne_zero (hl1'.symm.trans (Subtype.ext h))⟩

/-- The restriction of a good frame to a subgroup has the extension property. -/
theorem Good.star_res (hF : F.Good) {φ : H →* G} (hφ : Function.Injective φ) :
    (F.res φ).Star := hF.star.res hφ (hF.tf_finsupp _)

/-- If a frame can be reached from a good frame, then its restriction to a subgroup can be reached
from the restriction of the good frame. -/
theorem Good.reach_res (hF : F.Good) (h : Reach F F') {φ : H →* G} (hφ : Function.Injective φ) :
    Reach (F.res φ) (F'.res φ) := by
  induction h with
  | refl => exact .refl
  | tail h N s ih =>
    exact ih.tail (N.res φ) (s.res φ ((hF.of_reach (h.tail N s)).star_res hφ))

/-- **Transitivity.** The composition of tower-strong homomorphisms is tower-strong. -/
theorem TowerStrong.comp (hF : F.Good) {ψ : K →* G} {φ : H →* K} (hψi : Function.Injective ψ)
    (hψ : F.TowerStrong ψ) (hφ : (F.res ψ).TowerStrong φ) : F.TowerStrong (ψ.comp φ) :=
  fun _ h => (hψ _ h).comp (hφ _ (hF.reach_res h hψi))

end Frame

end P0038
