module

public import Formalized.P0095.Structures

/-!
# P0095: minimal rings

Let `R` be an associative ring, which need not be commutative and need not have an identity, with
additional structure (`P0095.DefinesRing`). If `R` is minimal, that is, if `R` is infinite and all
definable subsets of `R` are finite or cofinite, then all products in `R` are zero, or `R` is an
algebraically closed field (`P0095.mul_eq_zero_or_isAlgClosed`). The first case does occur, for
example if `(R, +)` is a minimal abelian group and all products are zero. See also K.-P. Podewski,
*Minimale Ringe*, Math.-Phys. Semesterber. 22 (1975), 193–197.

The proof has the following steps.

* A definable subgroup of `(R, +)` is finite or equal to `R`. So for a definable endomorphism `f`
  of this group, either `f = 0`, or `f` is surjective and has a finite kernel
  (`P0095.eq_zero_or_surjective`).
* This holds for the multiplication with an element `a` from the left and from the right. If not all
  products are zero, then it follows that `R` has an identity, and that every element other than `0`
  has an inverse (`P0095.exists_identity`, `P0095.exists_inverse`).
* So `R` is a division ring. Its multiplicative group is commutative by a theorem of J. Reineke,
  *Minimale Gruppen*, Z. Math. Logik Grundlagen Math. 21 (1975), 357–359: every minimal group is
  abelian (`P0095.mul_comm_of_isMinimal`). We use the statement that an infinite group is abelian if
  all centralizers of elements and all conjugacy classes are finite or cofinite
  (`P0095.mul_comm_of_finite_or_finite`).
* Hence `R` is a minimal field, and it is algebraically closed by the theorem for fields with
  additional structure.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Filter Set

universe u v w

namespace P0095

/-! ### Subgroups with a finite complement -/

/-- A subgroup of an infinite group is the whole group if its complement is finite. -/
@[to_additive /-- A subgroup of an infinite additive group is the whole group if its complement is
finite. -/]
theorem subgroup_eq_top_of_finite_compl {G : Type*} [Group G] [Infinite G] {H : Subgroup G}
    (hH : ((H : Set G)ᶜ).Finite) : H = ⊤ := by
  refine (Subgroup.eq_top_iff' H).2 fun g => by_contra fun hg => ?_
  have hinf : (H : Set G).Infinite := by simpa using hH.infinite_compl
  -- The coset `g H` is infinite, and it does not meet `H`.
  refine hinf ((hH.preimage (mul_right_injective g).injOn).subset fun x hx hgx => hg ?_)
  exact (H.mul_mem_cancel_right hx).1 hgx

/-! ### Minimal groups are abelian -/

/-- Let `G` be an infinite group. If the centralizer of every element and the conjugacy class of
every element are finite or cofinite, then `G` is commutative. -/
theorem mul_comm_of_finite_or_finite {G : Type*} [Group G] [Infinite G]
    (hcent : ∀ g : G, {x | x * g = g * x}.Finite ∨ {x | ¬x * g = g * x}.Finite)
    (hconj : ∀ g : G, {x | ∃ c, c * g = x * c}.Finite ∨ {x | ¬∃ c, c * g = x * c}.Finite)
    (a b : G) : a * b = b * a := by
  by_contra hab
  have ha : a ∉ Subgroup.center G := fun h => hab (Subgroup.mem_center_iff.1 h b).symm
  -- The centralizer of an element that is not central is finite.
  have hfin (g : G) (hg : g ∉ Subgroup.center G) : {x | x * g = g * x}.Finite := by
    refine (hcent g).resolve_right fun hc => hg (Subgroup.mem_center_iff.2 fun x => ?_)
    have htop : Subgroup.centralizer {g} = ⊤ := subgroup_eq_top_of_finite_compl <|
      hc.subset fun x hx hxg => hx (Subgroup.mem_centralizer_singleton_iff.2 hxg)
    exact Subgroup.mem_centralizer_singleton_iff.1 (htop ▸ Subgroup.mem_top x)
  -- So its conjugacy class is infinite, and hence it is cofinite.
  have hclass (g : G) (hg : g ∉ Subgroup.center G) : {x | ¬∃ c, c * g = x * c}.Finite := by
    refine (hconj g).resolve_left fun hc => Set.infinite_univ (α := G) ?_
    have hpre := hc.preimage' (f := fun c => c * g * c⁻¹) fun x _ => ?_
    · exact hpre.subset fun c _ => ⟨c, by simp⟩
    · rcases ((fun c => c * g * c⁻¹) ⁻¹' {x}).eq_empty_or_nonempty with he | ⟨c₀, hc₀⟩
      · exact he ▸ Set.finite_empty
      · refine ((hfin g hg).preimage (mul_right_injective c₀⁻¹).injOn).subset fun c hcx => ?_
        have h : c * g * c⁻¹ = c₀ * g * c₀⁻¹ := (show _ = x from hcx).trans hc₀.symm
        simpa [mul_assoc] using congrArg (fun y => c₀⁻¹ * y * c) h
  -- Two cofinite sets meet. So all elements that are not central are conjugate.
  have hall (g g' : G) (hg : g ∉ Subgroup.center G) (hg' : g' ∉ Subgroup.center G) :
      ∃ c, c * g = g' * c := by
    obtain ⟨x, hx⟩ := ((hclass g hg).union (hclass g' hg')).exists_notMem
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hx
    obtain ⟨⟨c, hc⟩, c', hc'⟩ := hx
    have h : g' * c'⁻¹ = c'⁻¹ * x := by
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← hc', inv_mul_cancel_left]
    exact ⟨c'⁻¹ * c, by rw [mul_assoc, hc, ← mul_assoc, ← h, mul_assoc]⟩
  have hsquare (g g' : G) (hg : g ∉ Subgroup.center G) (hg' : g' ∉ Subgroup.center G)
      (h : g * g ∈ Subgroup.center G) : g' * g' ∈ Subgroup.center G := by
    obtain ⟨c, hc⟩ := hall g' g hg' hg
    have h' : g' * g' = c⁻¹ * (g * g) * c := by
      rw [eq_inv_mul_iff_mul_eq.2 hc]
      group
    rwa [h', Subgroup.mem_center_iff.1 h c⁻¹, inv_mul_cancel_right]
  by_cases hsq : a * a ∈ Subgroup.center G
  · -- Then all squares are central, and so all commutators are central. Hence the conjugacy class
    -- of `a` is contained in a coset of the center, which is finite.
    have hsq' (x : G) : x * x ∈ Subgroup.center G := by
      by_cases hx : x ∈ Subgroup.center G
      · exact mul_mem hx hx
      · exact hsquare a x ha hx hsq
    have hcenter : ((Subgroup.center G : Subgroup G) : Set G).Finite :=
      (hfin a ha).subset fun x hx => (Subgroup.mem_center_iff.1 hx a).symm
    refine (hclass a ha).infinite_compl ((hcenter.image (· * a)).subset fun x hx => ?_)
    obtain ⟨c, hc⟩ := not_not.1 hx
    refine ⟨x * a⁻¹, ?_, by simp⟩
    have h : x * a⁻¹ = c * a * (c * a) * (c * c)⁻¹ * (a * a)⁻¹ := by
      rw [mul_assoc (c * a) (c * a), Subgroup.mem_center_iff.1 (inv_mem (hsq' c)) (c * a),
        eq_mul_inv_of_mul_eq hc.symm]
      group
    rw [SetLike.mem_coe, h]
    exact mul_mem (mul_mem (hsq' _) (inv_mem (hsq' _))) (inv_mem hsq)
  · -- The elements `a` and `a⁻¹` are conjugate.
    obtain ⟨c, hc⟩ := hall a a⁻¹ ha (fun h => ha (inv_mem_iff.1 h))
    have hca : ¬c * a = a * c := fun h => hsq <| by
      have h' : a = a⁻¹ := mul_right_cancel (h.symm.trans hc)
      rw [mul_eq_one_iff_eq_inv.2 h']
      exact one_mem _
    -- So `c` does not commute with `a`, but `c * c` does. On the other hand, `c` and `c * c` are
    -- conjugate, and so their finite centralizers have the same number of elements.
    have hcca : c * c * a = a * (c * c) := by
      have h : a * c = c * a⁻¹ := by rw [eq_mul_inv_iff_mul_eq, mul_assoc, hc, mul_inv_cancel_left]
      rw [mul_assoc, hc, ← mul_assoc, ← h, mul_assoc]
    have hcZ : c ∉ Subgroup.center G := fun h => hca (Subgroup.mem_center_iff.1 h a).symm
    have hccZ : c * c ∉ Subgroup.center G := fun h => hsq (hsquare c a hcZ ha h)
    obtain ⟨d, hd⟩ := hall c (c * c) hcZ hccZ
    have h₁ : {x | x * c = c * x}.ncard < {x | x * (c * c) = c * c * x}.ncard := by
      refine Set.ncard_lt_ncard ⟨fun x hx => ?_, fun h => hca (h hcca.symm).symm⟩ (hfin _ hccZ)
      have hx : x * c = c * x := hx
      change x * (c * c) = c * c * x
      rw [← mul_assoc, hx, mul_assoc, hx, mul_assoc]
    have h₂ : {x | x * (c * c) = c * c * x}.ncard ≤ {x | x * c = c * x}.ncard := by
      refine Set.ncard_le_ncard_of_injOn (fun x => d⁻¹ * x * d) (fun x hx => ?_)
        (fun x _ y _ hxy => by simpa using hxy) (hfin c hcZ)
      have hx : x * (c * c) = c * c * x := hx
      have h : c * d⁻¹ = d⁻¹ * (c * c) := by
        rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← hd, inv_mul_cancel_left]
      change d⁻¹ * x * d * c = c * (d⁻¹ * x * d)
      rw [mul_assoc _ d, hd, ← mul_assoc, mul_assoc d⁻¹ x, hx, ← mul_assoc, ← mul_assoc,
        ← mul_assoc, ← mul_assoc, h, ← mul_assoc]
    exact absurd h₁ h₂.not_gt

/-- **Reineke's theorem.** Every minimal group is abelian. Here the universe of the structure is a
group `G`, and the graph of the multiplication of `G` is definable in the structure with
parameters. -/
theorem mul_comm_of_isMinimal (G : Type w) [Group G] (L : Language.{u, v}) [L.Structure G]
    (hmul : (univ : Set G).Definable L {v : Fin 3 → G | v 0 * v 1 = v 2}) (h : L.IsMinimal G)
    (a b : G) : a * b = b * a := by
  have := h.infinite
  refine mul_comm_of_finite_or_finite (fun g => h.finite_or_finite ?_)
    (fun g => h.finite_or_finite ?_) a b
  · exact .eq (definableMap_op hmul .id (.const g)) (definableMap_op hmul (.const g) .id)
  · exact .exists_elem (.eq (definableMap_op hmul .snd (.const g)) (definableMap_op hmul .fst .snd))

/-! ### Minimal division rings are commutative -/

/-- Every minimal division ring is commutative. -/
theorem mul_comm_of_isMinimal_divisionRing (D : Type w) [DivisionRing D] (L : Language.{u, v})
    [L.Structure D] [DefinesRing L D] (h : L.IsMinimal D) (a b : D) : a * b = b * a := by
  have := h.infinite
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hne : Infinite {x : D // x ≠ 0} := (Set.finite_singleton (0 : D)).infinite_compl.to_subtype
  have hunits : Infinite Dˣ := unitsEquivNeZero.infinite_iff.2 hne
  -- A set of units is finite or cofinite if it is the trace of a definable set.
  have hpre {p : D → Prop} {q : Dˣ → Prop} (hp : L.DefinableMap D p) (hpq : ∀ x : Dˣ, q x ↔ p x) :
      {x | q x}.Finite ∨ {x | ¬q x}.Finite := by
    simp only [hpq]
    exact (h.finite_or_finite hp).imp (fun hf => hf.preimage Units.val_injective.injOn)
      fun hf => hf.preimage Units.val_injective.injOn
  have key := mul_comm_of_finite_or_finite (G := Dˣ)
    (fun g => hpre (p := fun x => x * g = g * x) (by fun_prop) fun x => by simp [Units.ext_iff])
    (fun g => hpre (p := fun x => ∃ c, c ≠ 0 ∧ c * g = x * c) (by fun_prop) fun x => ?_)
    (Units.mk0 a ha) (Units.mk0 b hb)
  · simpa [Units.ext_iff] using key
  · exact ⟨fun ⟨c, hc⟩ => ⟨c, c.ne_zero, by simpa [Units.ext_iff] using hc⟩,
      fun ⟨c, hc, hcx⟩ => ⟨Units.mk0 c hc, by simpa [Units.ext_iff] using hcx⟩⟩

/-! ### Minimal rings -/

section NonUnital

variable {L : Language.{u, v}} {R : Type w} [NonUnitalRing R] [L.Structure R] [DefinesRing L R]

omit [DefinesRing L R] in
/-- Let `f` be a definable endomorphism of the additive group of a minimal ring. Then `f` is zero,
or `f` is surjective and has a finite kernel. -/
theorem eq_zero_or_surjective (h : L.IsMinimal R) {f : R →+ R} (hf : L.DefinableMap R f) :
    (∀ x, f x = 0) ∨ (Function.Surjective f ∧ {x | f x = 0}.Finite) := by
  have := h.infinite
  by_cases hker : {x | f x = 0}.Finite
  · -- The fibres of `f` are translates of the kernel, and so the image of `f` is infinite.
    refine Or.inr ⟨AddMonoidHom.range_eq_top.1 (addSubgroup_eq_top_of_finite_compl ?_), hker⟩
    refine (h.finite_or_finite (p := fun y => ∃ x, f x = y) (by fun_prop)).resolve_left fun hr => ?_
    have hpre := hr.preimage' (f := f) fun y _ => ?_
    · exact Set.infinite_univ (hpre.subset fun x _ => ⟨x, rfl⟩)
    · rcases (f ⁻¹' {y}).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
      · exact he ▸ Set.finite_empty
      · refine (hker.preimage (sub_left_injective (b := x₀)).injOn).subset fun x hx => ?_
        change f (x - x₀) = 0
        rw [map_sub, sub_eq_zero]
        exact (show f x = y from hx).trans hx₀.symm
  · -- The kernel is infinite, and so it is the whole ring.
    have htop : f.ker = ⊤ := addSubgroup_eq_top_of_finite_compl
      ((h.finite_or_finite (p := fun x => f x = 0) (by fun_prop)).resolve_left hker)
    exact Or.inl fun x => f.mem_ker.1 (htop ▸ AddSubgroup.mem_top x)

/-- If not all products in a minimal ring are zero, then the ring has an identity. -/
theorem exists_identity (h : L.IsMinimal R) (hR : ∃ a b : R, a * b ≠ 0) :
    ∃ e : R, ∀ r, e * r = r ∧ r * e = r := by
  obtain ⟨a, b, hab⟩ := hR
  -- An element `e` with `a * e = a` is a left identity. Otherwise every element of `R` has the form
  -- `e * r - r`, and the product of `a` with such an element is zero.
  obtain ⟨e, he⟩ := ((eq_zero_or_surjective h (f := AddMonoidHom.mulLeft a)
    (by simp only [AddMonoidHom.coe_mulLeft]; fun_prop)).resolve_left fun h₀ => hab (h₀ b)).1 a
  have he : a * e = a := he
  have hleft (r : R) : e * r = r := by
    refine sub_eq_zero.1 ((eq_zero_or_surjective h
      (f := AddMonoidHom.mulLeft e - AddMonoidHom.id R) (by
        change L.DefinableMap R fun r => e * r - r
        fun_prop)).resolve_right (fun h₀ => hab ?_) r)
    obtain ⟨r, hr⟩ := h₀.1 b
    have hr : e * r - r = b := hr
    rw [← hr, mul_sub, ← mul_assoc, he, sub_self]
  -- In the same way, an element `e'` with `e' * b = b` is a right identity.
  obtain ⟨e', he'⟩ := ((eq_zero_or_surjective h (f := AddMonoidHom.mulRight b)
    (by simp only [AddMonoidHom.coe_mulRight]; fun_prop)).resolve_left fun h₀ => hab (h₀ a)).1 b
  have he' : e' * b = b := he'
  have hright (r : R) : r * e' = r := by
    refine sub_eq_zero.1 ((eq_zero_or_surjective h
      (f := AddMonoidHom.mulRight e' - AddMonoidHom.id R) (by
        change L.DefinableMap R fun r => r * e' - r
        fun_prop)).resolve_right (fun h₀ => hab ?_) r)
    obtain ⟨r, hr⟩ := h₀.1 a
    have hr : r * e' - r = a := hr
    rw [← hr, sub_mul, mul_assoc, he', sub_self]
  have hee' : e = e' := (hright e).symm.trans (hleft e')
  exact ⟨e, fun r => ⟨hleft r, hee' ▸ hright r⟩⟩

/-- Let `R` be a minimal ring with the identity `e`. Then every element of `R` other than `0` has an
inverse. -/
theorem exists_inverse (h : L.IsMinimal R) {e : R} (he : ∀ r, e * r = r ∧ r * e = r) {a : R}
    (ha : a ≠ 0) : ∃ b, a * b = e ∧ b * a = e := by
  have hsurj {a : R} (ha : a ≠ 0) : ∃ b, a * b = e :=
    ((eq_zero_or_surjective h (f := AddMonoidHom.mulLeft a)
      (by simp only [AddMonoidHom.coe_mulLeft]; fun_prop)).resolve_left
        fun h₀ => ha ((he a).2.symm.trans (h₀ e))).1 e
  obtain ⟨b, hab⟩ := hsurj ha
  have hb : b ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hab
    exact ha (by rw [← (he a).2, ← hab, mul_zero])
  obtain ⟨c, hbc⟩ := hsurj hb
  have hac : a = c := by rw [← (he a).2, ← hbc, ← mul_assoc, hab, (he c).1]
  exact ⟨b, hab, hac ▸ hbc⟩

end NonUnital

/-- **Minimal rings.** Let `R` be an associative ring that is also a structure for a language `L` in
which the addition and the multiplication of `R` are definable with parameters. The ring `R` need
not be commutative, and it need not have an identity. If `R` is minimal, that is, if `R` is infinite
and every subset of `R` that is definable in the structure with parameters is finite or cofinite,
then all products in `R` are zero, or `R` is an algebraically closed field. The second case says
that there is a field structure on the set `R` that has the given addition and multiplication, and
that this field is algebraically closed. -/
theorem mul_eq_zero_or_isAlgClosed (R : Type w) [inst : NonUnitalRing R] (L : Language.{u, v})
    [L.Structure R] [DefinesRing L R] (h : L.IsMinimal R) :
    (∀ x y : R, x * y = 0) ∨
      ∃ F : Field R, F.toRing.toNonUnitalRing = inst ∧ IsAlgClosed R := by
  classical
  refine or_iff_not_imp_left.2 fun hR => ?_
  push Not at hR
  obtain ⟨e, he⟩ := exists_identity h hR
  have hinv (a : R) : ∃ b, a ≠ 0 → a * b = e := by
    by_cases ha : a = 0
    · exact ⟨0, fun h => absurd ha h⟩
    · exact (exists_inverse h he ha).imp fun b hb _ => hb.1
  choose i hi using hinv
  have he₀ : e ≠ 0 := by
    rintro rfl
    obtain ⟨a, b, hab⟩ := hR
    exact hab (by rw [← (he a).2, mul_zero, zero_mul])
  let D : DivisionRing R :=
    { inst with
      one := e
      one_mul := fun r => (he r).1
      mul_one := fun r => (he r).2
      inv := fun a => if a = 0 then 0 else i a
      exists_pair_ne := ⟨e, 0, he₀⟩
      mul_inv_cancel := fun a ha => by
        change a * (if a = 0 then 0 else i a) = e
        rw [ite_eq_right ha, hi a ha]
      inv_zero := ite_eq_left rfl
      nnqsmul := _
      nnqsmul_def := fun _ _ => rfl
      qsmul := _
      qsmul_def := fun _ _ => rfl }
  have hD : DefinesRing L R := ‹DefinesRing L R›
  let F : Field R := { D with mul_comm := mul_comm_of_isMinimal_divisionRing R L h }
  exact ⟨F, rfl, isAlgClosed_of_isMinimal_of_definesRing R L h⟩

end P0095
