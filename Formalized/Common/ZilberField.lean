module

public import Formalized.Common.InterpGroupOver
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.OrderOfElement
import Formalized.Common.SortOverMap
import Mathlib.Algebra.Field.IsField

/-!
# A field from a definable family of endomorphisms of a strongly minimal group

Let `V` be a commutative strongly minimal group that is interpretable in a structure `U`, let `v₀`
be an element of `V` of infinite order, and let `(φ c)` be a definable family of endomorphisms of
`V` such that the set of the elements `φ c v₀` is infinite. Then there is a definable multiplication
on `V` that makes `V` a field with the given addition and with unit element `v₀`, and every element
of this field is a square (`InterpGroup.exists_field_of_endomorphisms`).

This is an easy case of a theorem of B. Zilber on fields in groups of finite Morley rank. The proof:
consider the ring of all endomorphisms of `V` with a definable graph.

* A definable subgroup of `V` is finite or equal to `V`. So a nonzero endomorphism in this ring is
  surjective and has a finite kernel, and it is determined by its value at `v₀`.
* The set `S` of the elements `φ c v₀` is infinite, so its complement is finite. Hence `S` meets
  `v + S` for every `v : V`, and `v = φ c v₀ - φ c' v₀` for some `c`, `c'`. So for every `v` there
  is exactly one endomorphism `ψ v` in the ring with `ψ v v₀ = v`, and it is of the form
  `φ c - φ c'`. The multiplication `v * w = ψ v w` is definable.
* Every nonzero `v` has a right inverse, because `ψ v` is surjective. The endomorphisms
  `w ↦ v * w` and `w ↦ w * v` have the same value at `v₀`, so they are equal, and the multiplication
  is commutative.
* The set of the squares is infinite, because every element has at most two square roots; so all but
  finitely many elements are squares. If `x` is not `0`, then there is `a ≠ 0` such that `a` and
  `x * a` are squares. So `x` is a square.

See B. Zilber, *Groups and rings whose theory is categorical*, Fund. Math. 95 (1977), 173–188, and
B. Poizat, *Stable groups*, Mathematical Surveys and Monographs 87, American Mathematical Society,
2001.
-/

@[expose] public section

open Set Filter

universe u v w w'

namespace FirstOrder.Language

variable {L : Language.{u, v}} {U : Type w} [L.Structure U]

namespace SortOver.IsStronglyMinimal

variable {A : Set U} {V : Type w'} {π : SortOver L A V}

section Group

variable [Group V]

/-- Two definable endomorphisms of a strongly minimal group are equal if they have the same value at
an element of infinite order. -/
theorem monoidHom_eq (hπ : π.IsStronglyMinimal) {v₀ : V} (hv₀ : ¬ IsOfFinOrder v₀) {f g : V →* V}
    (hf : letI := π.plotSpace; L.DefinableOver (univ : Set U) f)
    (hg : letI := π.plotSpace; L.DefinableOver (univ : Set U) g) (h : f v₀ = g v₀) : f = g := by
  let _ := π.plotSpace
  have h₁ : f.eqLocus g = ⊤ := by
    refine hπ.subgroup_eq_top (π.definableOver_eq hf hg) ?_
    refine (Set.infinite_range_of_injective (injective_zpow_iff_not_isOfFinOrder.2 hv₀)).mono ?_
    rintro _ ⟨n, rfl⟩
    exact (f.eqLocus g).zpow_mem h n
  ext x
  exact (h₁ ▸ Subgroup.mem_top x : x ∈ f.eqLocus g)

/-- A definable endomorphism of a strongly minimal group is trivial or surjective. -/
theorem monoidHom_surjective (hπ : π.IsStronglyMinimal) {f : V →* V}
    (hf : letI := π.plotSpace; L.DefinableOver (univ : Set U) f) (h : f ≠ 1) :
    Function.Surjective f := by
  let _ := π.plotSpace
  have _ : Infinite V := hπ.1
  have hker : (f.ker : Set V).Finite := by
    by_contra h₁
    refine h ?_
    rw [← MonoidHom.ker_eq_top_iff]
    exact hπ.subgroup_eq_top (π.definableOver_eq hf (π.definableOver_const 1)) h₁
  rw [← MonoidHom.range_eq_top]
  refine hπ.subgroup_eq_top (π.definableOver_exists (subset_univ A)
    (π.definableOver_eq (hf.comp DefinableOver.snd) DefinableOver.fst)) fun h₁ => ?_
  refine Set.infinite_univ (α := V) (Set.Finite.of_finite_fibers f (h₁.subset ?_) ?_)
  · rintro _ ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  · rintro _ ⟨x, -, rfl⟩
    refine (hker.image (x * ·)).subset fun y hy => ⟨x⁻¹ * y, ?_, by simp⟩
    have : f y = f x := hy.2
    simp [MonoidHom.mem_ker, this]

end Group

variable [CommGroup V]

/-- Let `(φ c)`, `c ∈ C`, be a definable family of endomorphisms of a strongly minimal group, such
that the elements `φ c v₀` form an infinite set, where `v₀` has infinite order. Then for every `a`
there is a definable endomorphism `ψ a` with `ψ a v₀ = a`, and `ψ a b` depends definably on `a` and
`b`. -/
theorem exists_monoidHom (hπ : π.IsStronglyMinimal)
    (hmul : letI := π.plotSpace; L.DefinableOver (univ : Set U) fun p : V × V => p.1 * p.2)
    {m : ℕ} {C : Set (Fin m → U)} {φ : (Fin m → U) → V →* V}
    (hφ : letI := π.plotSpace; L.DefinableOver (univ : Set U)
      fun p : ((Fin m → U) × V) × V => p.1.1 ∈ C ∧ φ p.1.1 p.1.2 = p.2)
    {v₀ : V} (hv₀ : ¬ IsOfFinOrder v₀) (hS : {φ c v₀ | c ∈ C}.Infinite) :
    ∃ ψ : V → V →* V, (∀ a, ψ a v₀ = a) ∧
      (letI := π.plotSpace; ∀ a, L.DefinableOver (univ : Set U) (ψ a)) ∧
      (letI := π.plotSpace; L.DefinableOver (univ : Set U) fun p : V × V => ψ p.1 p.2) := by
  let _ := π.plotSpace
  have _ : Infinite V := hπ.1
  -- the values at `v₀` form a set with a finite complement
  have h₁ : ∀ᶠ v in cofinite, ∃ c ∈ C, φ c v₀ = v := by
    refine (hπ.eventually_or ?_).resolve_right fun h => hS (by simpa using h)
    exact DefinableOver.exists_tuple (hφ.comp (g := fun p : V × (Fin m → U) => ((p.2, v₀), p.1))
      ((DefinableOver.snd.prodMk (π.definableOver_const v₀)).prodMk DefinableOver.fst))
  -- so every element is the quotient of two of the values
  have h₂ : ∀ a, ∃ c ∈ C, ∃ c' ∈ C, φ c v₀ = a * φ c' v₀ := fun a => by
    obtain ⟨_, ⟨c', hc', rfl⟩, c, hc, h⟩ :=
      (h₁.and ((mul_right_injective a).tendsto_cofinite.eventually h₁)).exists
    exact ⟨c, hc, c', hc', h⟩
  choose c hc c' hc' hcc using h₂
  have hdef : ∀ c ∈ C, L.DefinableOver (univ : Set U) (φ c) := fun c hc => by
    refine π.definableOver_of_graph (subset_univ A) ((congrArg (L.DefinableOver _) ?_).mp
      (hφ.comp (g := fun p : V × V => ((c, p.1), p.2)) (((DefinableOver.const_tuple fun i =>
        (L.dcl U).le_closure _ (mem_univ (c i))).prodMk DefinableOver.fst).prodMk
          DefinableOver.snd)))
    ext p
    exact and_iff_right hc
  have hdiv : ∀ c ∈ C, ∀ c' ∈ C, L.DefinableOver (univ : Set U) (φ c / φ c') := by
    intro c hc c' hc'
    refine π.definableOver_of_graph (subset_univ A) ((congrArg (L.DefinableOver _) ?_).mp
      (π.definableOver_eq (f := fun p : V × V => φ c p.1) (g := fun p => p.2 * φ c' p.1)
        ((hdef c hc).comp DefinableOver.fst)
        (hmul.comp (DefinableOver.snd.prodMk ((hdef c' hc').comp DefinableOver.fst)))))
    ext p
    simp [div_eq_iff_eq_mul]
  refine ⟨fun a => φ (c a) / φ (c' a), fun a => by simp [hcc], fun a => hdiv _ (hc a) _ (hc' a), ?_⟩
  refine π.definableOver_of_graph (subset_univ A) ?_
  have h₃ : L.DefinableOver (univ : Set U) fun p : ((V × V) × V) × V =>
      ∃ c₁ c₂ : Fin m → U, ∃ s t : V,
        ((c₁ ∈ C ∧ φ c₁ p.2 = p.1.1.1 * s) ∧ (c₂ ∈ C ∧ φ c₂ p.2 = s)) ∧
          (c₁ ∈ C ∧ φ c₁ p.1.1.2 = p.1.2 * t) ∧ (c₂ ∈ C ∧ φ c₂ p.1.1.2 = t) := by
    refine DefinableOver.exists_tuple (DefinableOver.exists_tuple
      (π.definableOver_exists (subset_univ A) (π.definableOver_exists (subset_univ A)
        ((DefinableOver.and ?_ ?_).and (DefinableOver.and ?_ ?_)))))
    · exact hφ.comp (g := fun x : ((((((V × V) × V) × V) × (Fin m → U)) × (Fin m → U)) × V) × V =>
        ((x.1.1.1.2, x.1.1.1.1.2), x.1.1.1.1.1.1.1 * x.1.2)) (by fun_prop)
    · exact hφ.comp (g := fun x : ((((((V × V) × V) × V) × (Fin m → U)) × (Fin m → U)) × V) × V =>
        ((x.1.1.2, x.1.1.1.1.2), x.1.2)) (by fun_prop)
    · exact hφ.comp (g := fun x : ((((((V × V) × V) × V) × (Fin m → U)) × (Fin m → U)) × V) × V =>
        ((x.1.1.1.2, x.1.1.1.1.1.1.2), x.1.1.1.1.1.2 * x.2)) (by fun_prop)
    · exact hφ.comp (g := fun x : ((((((V × V) × V) × V) × (Fin m → U)) × (Fin m → U)) × V) × V =>
        ((x.1.1.2, x.1.1.1.1.1.1.2), x.2)) (by fun_prop)
  refine (congrArg (L.DefinableOver (univ : Set U)) ?_).mp
    (h₃.comp (DefinableOver.id.prodMk (π.definableOver_const v₀)))
  ext ⟨⟨a, b⟩, d⟩
  constructor
  · rintro ⟨c₁, c₂, s, t, ⟨⟨hc₁, h₁⟩, hc₂, rfl⟩, ⟨-, h₃⟩, -, rfl⟩
    have h₄ : φ (c a) / φ (c' a) = φ c₁ / φ c₂ := by
      refine hπ.monoidHom_eq hv₀ (hdiv _ (hc a) _ (hc' a)) (hdiv _ hc₁ _ hc₂) ?_
      simp only at h₁
      simp [hcc, h₁]
    change (φ (c a) / φ (c' a)) b = d
    simp only at h₃
    simp [h₄, h₃]
  · rintro (h : (φ (c a) / φ (c' a)) b = d)
    exact ⟨c a, c' a, _, _, ⟨⟨hc a, hcc a⟩, hc' a, rfl⟩, ⟨hc a, by simp [← h]⟩, hc' a, rfl⟩

end SortOver.IsStronglyMinimal

/-- Let `V` be a commutative strongly minimal group that is interpretable in `U`, let `(φ c)`,
`c ∈ C`, be a definable family of endomorphisms of `V`, and let `v₀` be an element of infinite order
such that the elements `φ c v₀` form an infinite set. Then `V` is the additive group of a field with
unit element `v₀` whose multiplication is definable and in which every element is a square. -/
theorem InterpGroup.exists_field_of_endomorphisms {V : Type w'} [CommGroup V]
    (D : L.InterpGroup U V) (hD : D.IsStronglyMinimal) {m : ℕ} (C : Set (Fin m → U))
    (φ : (Fin m → U) → V →* V)
    (hφ : (univ : Set U).Definable L {z : Fin m ⊕ (Fin D.n ⊕ Fin D.n) → U |
      z ∘ Sum.inl ∈ C ∧ (z ∘ Sum.inr ∘ Sum.inl ∈ D.carrier ∧ z ∘ Sum.inr ∘ Sum.inr ∈ D.carrier) ∧
        φ (z ∘ Sum.inl) (D.proj (z ∘ Sum.inr ∘ Sum.inl)) = D.proj (z ∘ Sum.inr ∘ Sum.inr)})
    (v₀ : V) (hv₀ : ¬ IsOfFinOrder v₀) (hS : {φ c v₀ | c ∈ C}.Infinite) :
    ∃ (F : Field (Additive V)),
      F.toAddCommGroup = (inferInstance : AddCommGroup (Additive V)) ∧
      F.one = Additive.ofMul v₀ ∧
      (∀ x : Additive V, ∃ y : Additive V, F.mul y y = x) ∧
      (univ : Set U).Definable L {z : (Fin D.n ⊕ Fin D.n) ⊕ Fin D.n → U |
        (z ∘ Sum.inl ∘ Sum.inl ∈ D.carrier ∧ z ∘ Sum.inl ∘ Sum.inr ∈ D.carrier ∧
          z ∘ Sum.inr ∈ D.carrier) ∧
          F.mul (Additive.ofMul (D.proj (z ∘ Sum.inl ∘ Sum.inl)))
            (Additive.ofMul (D.proj (z ∘ Sum.inl ∘ Sum.inr))) =
            Additive.ofMul (D.proj (z ∘ Sum.inr))} := by
  have hD' := D.isOver_univ
  let π := D.toSort hD'
  let _ := π.plotSpace
  have hπ : π.IsStronglyMinimal := (D.isStronglyMinimal_toSort_iff hD').2 hD
  have _ : Infinite V := hπ.1
  have hproj : L.DefinableOver (univ : Set U) π.proj := π.definableOver_proj subset_rfl
  have hmul : L.DefinableOver (univ : Set U) fun p : V × V => p.1 * p.2 := hD'.definableOver_mul
  have hφ' : L.DefinableOver (univ : Set U)
      fun p : ((Fin m → U) × V) × V => p.1.1 ∈ C ∧ φ p.1.1 p.1.2 = p.2 := by
    refine (hD'.definableOver_iff₂ (P := fun c a b => c ∈ C ∧ φ c a = b) subset_rfl).2 ?_
    refine (congrArg (L.DefinableOver (univ : Set U)) ?_).mp
      ((definableOver_iff_definable.2 hφ).comp
        (g := fun x : ((Fin m → U) × (Fin D.n → U)) × (Fin D.n → U) =>
          Sum.elim x.1.1 (Sum.elim x.1.2 x.2)) (by fun_prop))
    ext x
    exact and_left_comm
  obtain ⟨ψ, hψ₀, hψd, hψ⟩ := hπ.exists_monoidHom hmul hφ' hv₀ hS
  -- a definable endomorphism is determined by its value at `v₀`
  have huniq : ∀ (f : V →* V), L.DefinableOver (univ : Set U) f → ψ (f v₀) = f := fun f hf =>
    hπ.monoidHom_eq hv₀ (hψd _) hf (hψ₀ _)
  have hψmul : ∀ a b, ψ (a * b) = ψ a * ψ b := fun a b => by
    simpa [hψ₀] using huniq (ψ a * ψ b) (hmul.comp ((hψd a).prodMk (hψd b)))
  have hψcomp : ∀ a b, ψ (ψ a b) = (ψ a).comp (ψ b) := fun a b => by
    simpa [hψ₀] using huniq ((ψ a).comp (ψ b)) ((hψd a).comp (hψd b))
  have hψone : ψ v₀ = MonoidHom.id V := huniq (MonoidHom.id V) DefinableOver.id
  have hψzero : ψ 1 = 1 := huniq 1 (π.definableOver_const 1)
  have hcomm : ∀ a b, ψ a b = ψ b a := fun a b => by
    refine DFunLike.congr_fun (hπ.monoidHom_eq (g := MonoidHom.mk' (fun b => ψ b a) fun x y => by
      rw [hψmul]; rfl) hv₀ (hψd a) ?_ ?_) b
    · exact hψ.comp (DefinableOver.id.prodMk (π.definableOver_const a))
    · simp [hψ₀, hψone]
  have hinv : ∀ a, a ≠ 1 → ∃ b, ψ a b = v₀ := fun a ha =>
    hπ.monoidHom_surjective (hψd a) (fun h => ha (by rw [← hψ₀ a, h]; rfl)) v₀
  let R : Ring (Additive V) :=
    { (inferInstance : AddCommGroup (Additive V)) with
      mul := fun a b => .ofMul (ψ a.toMul b.toMul)
      one := .ofMul v₀
      left_distrib := fun a b c => congrArg Additive.ofMul (map_mul (ψ a.toMul) b.toMul c.toMul)
      right_distrib := fun a b c =>
        congrArg Additive.ofMul (DFunLike.congr_fun (hψmul a.toMul b.toMul) c.toMul)
      zero_mul := fun a => congrArg Additive.ofMul (DFunLike.congr_fun hψzero a.toMul)
      mul_zero := fun a => congrArg Additive.ofMul (map_one (ψ a.toMul))
      mul_assoc := fun a b c =>
        congrArg Additive.ofMul (DFunLike.congr_fun (hψcomp a.toMul b.toMul) c.toMul)
      one_mul := fun a => congrArg Additive.ofMul (DFunLike.congr_fun hψone a.toMul)
      mul_one := fun a => congrArg Additive.ofMul (hψ₀ a.toMul) }
  let F : Field (Additive V) := IsField.toField
    { exists_pair_ne := exists_pair_ne V
      mul_comm := fun a b => congrArg Additive.ofMul (hcomm a.toMul b.toMul)
      mul_inv_cancel := fun {a} ha => hinv a.toMul ha }
  refine ⟨F, rfl, rfl, ?_, ?_⟩
  · -- almost all elements are squares
    have h₁ : ∀ᶠ a : V in cofinite, ∃ y, ψ y y = a := by
      refine (hπ.eventually_or (π.definableOver_exists subset_rfl (P := fun a y => ψ y y = a)
        (π.definableOver_eq (hψ.comp (DefinableOver.snd.prodMk DefinableOver.snd))
          DefinableOver.fst))).resolve_right fun h =>
            Set.infinite_univ (α := V) (Set.Finite.of_finite_fibers (fun y => ψ y y) ?_ ?_)
      · refine (h : {a | ¬ ¬ ∃ y, ψ y y = a}.Finite).subset ?_
        rintro _ ⟨y, -, rfl⟩
        exact not_not.2 ⟨y, rfl⟩
      · rintro _ ⟨x, -, rfl⟩
        refine (Set.toFinite {x, x⁻¹}).subset fun y hy => ?_
        exact (mul_self_eq_mul_self_iff (R := Additive V)).1 hy.2
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨0, mul_zero (0 : Additive V)⟩
    · -- so there is `a ≠ 0` such that `a` and `x * a` are squares
      have h₂ : ∀ᶠ a : V in cofinite, ∃ y, ψ y y = ψ x.toMul a :=
        (mul_right_injective₀ (M₀ := Additive V) hx).tendsto_cofinite.eventually h₁
      have h₃ : ∀ᶠ a : V in cofinite, a ≠ 1 :=
        (Set.finite_singleton (1 : V)).eventually_cofinite_notMem
      obtain ⟨a, ⟨c, hc⟩, ⟨b, hb⟩, ha⟩ := (h₁.and (h₂.and h₃)).exists
      have hb' : Additive.ofMul b * Additive.ofMul b = x * Additive.ofMul a :=
        congrArg Additive.ofMul hb
      have hc' : Additive.ofMul c * Additive.ofMul c = Additive.ofMul a :=
        congrArg Additive.ofMul hc
      refine ⟨Additive.ofMul b / Additive.ofMul c, ?_⟩
      change Additive.ofMul b / Additive.ofMul c * (Additive.ofMul b / Additive.ofMul c) = x
      rw [div_mul_div_comm, hb', hc']
      exact mul_div_cancel_right₀ x ha
  · have h₁ := hD'.definableOver_mem
    obtain ⟨p, hp, hpD⟩ : ∃ p : (Fin D.n → U) → V, L.DefinableOver (univ : Set U) p ∧
        ∀ u ∈ D.carrier, p u = D.proj u := ⟨π.proj, hproj, fun u hu => toSort_proj hD' hu⟩
    have h₂ : L.DefinableOver (univ : Set U) fun z : (Fin D.n ⊕ Fin D.n) ⊕ Fin D.n → U =>
        (z ∘ Sum.inl ∘ Sum.inl ∈ D.carrier ∧ z ∘ Sum.inl ∘ Sum.inr ∈ D.carrier ∧
          z ∘ Sum.inr ∈ D.carrier) ∧
            ψ (p (z ∘ Sum.inl ∘ Sum.inl)) (p (z ∘ Sum.inl ∘ Sum.inr)) = p (z ∘ Sum.inr) :=
      ((h₁.comp (by fun_prop)).and ((h₁.comp (by fun_prop)).and (h₁.comp (by fun_prop)))).and
        (π.definableOver_eq (hψ.comp ((hp.comp (by fun_prop)).prodMk (hp.comp (by fun_prop))))
          (hp.comp (by fun_prop)))
    refine (congrArg ((univ : Set U).Definable L) ?_).mp (definableOver_iff_definable.1 h₂)
    ext z
    refine and_congr_right fun h => ?_
    rw [hpD _ h.1, hpD _ h.2.1, hpD _ h.2.2]
    rfl

end FirstOrder.Language
