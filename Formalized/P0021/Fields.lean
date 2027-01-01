module

public import Formalized.P0021.Germs
public import Formalized.P0021.Planes
import Formalized.Common.EncardUnion

/-!
# Fields that are definable in a power of `K/O`

Let `K` be an algebraically closed field with a nontrivial valuation. No infinite field is definable
in a power of the quotient `K/O` or of the value group (`P0021.finite_of_field_embedding`).

Suppose that `F` is such a field, and consider the lines `y = m * x + c` in the plane `F × F`. A
line has only a bounded number of isolated points, for the topology of the power of `K/O`. So there
is a point `P` of the plane such that `P` is not isolated on infinitely many lines through `P`. Two
of these lines have only the point `P` in common, so their germs at `P` are different. But the germ
depends only on a point of a power of the residue field. So an infinite set of slopes is covered by
the residue field, which is impossible.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u

namespace P0021

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K]

/-- **There is no infinite definable field.** Let `S` be the quotient `K/O` or the value group. A
field that is a sort of `K` and has a definable embedding into a power of `S` is finite. -/
theorem finite_of_field_embedding {S F : Type*} [PlotSpace valLang K S] [IsSort valLang K S]
    [GermSort K S] [Field F] [PlotSpace valLang K F] [IsSort valLang K F]
    (hadd : Def[K] fun p : F × F => p.1 + p.2) (hmul : Def[K] fun p : F × F => p.1 * p.2)
    {ι : Type} [Finite ι] {e : F → ι → S} (he : Function.Injective e) (hedef : Def[K] e) :
    Finite F := by
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  obtain ⟨β, X, h⟩ := exists_isLarge (K := K) (M := F) (P := fun _ => True) (A := univ)
    (.const_prop True) infinite_univ trivial
  -- the lines in the plane, as subsets of a power of `S`
  let pt (P : F × F) : ι ⊕ ι → S := Sum.elim (e P.1) (e P.2)
  have hpt : Def[K] pt := by
    refine .pi ?_
    rintro (i | i)
    · change Def[K] fun P : F × F => e P.1 i
      fun_prop
    · change Def[K] fun P : F × F => e P.2 i
      fun_prop
  have hptinj : Function.Injective pt := fun P P' h => Prod.ext
    (he (funext fun i => congrFun h (.inl i))) (he (funext fun i => congrFun h (.inr i)))
  let W (l : F × F) : Set (ι ⊕ ι → S) := {w | ∃ a, pt (a, l.1 * a + l.2) = w}
  have hline : Def[K] fun q : (F × F) × F => q.1.1 * q.2 + q.1.2 :=
    hadd.comp (g := fun q : (F × F) × F => (q.1.1 * q.2, q.1.2)) (.prodMk
      (hmul.comp (g := fun q : (F × F) × F => (q.1.1, q.2)) (by fun_prop)) (by fun_prop))
  have hW : Def[K] W := by
    refine .ofPred (.exists_sort (.eq_sort (hpt.comp (g := fun q : ((F × F) × (ι ⊕ ι → S)) × F =>
      (q.2, q.1.1.1 * q.2 + q.1.1.2)) (.prodMk .snd ?_)) (by fun_prop)))
    exact hline.comp (g := fun q : ((F × F) × (ι ⊕ ι → S)) × F => (q.1.1, q.2)) (by fun_prop)
  obtain ⟨N, hN⟩ := GermSort.exists_encard_isol_le hW
  have hsub : Def[K] fun p : F × F => p.1 - p.2 := by
    refine .of_graph_sort ((congrArg _ (funext fun q => propext ?_)).mp (DefinableOver.eq_sort
      (hadd.comp (g := fun q : (F × F) × F => (q.2, q.1.2)) (by fun_prop))
      (g := fun q => q.1.1) (by fun_prop)))
    exact eq_sub_iff_add_eq.symm.trans eq_comm
  -- the line with the slope `m` through the point `P`
  let ℓ (m : F) (P : F × F) : F × F := (m, P.2 - m * P.1)
  have hℓ : Def[K] fun q : F × (F × F) => ℓ q.1 q.2 :=
    .prodMk .fst (hsub.comp (g := fun q : F × (F × F) => (q.2.2, q.1 * q.2.1)) (.prodMk
      (by fun_prop) (hmul.comp (g := fun q : F × (F × F) => (q.1, q.2.1)) (by fun_prop))))
  have hmem (m : F) (P : F × F) : pt P ∈ W (ℓ m P) := ⟨P.1, congrArg pt (Prod.ext rfl (by
    simp [ℓ]))⟩
  -- the slopes of the lines on which the point is not isolated
  let T (P : F × F) : Set F := {m | pt P ∉ GermSort.isol (K := K) (W (ℓ m P))}
  have hT : Def[K] T := by
    refine .ofPred (.not (.mem (GermSort.def_isol (hW.comp (g := fun q : (F × F) × F =>
      ℓ q.2 q.1) (hℓ.comp (g := fun q : (F × F) × F => (q.2, q.1)) (by fun_prop))))
        (hpt.comp .fst)))
  have h₁ (n : ℕ) : ∃ P, ¬ (T P).encard ≤ n := by
    by_contra! hcon
    let m : Fin (n + 1) → F := fun i => Infinite.natEmbedding F i
    have hm : Function.Injective m := fun i j hij =>
      Fin.ext ((Infinite.natEmbedding F).injective hij)
    let S₀ (i : Fin (n + 1)) : Set (F × F) := {P | pt P ∈ GermSort.isol (K := K) (W (ℓ (m i) P))}
    have hS₀ : (univ : Set (F × F)) ⊆ ⋃ i, S₀ i := by
      intro P _
      by_contra hP
      simp only [mem_iUnion, not_exists] at hP
      have h₂ : range m ⊆ T P := by
        rintro _ ⟨i, rfl⟩
        exact hP i
      have h₃ := (encard_le_encard h₂).trans (hcon P)
      rw [← image_univ, hm.encard_image, encard_univ] at h₃
      simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h₃
      exact absurd h₃ (by exact_mod_cast Nat.not_succ_le_self n)
    have h₂ : HasPattern K (univ : Set (F × F)) (β + 1) :=
      ((h.hasPattern.prod h.hasPattern).mono (Nat.add_le_add_left h.one_le β)).mono_set
        (subset_univ _)
    obtain ⟨i, hi⟩ := exists_hasPattern_of_iUnion (h₂.mono_set hS₀)
    have hℓi : Def[K] fun P : F × F => ℓ (m i) P :=
      hℓ.comp (g := fun P : F × F => (m i, P)) (by fun_prop)
    refine h.not_hasPattern univ (.const_prop True) trivial (hi.of_relation
      (G := {q | (ℓ (m i) q.1).2 = q.2 ∧ q.1 ∈ S₀ i}) (N₀ := N) (.and ?_ ?_) (fun c => ?_)
      fun P hP => ⟨(ℓ (m i) P).2, mem_univ _, rfl, hP⟩)
    · exact .eq_sort (.comp .snd (hℓi.comp .fst)) .snd
    · exact (DefinableOver.mem (GermSort.def_isol (hW.comp hℓi)) hpt).comp .fst
    · rw [← hptinj.encard_image]
      refine (encard_le_encard ?_).trans (hN (m i, c))
      rintro _ ⟨P, ⟨hP, hP'⟩, rfl⟩
      have h₃ : ℓ (m i) P = (m i, c) := Prod.ext rfl hP
      exact h₃ ▸ hP'
  -- the germs of the lines are described by points of a power of the residue field
  obtain ⟨l, τ, hτ, hτ'⟩ := IsSort.exists_param valLang K (F × F)
  obtain ⟨r, z, hz, hgerm⟩ := GermSort.exists_germ (K := K) (hW.comp hτ')
  let Z (c : (F × F) × (ι ⊕ ι → K)) (ζ : Fin r → k K) : Set F :=
    {m | ((fun i => GermSort.param (c.2 i)) = pt c.1 ∧ m ∈ T c.1) ∧
      ∃ s, τ s = ℓ m c.1 ∧ z c.2 s = ζ}
  have hZ : Def[K] fun p : ((F × F) × (ι ⊕ ι → K)) × (Fin r → k K) => Z p.1 p.2 := by
    have hparam := GermSort.def_param (K := K) (S := S)
    refine .ofPred (.and (.and (.eq_sort (by fun_prop) (hpt.comp (by fun_prop)))
      (.mem (hT.comp (by fun_prop)) .snd)) (.exists_sort (.and (.eq_sort (hτ'.comp .snd)
        (hℓ.comp (g := fun q : ((((F × F) × (ι ⊕ ι → K)) × (Fin r → k K)) × F) × (Fin l → K) =>
          (q.1.2, q.1.1.1.1)) (by fun_prop))) (.eq_sort
        (hz.comp (g := fun q : ((((F × F) × (ι ⊕ ι → K)) × (Fin r → k K)) × F) × (Fin l → K) =>
          (q.1.1.1.2, q.2)) (by fun_prop)) (by fun_prop)))))
  have hZN (c : (F × F) × (ι ⊕ ι → K)) (ζ : Fin r → k K) : (Z c ζ).encard ≤ (1 : ℕ) := by
    rw [Nat.cast_one, encard_le_one_iff]
    rintro m m' ⟨⟨hP, hm⟩, s, hs, hzs⟩ ⟨⟨-, -⟩, s', hs', hzs'⟩
    by_contra hne
    -- two lines with the same germ would have infinitely many common points
    obtain ⟨ρ, hρ, h₂⟩ := hgerm c.2 s s' (hzs.trans hzs'.symm)
    refine GermSort.infinite_near_of_notMem_isol (hmem m c.1) hm hρ
      ((finite_singleton (pt c.1)).subset ?_)
    rintro w ⟨hw, hw'⟩
    have h₃ : w ∈ W (τ s') := (h₂ w fun i => by
      have h₄ : GermSort.param (c.2 i) = pt c.1 i := congrFun hP i
      rw [h₄]
      exact hw' i).1 (by rw [hs]; exact hw)
    rw [hs'] at h₃
    obtain ⟨a, rfl⟩ := hw
    obtain ⟨a', ha'⟩ := h₃
    obtain ⟨rfl, h₅⟩ := Prod.ext_iff.1 (hptinj ha')
    simp only [ℓ] at h₅
    have h₆ : (m' - m) * (a' - c.1.1) = 0 := by linear_combination h₅
    rcases mul_eq_zero.1 h₆ with h₇ | h₇
    · exact (hne (sub_eq_zero.1 h₇).symm).elim
    · refine congrArg pt (Prod.ext (sub_eq_zero.1 h₇) ?_)
      simp only [ℓ, sub_eq_zero.1 h₇]
      ring
  -- so an infinite set of slopes is covered by the residue field
  obtain ⟨N₄, hN₄⟩ := exists_encard_iUnion_le hZ hZN
  obtain ⟨P, hP⟩ := h₁ N₄
  choose a ha using fun i => GermSort.param_surjective (K := K) (pt P i)
  have hTP : (⋃ ζ, Z (P, a) ζ) = T P := by
    ext m
    simp only [mem_iUnion]
    constructor
    · rintro ⟨ζ, h, -⟩
      exact h.2
    · intro hm
      obtain ⟨s, hs⟩ := hτ (ℓ m P)
      exact ⟨z a s, ⟨funext ha, hm⟩, s, hs, rfl⟩
  have hTinf : (T P).Infinite := fun hfin => by
    have h₂ := hN₄ (P, a)
    rw [hTP] at h₂
    exact hP (h₂ hfin)
  have hTcov : Cov K (T P) :=
    ⟨r, _, Z (P, a), hZ.comp (g := fun ζ => ((P, a), ζ)) (by fun_prop), hZN _, hTP.ge⟩
  have hTdef : DefSet[K] (T P) := hT.isDefinableSetOver (by fun_prop)
  refine hTinf (Finite.of_finite_image (f := e) ?_ he.injOn)
  refine (Finite.pi' fun i => GermSort.finite_of_cov (K := K) (A := (fun m => e m i) '' T P) ?_
    (hTcov.image (by fun_prop))).subset ?_
  · change Def[K] fun b => ∃ m, m ∈ T P ∧ e m i = b
    fun_prop (disch := assumption)
  · rintro _ ⟨m, hm, rfl⟩ i
    exact ⟨m, hm, rfl⟩

/-- **No infinite field is definable in a power of `K/O`.** Here the field `F` is given by an
injective map to `(K/O) ^ n` such that the graphs of the addition and the multiplication are
definable. -/
theorem finite_of_field_quotient {F : Type*} [Field F] {n : ℕ} (e : F → Fin n → D K)
    (he : Function.Injective e)
    (hadd : Def[K] fun z : Fin 3 × Fin n → K => ∃ x y : F, (∀ i, mkD (z (0, i)) = e x i) ∧
      (∀ i, mkD (z (1, i)) = e y i) ∧ ∀ i, mkD (z (2, i)) = e (x + y) i)
    (hmul : Def[K] fun z : Fin 3 × Fin n → K => ∃ x y : F, (∀ i, mkD (z (0, i)) = e x i) ∧
      (∀ i, mkD (z (1, i)) = e y i) ∧ ∀ i, mkD (z (2, i)) = e (x * y) i) : Finite F := by
  -- the graph of an operation, as a relation between points of `(K/O) ^ n`
  have key {f : F → F → F} (hf : Def[K] fun z : Fin 3 × Fin n → K => ∃ x y : F,
      (∀ i, mkD (z (0, i)) = e x i) ∧ (∀ i, mkD (z (1, i)) = e y i) ∧
        ∀ i, mkD (z (2, i)) = e (f x y) i) :
      Def[K] fun p : (Fin n → D K) × (Fin n → D K) × (Fin n → D K) =>
        ∃ x y, p.1 = e x ∧ p.2.1 = e y ∧ p.2.2 = e (f x y) := by
    have h₂ : Def[K] fun p : (Fin n → D K) × (Fin n → D K) × (Fin n → D K) =>
        ∃ z : Fin 3 × Fin n → K, (∃ x y : F, (∀ i, mkD (z (0, i)) = e x i) ∧
          (∀ i, mkD (z (1, i)) = e y i) ∧ ∀ i, mkD (z (2, i)) = e (f x y) i) ∧
        ((∀ i, mkD (z (0, i)) = p.1 i) ∧ (∀ i, mkD (z (1, i)) = p.2.1 i) ∧
          ∀ i, mkD (z (2, i)) = p.2.2 i) :=
      .exists_tuple (.and (hf.comp .snd) (by fun_prop))
    refine (congrArg Def[K] (funext fun p => propext ⟨?_, ?_⟩)).mp h₂
    · rintro ⟨z, ⟨x, y, hx, hy, hxy⟩, h₃, h₄, h₅⟩
      exact ⟨x, y, funext fun i => (h₃ i).symm.trans (hx i),
        funext fun i => (h₄ i).symm.trans (hy i), funext fun i => (h₅ i).symm.trans (hxy i)⟩
    · rintro ⟨x, y, hx, hy, hxy⟩
      choose z hz using fun q : Fin 3 × Fin n =>
        mkD_surjective (K := K) ((![p.1, p.2.1, p.2.2] : Fin 3 → Fin n → D K) q.1 q.2)
      refine ⟨z, ⟨x, y, fun i => (hz (0, i)).trans (congrFun hx i),
        fun i => (hz (1, i)).trans (congrFun hy i),
        fun i => (hz (2, i)).trans (congrFun hxy i)⟩, fun i => hz (0, i), fun i => hz (1, i),
        fun i => hz (2, i)⟩
  -- so `F` is a sort of `K` with definable operations
  have hr : DefSet[K] (range e) := by
    refine (congrArg Def[K] (funext fun d => propext ?_)).mp (?_ : Def[K] fun d : Fin n → D K =>
      ∃ d₁ d₂ : Fin n → D K, ∃ x y, d = e x ∧ d₁ = e y ∧ d₂ = e (x + y))
    · constructor
      · rintro ⟨-, -, x, -, rfl, -, -⟩
        exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨e 0, e (x + 0), x, 0, rfl, rfl, rfl⟩
    · exact .exists_sort (.exists_sort ((key hadd).comp
        (g := fun q : ((Fin n → D K) × (Fin n → D K)) × (Fin n → D K) => (q.1.1, q.1.2, q.2))
          (by fun_prop)))
  let : PlotSpace valLang K F := PlotSpace.comap e
  have : IsSort valLang K F := IsSort.isSort_comap he hr
  have hedef : Def[K] e := IsSort.definableOver_comap e
  have hop {f : F → F → F} (hf : Def[K] fun p : (Fin n → D K) × (Fin n → D K) × (Fin n → D K) =>
      ∃ x y, p.1 = e x ∧ p.2.1 = e y ∧ p.2.2 = e (f x y)) : Def[K] fun p : F × F => f p.1 p.2 := by
    refine .of_graph_sort ((congrArg Def[K] (funext fun q => propext ?_)).mp (hf.comp
      (g := fun q : (F × F) × F => (e q.1.1, e q.1.2, e q.2)) (by fun_prop)))
    constructor
    · rintro ⟨x, y, hx, hy, hxy⟩
      rw [he hx, he hy, he hxy]
    · intro h
      exact ⟨q.1.1, q.1.2, rfl, rfl, congrArg e h.symm⟩
  exact finite_of_field_embedding (S := D K) (hop (key hadd)) (hop (key hmul)) he hedef

end P0021
