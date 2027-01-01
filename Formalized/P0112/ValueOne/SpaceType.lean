module

public import Formalized.P0112.ValueOne.Defs
public import Formalized.P0112.ValueOne.SpaceForking
import Formalized.Common.NSOP1.Transfer

/-!
# The generic type of the vector space with a marked independent set

Let `P0112.Space.genericType` be the type over the empty set of the elements outside of the span
`⟨Γ⟩` of the marked set `Γ`. We show that it is regular, that `F_Mb(p) = 1`, and that its
pregeometry is not trivial.

* `P0112.Space.realizes_genericType_iff`: its realizations are the elements outside of `⟨Γ⟩`.
* `P0112.Space.typeForks_iff`: the type of a realization `a` over `X` forks over the empty set if
  and only if `a` belongs to `⟨X ∪ Γ⟩`.
* `P0112.Space.isRegular_genericType`, `P0112.Space.fMb_genericType`,
  `P0112.Space.not_hasTrivialPregeometry_genericType`: the three properties.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Set Submodule

namespace P0112.Space

/-- The type over the empty set of a basis vector of `Std` that is not marked. -/
noncomputable def genericType : CompleteType lang (∅ : Set Std) (Fin 1) where
  formulas := {φ | φ.Realize
    (Sum.elim (fun _ => Finsupp.single (Sum.inr 0) 1) fun x : (∅ : Set Std) => (x : Std))}
  exists_realize _ hs := ⟨_, fun _ hφ => hs hφ⟩
  mem_or_not_mem _ := em _

section

variable {N : Type} [lang.Structure N] [AddCommGroup N] [Module (ZMod 2) N] [Compat N]
  (e : Std ↪ₑ[lang] N) {a : Fin 1 → N} {D D' : Set N}

include e

omit [AddCommGroup N] [Module (ZMod 2) N] [Compat N] in
theorem nonempty_and_models : Nonempty N ∧ N ⊨ theory :=
  ⟨Nonempty.map e inferInstance, (e.theory_model_iff theory).1 inferInstance⟩

/-- The realizations of the generic type are the elements outside of the span of the marked set. -/
theorem realizes_genericType_iff :
    genericType.Realizes e a ↔ a 0 ∉ span (ZMod 2) (marked N) := by
  obtain ⟨_, _⟩ := nonempty_and_models e
  have hv : e (Finsupp.single (Sum.inr 0) 1) ∉ span (ZMod 2) (marked N) := fun h => by
    simpa using apply_inr_eq_zero ((map_mem_span_marked_iff e).1 h) 0
  constructor
  · intro ha h
    obtain ⟨n, hn⟩ := mem_span_marked_iff.1 h
    obtain ⟨φ, hφ⟩ := exists_formula_isSum n
    have h₁ : (φ.relabel Sum.inl).not ∈ genericType.formulas := by
      change Formula.Realize _ _
      rw [Formula.realize_not, Formula.realize_relabel, Sum.elim_comp_inl, hφ Std]
      intro h
      simpa using apply_inr_eq_zero (mem_span_marked_iff.2 ⟨n, h⟩) 0
    have h₂ := ha _ h₁
    rw [Formula.realize_not, Formula.realize_relabel, Sum.elim_comp_inl] at h₂
    refine h₂ ?_
    convert (hφ N (a 0)).2 hn using 2 with i
    rw [Subsingleton.elim i 0]
  · intro ha φ hφ
    obtain ⟨σ, -, hσ⟩ := exists_fixes_of_notMem (X := ∅)
      (a := e (Finsupp.single (Sum.inr 0) 1)) (a' := a 0) (by rwa [empty_union])
      (by rwa [empty_union])
    have := ((σ.toElementaryEmbedding.comp e).map_formula φ _).2 hφ
    rw [Sum.comp_elim] at this
    convert this using 2
    · ext i
      rw [Subsingleton.elim i 0]
      exact hσ.symm
    · exact funext fun x => x.2.elim

/-- A realization `a` of the generic type is independent from `D` over the empty set if and only if
it is not in the span of `D` and the marked set. -/
theorem forkIndep_range_iff_notMem (ha : a 0 ∉ span (ZMod 2) (marked N)) :
    lang.ForkIndep ∅ (range a) D ↔ a 0 ∉ span (ZMod 2) (D ∪ marked N) := by
  obtain ⟨_, _⟩ := nonempty_and_models e
  obtain ⟨𝕄, _, f, κ, _, _, _, _⟩ := exists_elementaryEmbedding_bigMonster.{0, 0, 0, 0}
    (L := lang) N (∅ : Set N) (Fin 1)
  obtain ⟨_, _⟩ := nonempty_and_models (f.comp e)
  obtain ⟨_, _, _⟩ := exists_compat 𝕄
  rw [← forkIndep_image_iff f, image_empty, ← range_comp, show range (f ∘ a) = {f (a 0)} by
    rw [range_unique]; rfl, forkIndep_iff (κ := κ) (f.comp e), map_mem_span_union_iff]
  rwa [map_mem_span_marked_iff]

theorem typeForks_iff (ha : a 0 ∉ span (ZMod 2) (marked N)) :
    lang.TypeForks a D ∅ ↔ a 0 ∈ span (ZMod 2) (D ∪ marked N) := by
  have := forkIndep_range_iff_notMem e (D := D) ha
  rw [forkIndep_range_iff, empty_union] at this
  exact not_iff_not.1 this

theorem not_typeForks_of_notMem (ha : a 0 ∉ span (ZMod 2) (D' ∪ marked N)) (hD : D ⊆ D') :
    ¬ lang.TypeForks a D' D := by
  have h₀ : a 0 ∉ span (ZMod 2) (marked N) := fun h => ha (span_mono subset_union_right h)
  have := ((forkIndep_range_iff_notMem e h₀).2 ha).mono_base (empty_subset D)
    (hD.trans subset_union_right)
  rwa [forkIndep_range_iff, union_eq_self_of_subset_left hD] at this

end

/-- The generic type is regular. -/
theorem isRegular_genericType : genericType.IsRegular where
  exists_notMem_acl N _ e a ha := by
    obtain ⟨_, _⟩ := nonempty_and_models e
    obtain ⟨_, _, _⟩ := exists_compat N
    have h₀ := (realizes_genericType_iff e).1 ha
    by_contra! h
    obtain ⟨n, φ, b, hb, hφ, hf⟩ := (typeForks_iff e (D := {a 0}) h₀).2 (subset_span (.inl rfl))
    rw [image_empty] at h
    exact Formula.not_forks_of_mem_acl h hφ hf
  not_typeForks N _ e D a b hD ha hb haD hbD := by
    obtain ⟨_, _⟩ := nonempty_and_models e
    obtain ⟨_, _, _⟩ := exists_compat N
    rw [image_empty] at haD hbD
    rw [typeForks_iff e ((realizes_genericType_iff e).1 ha)] at haD
    rw [typeForks_iff e ((realizes_genericType_iff e).1 hb)] at hbD
    refine not_typeForks_of_notMem e (fun h => haD ?_) subset_union_left
    refine span_le.2 ?_ h
    rintro x ((hx | ⟨i, rfl⟩) | hx)
    · exact subset_span (.inl hx)
    · rwa [Subsingleton.elim i 0]
    · exact subset_span (.inr hx)

/-- The pregeometry of the generic type is not trivial: the sum of two independent realizations is a
realization that depends on both together, but on neither of them alone. -/
theorem not_hasTrivialPregeometry_genericType : ¬ genericType.HasTrivialPregeometry := by
  intro h
  let v (i : ℕ) : Std := Finsupp.single (Sum.inr i) 1
  have hv (i : ℕ) : v i ∉ span (ZMod 2) (marked Std) := fun h => by
    simpa [v] using apply_inr_eq_zero h i
  have ha : v 0 + v 1 ∉ span (ZMod 2) (marked Std) := fun h => by
    simpa [v] using apply_inr_eq_zero h 0
  have key (i j : ℕ) (hij : i ≠ j) : v i + v j ∉ span (ZMod 2) ({v i} ∪ marked Std) := fun h => by
    rw [span_union, Submodule.mem_sup] at h
    obtain ⟨u, hu, m, hm, h⟩ := h
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hu
    have h₁ := apply_inr_eq_zero hm j
    have h₂ := congrArg (fun z : Std => z (Sum.inr j)) h
    simp [v, h₁, hij] at h₂
  let e := ElementaryEmbedding.refl lang Std
  have := h Std (.refl lang Std) (fun _ => v 0 + v 1) {fun _ => v 0} {fun _ => v 1}
    ((realizes_genericType_iff e).2 ha) ?_ ?_
  · rw [image_empty, typeForks_iff e ha, typeForks_iff e ha] at this
    simp only [empty_union, biUnion_singleton, range_const] at this
    obtain h | h := this
    · exact key 0 1 (by simp) h
    · exact key 1 0 (by simp) (by rwa [add_comm])
  · rintro x (rfl | rfl)
    · exact (realizes_genericType_iff _).2 (hv 0)
    · exact (realizes_genericType_iff _).2 (hv 1)
  · rw [image_empty, typeForks_iff e ha]
    refine add_mem (subset_span (.inl (.inr ?_))) (subset_span (.inl (.inr ?_)))
    · exact mem_biUnion (x := fun _ => v 0) (.inl rfl) ⟨0, rfl⟩
    · exact mem_biUnion (x := fun _ => v 1) (.inr rfl) ⟨0, rfl⟩

/-- In an indiscernible sequence the property that a sum of some terms is the sum of `n` different
marked elements depends only on the order of the indices. -/
theorem isSum_sum_iff {N : Type} [lang.Structure N] [Nonempty N] [N ⊨ theory] [AddCommGroup N]
    [Module (ZMod 2) N] [Compat N] {A : Set N} {a : ℕ → Fin 1 → N}
    (ha : lang.IsIndiscernibleSeq A a) (K : Finset ℕ) {f : ℕ → ℕ} (hf : StrictMonoOn f K) (n : ℕ) :
    IsSum n (∑ j ∈ K, a j 0) ↔ IsSum n (∑ j ∈ K, a (f j) 0) := by
  have h := ha.sameTypeOver (J := K) (e := fun j => j) (e' := fun j => f j)
    fun j j' => (hf.lt_iff_lt j.2 j'.2).symm
  obtain ⟨φ, hφ⟩ := uniformlyDefinable_isSum n
    (sumTerm ((Finset.univ : Finset K).toList.map fun j => (j, (0 : Fin 1))))
  have key (x : K × Fin 1 → N) : φ.Realize x ↔ IsSum n (∑ j : K, x (j, 0)) := by
    refine (hφ (.of theory N) _).trans (iff_of_eq (congrArg _ ?_))
    refine (realize_sumTerm (V := N) _ _).trans ?_
    rw [List.map_map]
    exact Finset.sum_map_toList _ fun j : K => x (j, 0)
  have := h.realize_formula_iff φ
  rw [key, key] at this
  rwa [Finset.sum_coe_sort K fun j => a j 0, Finset.sum_coe_sort K fun j => a (f j) 0] at this

/-- The invariant `F_Mb` of the generic type is `1`. -/
theorem fMb_genericType : genericType.fMb = 1 := by
  classical
  refine CompleteType.fMb_eq_iff.2 ⟨⟨le_rfl, fun N _ e a ha hind hmor => ?_⟩, fun n hn => hn.1⟩
  obtain ⟨_, _⟩ := nonempty_and_models e
  obtain ⟨_, _, _⟩ := exists_compat N
  have ha' (i : ℕ) := (realizes_genericType_iff e).1 (ha i)
  rw [image_empty, empty_union, typeForks_iff e (ha' 1)]
  by_contra h
  -- the terms are independent in pairs
  have h₁ : a 0 0 + a 1 0 ∉ span (ZMod 2) (marked N) := fun h' => h <| by
    have := add_mem (subset_span (R := ZMod 2) (s := {x | ∃ j < 1, ∃ k, x = a j k} ∪ marked N)
      (.inl ⟨0, one_pos, 0, rfl⟩)) (span_mono subset_union_right h')
    rwa [← add_assoc, ZModModule.add_self, zero_add] at this
  have h₂ (i j : ℕ) (hij : i < j) : a i 0 + a j 0 ∉ span (ZMod 2) (marked N) := fun h' => h₁ <| by
    obtain ⟨n, hn⟩ := mem_span_marked_iff.1 h'
    refine mem_span_marked_iff.2 ⟨n, ?_⟩
    have := isSum_sum_iff hind {0, 1} (f := fun l => if l = 0 then i else j)
      (by rintro x hx y hy hxy; simp at hx hy; grind) n
    simpa [hn] using this
  have hinj : Function.Injective fun i => a i 0 := by
    have key (i j : ℕ) (hij : i < j) : a i 0 ≠ a j 0 := fun h' => h₂ i j hij <| by
      rw [h', ZModModule.add_self]
      exact zero_mem _
    intro i j hij
    obtain h' | h' | h' := lt_trichotomy i j
    exacts [(key i j h' hij).elim, h', (key j i h' hij.symm).elim]
  refine hmor ⟨hind, fun i => ?_⟩
  rw [image_empty, empty_union, typeForks_iff e (ha' i), span_union, Submodule.mem_sup]
  rintro ⟨u, hu, m, hm, hum⟩
  obtain ⟨t, ht, rfl⟩ := mem_span_iff.1 hu
  obtain ⟨n, hn⟩ := mem_span_marked_iff.1 hm
  have ht' : (t : Set N) ⊆ (fun j => a j 0) '' Iio i := fun x hx => by
    obtain ⟨j, hj, k, rfl⟩ := ht hx
    exact ⟨j, hj, by rw [Subsingleton.elim k 0]⟩
  obtain ⟨K, hK, rfl⟩ := Finset.subset_set_image_iff.1 ht'
  rw [Finset.sum_image fun _ _ _ _ h => hinj h] at hum
  have hiK : i ∉ K := fun h => lt_irrefl i (hK h)
  have h₃ : IsSum n (∑ j ∈ insert i K, a j 0) := by
    rw [Finset.sum_insert hiK, ← hum, add_right_comm, ZModModule.add_self, zero_add]
    exact hn
  have h₄ := (isSum_sum_iff hind (insert i K) (f := Function.update id i (i + 1)) ?_ n).1 h₃
  · have h₅ : ∑ j ∈ insert i K, a (Function.update id i (i + 1) j) 0 =
        a (i + 1) 0 + ∑ j ∈ K, a j 0 := by
      rw [Finset.sum_insert hiK, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne fun h : j = i => hiK (h ▸ hj), id]
    rw [h₅] at h₄
    rw [Finset.sum_insert hiK] at h₃
    have := add_mem (mem_span_marked_iff.2 ⟨n, h₃⟩) (mem_span_marked_iff.2 ⟨n, h₄⟩)
    rw [add_add_add_comm, ZModModule.add_self, add_zero] at this
    exact h₂ i (i + 1) i.lt_succ_self this
  · intro x hx y hy hxy
    have hK' (j : ℕ) (hj : j ∈ K) : j < i := hK hj
    simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hx hy
    grind

end P0112.Space
