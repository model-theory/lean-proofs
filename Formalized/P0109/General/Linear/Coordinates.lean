module

public import Formalized.Common.DefinableChoice
public import Formalized.P0109.General.Linear.Enlarge
import Formalized.Common.Generic.Injection

/-!
# Coordinates of a definable group, and conditions on conjugates

Let `R` be an o-minimal expansion of an ordered field, `K` a saturated extension of `R`, and `G` a
group that is definable in `R`. We show two facts about the enlargement `S` of `G` in `K`.

* Suppose that in `G` elements with finitely many conjugates are trivial, and that definable
  abelian normal subgroups are trivial. Then `S` has the same properties
  (`Enlargement.eq_one_of_finite_conj`, `Enlargement.eq_bot_of_commute`).
* If `G` is infinite, then it has definable coordinates in some `R ^ n` with `0 < n` such that the
  enlargement for these coordinates has a generic point of `K ^ n`
  (`exists_generic_coordinates`). So `n` is the dimension of `G`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Cardinal CoordSpace

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {R : Type w} [Field R] [L.Structure R] {E : SaturatedExtension L R}
  {G : Type w} [Group G] {n : ℕ} {e : G → Fin n → R}

namespace Enlargement

variable (N : Enlargement E e)

/-- If the elements of `G` with finitely many conjugates are trivial, then the same holds for the
enlargement. -/
theorem eq_one_of_finite_conj (hinj : Function.Injective e)
    (H1 : ∀ g : G, {x | ∃ z : G, z * g * z⁻¹ = x}.Finite → g = 1) (s : N.S)
    (hs : {x | ∃ z : N.S, z * s * z⁻¹ = x}.Finite) : s = 1 := by
  obtain ⟨k, y, hy⟩ : ∃ (k : ℕ) (y : Fin k × Fin n → E.K), ∀ z : N.S, ∃ i,
      pt E.Λ E.K (z * s * z⁻¹) = fun l => y (i, l) := by
    have : Finite {x | ∃ z : N.S, z * s * z⁻¹ = x} := hs
    obtain ⟨k, ⟨a⟩⟩ := Finite.exists_equiv_fin {x | ∃ z : N.S, z * s * z⁻¹ = x}
    refine ⟨k, fun p => pt E.Λ E.K (a.symm p.1).1 p.2, fun z => ⟨a ⟨_, z, rfl⟩, ?_⟩⟩
    simp only [Equiv.symm_apply_apply]
  refine N.forall_of_forall (P := fun s => (∃ y : Fin k × Fin n → E.K, ∀ z : N.S, ∃ i,
    pt E.Λ E.K (z * s * z⁻¹) = fun l => y (i, l)) → s = 1) ?_ (fun g => ?_) s ⟨y, hy⟩
  · refine .imp (.exists_tuple (.forall_pointGroup (.exists_finite fun i => .eq_tuple (.point
      (.mul_pointGroup (.mul_pointGroup .snd (.comp .fst .fst)) (.inv_pointGroup .snd))) ?_)))
      (.eq_pointGroup .id definableOver_one)
    fun_prop
  · rintro ⟨y, hy⟩
    rw [H1 g ?_, map_one]
    refine Finite.of_finite_image (f := fun x => pt E.Λ E.K (N.incl x))
      ((finite_range fun i l => y (i, l)).subset ?_)
      (pt_injective.comp (N.incl_injective hinj)).injOn
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    obtain ⟨i, hi⟩ := hy (N.incl z)
    refine ⟨i, ?_⟩
    beta_reduce
    rw [← hi, map_mul, map_mul, map_inv]

/-- If the definable abelian normal subgroups of `G` are trivial, then the same holds for the
enlargement. -/
theorem eq_bot_of_commute [PlotSpace L R G] (he : L.DefinableOver (univ : Set R) e)
    (hinj : Function.Injective e)
    (H2 : ∀ H : Subgroup G, H.Normal → L.DefinableOver (univ : Set R) (fun g : G => g ∈ H) →
      (∀ a ∈ H, ∀ b ∈ H, a * b = b * a) → H = ⊥) (H : Subgroup N.S) (hH : H.Normal)
    (hHd : E.Λ.DefinableOver (univ : Set E.K) fun s : N.S => s ∈ H)
    (hcomm : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) : H = ⊥ := by
  -- the subgroup is a member of a definable family of sets
  have h₁ : E.Λ.IsDefinableSetOver (univ : Set E.K) {x | ∃ s : N.S, pt E.Λ E.K s = x ∧ s ∈ H} :=
    .exists_pointGroup (.and (.eq_tuple (.point .snd) .fst) (hHd.comp .snd))
  obtain ⟨m, c, F, -, hF, hFc⟩ := h₁.exists_family
  have hF' {X : Type _} [PlotSpace E.Λ E.K X] {c : X → Fin m → E.K} {s : X → N.S}
      (hc : E.Λ.DefinableOver E.params c) (hs : E.Λ.DefinableOver E.params s) :
      E.Λ.DefinableOver E.params fun x => pt E.Λ E.K (s x) ∈ F (c x) :=
    .mem ((hF.mono (empty_subset _)).comp hc) (.point hs)
  have hmem : ∀ s : N.S, pt E.Λ E.K s ∈ F c ↔ s ∈ H := fun s => by
    rw [hFc]
    exact ⟨fun ⟨s', h, h'⟩ => pt_injective h ▸ h', fun h => ⟨s, rfl, h⟩⟩
  let P : (Fin m → E.K) → Prop := fun c =>
    ((pt E.Λ E.K (1 : N.S) ∈ F c ∧
      ∀ a b : N.S, pt E.Λ E.K a ∈ F c → pt E.Λ E.K b ∈ F c → pt E.Λ E.K (a * b) ∈ F c) ∧
      (∀ a : N.S, pt E.Λ E.K a ∈ F c → pt E.Λ E.K a⁻¹ ∈ F c) ∧
      (∀ a z : N.S, pt E.Λ E.K a ∈ F c → pt E.Λ E.K (z * a * z⁻¹) ∈ F c) ∧
      ∀ a b : N.S, pt E.Λ E.K a ∈ F c → pt E.Λ E.K b ∈ F c → a * b = b * a) →
      ∀ s : N.S, pt E.Λ E.K s ∈ F c → s = 1
  have hP : ∀ c, P c := by
    refine E.forall_of_forall (P := P) ?_ fun v => ?_
    · refine .imp (.and (.and (hF' .id definableOver_one) ?_) (.and ?_ (.and ?_ ?_))) ?_
      · exact .forall_pointGroup (.forall_pointGroup (.imp (hF' (.comp .fst .fst) (.comp .snd .fst))
          (.imp (hF' (.comp .fst .fst) .snd) (hF' (.comp .fst .fst)
            (.mul_pointGroup (.comp .snd .fst) .snd)))))
      · exact .forall_pointGroup (.imp (hF' .fst .snd) (hF' .fst (.inv_pointGroup .snd)))
      · exact .forall_pointGroup (.forall_pointGroup (.imp (hF' (.comp .fst .fst) (.comp .snd .fst))
          (hF' (.comp .fst .fst) (.mul_pointGroup (.mul_pointGroup .snd (.comp .snd .fst))
            (.inv_pointGroup .snd)))))
      · exact .forall_pointGroup (.forall_pointGroup (.imp (hF' (.comp .fst .fst) (.comp .snd .fst))
          (.imp (hF' (.comp .fst .fst) .snd) (.eq_pointGroup
            (.mul_pointGroup (.comp .snd .fst) .snd) (.mul_pointGroup .snd (.comp .snd .fst))))))
      · exact .forall_pointGroup (.imp (hF' .fst .snd) (.eq_pointGroup .snd definableOver_one))
    · rintro ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩
      have hv {X : Type _} [PlotSpace E.Λ E.K X] : E.Λ.DefinableOver E.params
          fun _ : X => E.j ∘ v := .const_tuple fun k => (E.Λ.dcl E.K).le_closure _ ⟨v k, rfl⟩
      let H₀ : Subgroup G :=
        { carrier := {g | pt E.Λ E.K (N.incl g) ∈ F (E.j ∘ v)}
          one_mem' := by
            change pt E.Λ E.K (N.incl 1) ∈ F (E.j ∘ v)
            rwa [map_one]
          mul_mem' := fun {a b} ha hb => by
            change pt E.Λ E.K (N.incl (a * b)) ∈ F (E.j ∘ v)
            rw [map_mul]
            exact h₂ _ _ ha hb
          inv_mem' := fun {a} ha => by
            change pt E.Λ E.K (N.incl a⁻¹) ∈ F (E.j ∘ v)
            rw [map_inv]
            exact h₃ _ ha }
      have h₆ : H₀ = ⊥ := by
        refine H2 H₀ ⟨fun a ha z => ?_⟩ (N.definableOver_trace he (hF' hv .id)) fun a ha b hb => ?_
        · change pt E.Λ E.K (N.incl (z * a * z⁻¹)) ∈ F (E.j ∘ v)
          rw [map_mul, map_mul, map_inv]
          exact h₄ _ _ ha
        · refine N.incl_injective hinj ?_
          rw [map_mul, map_mul]
          exact h₅ _ _ ha hb
      refine N.forall_of_forall (P := fun s => pt E.Λ E.K s ∈ F (E.j ∘ v) → s = 1)
        (.imp (hF' hv .id) (.eq_pointGroup .id definableOver_one)) fun g hg => ?_
      have h₇ : g ∈ H₀ := hg
      rw [h₆, Subgroup.mem_bot] at h₇
      rw [h₇, map_one]
  refine (Subgroup.eq_bot_iff_forall H).2 fun s hs => hP c ⟨⟨(hmem 1).2 H.one_mem, fun a b ha hb =>
    (hmem _).2 (H.mul_mem ((hmem a).1 ha) ((hmem b).1 hb))⟩, fun a ha =>
      (hmem _).2 (H.inv_mem ((hmem a).1 ha)), fun a z ha =>
        (hmem _).2 (hH.conj_mem a ((hmem a).1 ha) z), fun a b ha hb =>
          hcomm a ((hmem a).1 ha) b ((hmem b).1 hb)⟩ s ((hmem s).2 hs)

end Enlargement

variable [LinearOrder R] [IsStrictOrderedRing R] [L.IsOrdered] [L.OrderedStructure R]
  [L.IsOMinimal R] [DefinableField L R]

/-- A group that is a sort has injective definable coordinates. -/
theorem exists_injective_coordinates (L : Language.{u, v}) (R : Type w) [Field R] [L.Structure R]
    [LinearOrder R] [IsStrictOrderedRing R] [L.IsOrdered] [L.OrderedStructure R] [L.IsOMinimal R]
    [DefinableField L R] (G : Type w) [PlotSpace L R G] [IsSort L R G] :
    ∃ (n : ℕ) (e : G → Fin n → R), L.DefinableOver (univ : Set R) e ∧ Function.Injective e := by
  obtain ⟨n, π, hπ, hπd⟩ := IsSort.exists_param L R G
  have h : L.DefinableOver (univ : Set R) fun p : G × (Fin n → R) => π p.2 = p.1 :=
    .eq_sort (hπd.comp .snd) .fst
  refine ⟨n, fun g => pickTuple {x | π x = g}, definableOver_pickTuple (.ofPred h), ?_⟩
  have h₁ : ∀ g, π (pickTuple {x | π x = g}) = g := fun g =>
    pickTuple_mem (L := L) (S := {x | π x = g})
      (h.comp (g := fun x : Fin n → R => (g, x)) (.prodMk (.const_sort g) .id)) (hπ g)
  exact Function.LeftInverse.injective h₁

/-- An infinite group that is definable in `R` has injective definable coordinates in some `R ^ n`
with `0 < n` such that the enlargement has a generic point of `K ^ n`. -/
theorem exists_generic_coordinates (E : SaturatedExtension L R) [PlotSpace L R G] [IsSort L R G]
    [DefinableMul L R G] [Infinite G] :
    ∃ (n : ℕ) (e : G → Fin n → R), 0 < n ∧ L.DefinableOver (univ : Set R) e ∧
      Function.Injective e ∧ ∀ N : Enlargement E e,
        ∃ s : N.S, IsGen E.Λ (∅ : Set E.K) (pt E.Λ E.K s) := by
  obtain ⟨k, e₀, he₀, hinj₀⟩ := exists_injective_coordinates L R G
  obtain ⟨N₀⟩ := exists_enlargement (E := E) he₀ hinj₀
  -- the largest dimension of an element of the enlargement
  obtain ⟨n, hn, a, han⟩ : ∃ n, (∀ s : N₀.S, dim E.Λ (∅ : Set E.K) (pt E.Λ E.K s) ≤ n) ∧
      ∃ a : N₀.S, dim E.Λ (∅ : Set E.K) (pt E.Λ E.K a) = n := by
    let A : Set ℕ := range fun s : N₀.S => dim E.Λ (∅ : Set E.K) (pt E.Λ E.K s)
    have hA : BddAbove A := by
      refine ⟨k, ?_⟩
      rintro _ ⟨s, rfl⟩
      exact (dim_le_card _).trans_eq (Fintype.card_fin k)
    exact ⟨sSup A, fun s => le_csSup hA ⟨s, rfl⟩, Nat.sSup_mem (range_nonempty _) hA⟩
  have h₀ : #(∅ : Set E.K) < E.κ := by
    rw [mk_eq_zero]
    exact aleph0_pos.trans E.big.aleph0_lt
  have hn₀ : 0 < n := by
    by_contra h
    have h₁ : {s : N₀.S | True}.Finite :=
      finite_of_crd_pt_subset E.big h₀ (P := fun _ : N₀.S => True) (.const_prop True) fun s _ =>
        crd_pt_subset_iff.1 (dim_eq_zero_iff.1 (by have := hn s; omega))
    have h₂ : Finite N₀.S := by rwa [ofPred_true, finite_univ_iff] at h₁
    exact not_finite_iff_infinite.2 ‹Infinite G› (.of_injective _ (N₀.incl_injective hinj₀))
  -- injective coordinates in the space of this dimension
  obtain ⟨f, hf, hfinj⟩ := E.big.exists_definableOver_injOn hn₀
    (isDefinableSetOver_range_pt (L := E.Λ) (K := E.K) (S := N₀.S))
    (by rintro _ ⟨s, rfl⟩; exact hn s)
  have hf' : E.Λ.DefinableOver E.params f := hf.mono (empty_subset _)
  obtain ⟨f₀, hf₀, hff₀⟩ := E.exists_restrict hf'
  have hinc : ∀ g, E.j ∘ f₀ (e₀ g) = f (pt E.Λ E.K (N₀.incl g)) := fun g => by
    rw [N₀.pt_incl, hff₀]
  refine ⟨n, fun g => f₀ (e₀ g), hn₀, hf₀.comp he₀, fun g g' h => ?_, fun N => ?_⟩
  · refine N₀.incl_injective hinj₀ (pt_injective (L := E.Λ) (K := E.K) ?_)
    refine hfinj ⟨_, rfl⟩ ⟨_, rfl⟩ ?_
    rw [← hinc, ← hinc]
    exact congrArg (E.j ∘ ·) h
  · -- the image of an element of the largest dimension is generic
    obtain ⟨s, hs⟩ : ∃ s : N.S, pt E.Λ E.K s = f (pt E.Λ E.K a) := by
      refine N₀.forall_of_forall (P := fun a => ∃ s : N.S, pt E.Λ E.K s = f (pt E.Λ E.K a))
        (.exists_pointGroup (.eq_tuple (.point .snd) (hf'.comp (.point .fst)))) (fun g => ?_) a
      exact ⟨N.incl g, by rw [N.pt_incl, hinc]⟩
    refine ⟨s, isGen_iff_dim.2 (le_antisymm (dim_le_card _) ?_)⟩
    rw [hs]
    refine ((Fintype.card_fin n).trans han.symm).le.trans ?_
    refine dim_le_of_crd_subset (crd_pt_subset_iff.2 (definableOver_of_pt_graph ?_))
    -- `a` is the only element with the image `f (pt a)`
    have h₁ : ∀ i, f (pt E.Λ E.K a) i ∈
        E.Λ.dcl E.K ((∅ : Set E.K) ∪ crd (f (pt E.Λ E.K a))) := fun i =>
      (E.Λ.dcl E.K).le_closure _ (.inr ⟨i, rfl⟩)
    refine (congrArg _ (funext fun p => propext ?_)).mp (DefinableOver.exists_pointGroup (S := N₀.S)
      (P := fun (p : E.K × (Fin k → E.K)) s =>
        pt E.Λ E.K s = p.2 ∧ f (pt E.Λ E.K s) = f (pt E.Λ E.K a))
      (.and (.eq_tuple (.point .snd) (.comp .snd .fst)) (.eq_tuple
        ((hf.mono (empty_subset _)).comp (.point .snd)) (.const_tuple h₁))))
    constructor
    · rintro ⟨s, h₂, h₃⟩
      rw [← h₂]
      exact (hfinj ⟨_, rfl⟩ ⟨_, rfl⟩ h₃).symm
    · intro h
      exact ⟨a, h, rfl⟩

end P0109.General
