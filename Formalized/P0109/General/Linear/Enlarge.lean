module

public import Formalized.Common.OMinimalCauchy
public import Formalized.Common.SaturatedExtension
public import Formalized.P0109.General.Linear.PointGroup
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# Definable groups in a saturated extension

Let `R` be an o-minimal expansion of an ordered field, and let `K` be a saturated extension of `R`
(`FirstOrder.Language.SaturatedExtension`). Let `G` be a group that is definable in `R`, with
injective definable coordinates `e : G → R ^ n`. The same formulas define a group `S` in `K` that
contains `G` (`Enlargement`, `exists_enlargement`). A definable condition with parameters from `R`
that holds for all elements of `G` holds for all elements of `S`
(`Enlargement.forall_of_forall`, `Enlargement.exists_of_exists`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {R : Type w} [Field R] [L.Structure R] (E : SaturatedExtension L R)
  {G : Type w} [Group G] {n : ℕ} (e : G → Fin n → R)

/-- The group `S` in the saturated extension `K` of `R` that is given by the same formulas as the
group `G` in `R`. Here `e` gives the coordinates of the elements of `G`. -/
structure Enlargement where
  /-- The group in the extension. -/
  S : Type w
  [group : Group S]
  [pointGroup : PointGroup E.Λ E.K S n]
  /-- The inclusion of the group `G`. -/
  incl : G →* S
  pt_incl : ∀ g, pt E.Λ E.K (incl g) = E.j ∘ e g
  /-- The elements of `S` whose coordinates belong to `R` are the elements of `G`. -/
  exists_incl_eq : ∀ (s : S) (v : Fin n → R), pt E.Λ E.K s = E.j ∘ v → ∃ g, incl g = s

attribute [instance] Enlargement.group Enlargement.pointGroup

variable {E e}

/-- Every group with injective definable coordinates has an enlargement. -/
theorem exists_enlargement [PlotSpace L R G] [IsSort L R G] [DefinableMul L R G]
    (he : L.DefinableOver (univ : Set R) e) (hinj : Function.Injective e) :
    Nonempty (Enlargement E e) := by
  classical
  -- the element of `G` with given coordinates
  let e' : (Fin n → R) → G := fun v => if h : ∃ g, e g = v then h.choose else 1
  have he'e : ∀ g, e' (e g) = g := fun g => by
    have h : ∃ g', e g' = e g := ⟨g, rfl⟩
    exact (dite_eq_left h).trans (hinj h.choose_spec)
  have he' : L.DefinableOver (univ : Set R) e' := by
    refine .of_graph_sort ((congrArg _ (funext fun p => propext ?_)).mp
      (DefinableOver.or (P := fun p : (Fin n → R) × G => e p.2 = p.1)
        (Q := fun p => ¬ (∃ g, e g = p.1) ∧ p.2 = 1) (.eq_tuple (he.comp .snd) .fst)
        (.and (.not (.exists_sort (.eq_tuple (he.comp .snd) (.comp .fst .fst))))
          (.eq_sort .snd (.const_sort 1)))))
    constructor
    · rintro (h | ⟨h, h₁⟩)
      · rw [← h, he'e]
      · rw [h₁]
        exact dite_eq_right h
    · intro h
      by_cases h₁ : ∃ g, e g = p.1
      · obtain ⟨g, hg⟩ := h₁
        rw [← hg, he'e] at h
        exact .inl (h ▸ hg)
      · exact .inr ⟨h₁, h ▸ dite_eq_right h₁⟩
  -- the universe, the multiplication and the inverse in the extension
  have hr : L.IsDefinableSetOver (univ : Set R) (range e) :=
    .exists_sort (P := fun (v : Fin n → R) g => e g = v) (.eq_tuple (he.comp .snd) .fst)
  obtain ⟨T, hT, hTe⟩ := E.exists_ext hr
  have hmul : L.DefinableOver (univ : Set R) fun p : Fin n ⊕ Fin n → R =>
      e (e' (p ∘ Sum.inl) * e' (p ∘ Sum.inr)) :=
    he.comp (.mul_group (he'.comp (.pi fun i => .apply _)) (he'.comp (.pi fun i => .apply _)))
  obtain ⟨m, hm, hme⟩ := E.exists_ext_fun hmul
  have hinv : L.DefinableOver (univ : Set R) fun p : Fin n → R => e (e' p)⁻¹ :=
    he.comp (.inv_group he')
  obtain ⟨ι, hι, hιe⟩ := E.exists_ext_fun hinv
  let μ : (Fin n → E.K) → (Fin n → E.K) → Fin n → E.K := fun x y => m (Sum.elim x y)
  have hμe : ∀ a b, μ (E.j ∘ e a) (E.j ∘ e b) = E.j ∘ e (a * b) := fun a b => by
    have h := hme (Sum.elim (e a) (e b))
    rw [Sum.comp_elim] at h
    refine h.trans ?_
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr, he'e, he'e]
  have hιe' : ∀ a, ι (E.j ∘ e a) = E.j ∘ e a⁻¹ := fun a => by rw [hιe, he'e]
  have hTj : ∀ a, E.j ∘ e a ∈ T := fun a => (hTe _).2 ⟨a, rfl⟩
  -- the calculus of definable maps for these functions
  have hμd {X : Type _} [PlotSpace E.Λ E.K X] {f g : X → Fin n → E.K}
      (hf : E.Λ.DefinableOver E.params f) (hg : E.Λ.DefinableOver E.params g) :
      E.Λ.DefinableOver E.params fun x => μ (f x) (g x) :=
    (hm.mono (empty_subset _)).comp (.sumElim hf hg)
  have hιd {X : Type _} [PlotSpace E.Λ E.K X] {f : X → Fin n → E.K}
      (hf : E.Λ.DefinableOver E.params f) : E.Λ.DefinableOver E.params fun x => ι (f x) :=
    (hι.mono (empty_subset _)).comp hf
  have hTd {X : Type _} [PlotSpace E.Λ E.K X] {f : X → Fin n → E.K}
      (hf : E.Λ.DefinableOver E.params f) : E.Λ.DefinableOver E.params fun x => f x ∈ T :=
    DefinableOver.comp (hT.mono (empty_subset _)) hf
  have hc {X : Type _} [PlotSpace E.Λ E.K X] (a : G) :
      E.Λ.DefinableOver E.params fun _ : X => E.j ∘ e a :=
    .const_tuple fun k => (E.Λ.dcl E.K).le_closure _ ⟨e a k, rfl⟩
  -- a definable condition with parameters from `R` that holds in `G` holds in the extension
  have key {P : (Fin n → E.K) → Prop} (hP : E.Λ.DefinableOver E.params P)
      (h : ∀ a, P (E.j ∘ e a)) : ∀ x ∈ T, P x := by
    refine E.forall_of_forall (P := fun x => x ∈ T → P x) (.imp (hTd .id) hP) fun v hv => ?_
    obtain ⟨a, rfl⟩ := (hTe v).1 hv
    exact h a
  have hclosed : ∀ x ∈ T, ∀ y ∈ T, μ x y ∈ T := by
    refine key (.forall_tuple (.imp (hTd .snd) (hTd (hμd .fst .snd)))) fun a => ?_
    refine key (hTd (hμd (hc a) .id)) fun b => ?_
    rw [hμe]
    exact hTj _
  have hclosed' : ∀ x ∈ T, ι x ∈ T := by
    refine key (hTd (hιd .id)) fun a => ?_
    rw [hιe']
    exact hTj _
  have hassoc : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, μ (μ x y) z = μ x (μ y z) := by
    refine key (.forall_tuple (.imp (hTd .snd) (.forall_tuple (.imp (hTd .snd) (.eq_tuple
      (hμd (hμd (.comp .fst .fst) (.comp .snd .fst)) .snd)
      (hμd (.comp .fst .fst) (hμd (.comp .snd .fst) .snd))))))) fun a => ?_
    refine key (.forall_tuple (.imp (hTd .snd) (.eq_tuple
      (hμd (hμd (hc a) .fst) .snd) (hμd (hc a) (hμd .fst .snd))))) fun b => ?_
    refine key (.eq_tuple (hμd (hμd (hc a) (hc b)) .id) (hμd (hc a) (hμd (hc b) .id))) fun c => ?_
    simp only [hμe, mul_assoc]
  have hone : ∀ x ∈ T, μ (E.j ∘ e 1) x = x := by
    refine key (.eq_tuple (hμd (hc 1) .id) .id) fun a => ?_
    rw [hμe, one_mul]
  have hinv' : ∀ x ∈ T, μ (ι x) x = E.j ∘ e 1 := by
    refine key (.eq_tuple (hμd (hιd .id) .id) (hc 1)) fun a => ?_
    rw [hιe', hμe, inv_mul_cancel]
  -- the group in the extension
  let _ : Mul T := ⟨fun x y => ⟨μ x y, hclosed x x.2 y y.2⟩⟩
  let _ : One T := ⟨⟨E.j ∘ e 1, hTj 1⟩⟩
  let _ : Inv T := ⟨fun x => ⟨ι x, hclosed' x x.2⟩⟩
  let _ : Group T := Group.ofLeftAxioms
    (fun x y z => Subtype.ext (hassoc x x.2 y y.2 z z.2)) (fun x => Subtype.ext (hone x x.2))
    fun x => Subtype.ext (hinv' x x.2)
  let _ : PointGroup E.Λ E.K T n :=
    { toPoint := Subtype.val
      injective := Subtype.val_injective
      definable_range := by rwa [Subtype.range_coe]
      definable_mul := by
        refine (congrArg _ (funext fun p => propext ?_)).mp (DefinableOver.and
          (P := fun p : ((Fin n → E.K) × (Fin n → E.K)) × (Fin n → E.K) => p.1.1 ∈ T ∧ p.1.2 ∈ T)
          (Q := fun p => μ p.1.1 p.1.2 = p.2)
          (.and (DefinableOver.comp hT (.comp .fst .fst)) (DefinableOver.comp hT (.comp .snd .fst)))
          (.eq_tuple (hm.comp (.sumElim (.comp .fst .fst) (.comp .snd .fst))) .snd))
        constructor
        · rintro ⟨⟨h₁, h₂⟩, h₃⟩
          exact ⟨⟨_, h₁⟩, ⟨_, h₂⟩, rfl, rfl, h₃⟩
        · rintro ⟨a, b, h₁, h₂, h₃⟩
          rw [← h₁, ← h₂]
          exact ⟨⟨a.2, b.2⟩, h₃⟩ }
  exact ⟨{
    S := T
    incl := { toFun := fun a => ⟨E.j ∘ e a, hTj a⟩
              map_one' := rfl
              map_mul' := fun a b => Subtype.ext (hμe a b).symm }
    pt_incl := fun _ => rfl
    exists_incl_eq := fun s v hs => by
      have h₁ : E.j ∘ v ∈ T := hs ▸ s.2
      obtain ⟨a, ha⟩ := (hTe v).1 h₁
      exact ⟨a, Subtype.ext ((congrArg (E.j ∘ ·) ha).trans hs.symm)⟩ }⟩

namespace Enlargement

variable (N : Enlargement E e)

theorem incl_injective (hinj : Function.Injective e) : Function.Injective N.incl := by
  intro a b h
  refine hinj (funext fun k => E.j.injective ?_)
  have h₁ := N.pt_incl a
  rw [h, N.pt_incl b] at h₁
  exact (congrFun h₁ k).symm

/-- A condition that is definable with parameters from `R` and holds for all elements of `G` holds
for all elements of the enlargement. -/
theorem forall_of_forall {P : N.S → Prop} (hP : E.Λ.DefinableOver E.params P)
    (h : ∀ g, P (N.incl g)) (s : N.S) : P s := by
  refine E.forall_of_forall (P := fun x => ∀ s : N.S, pt E.Λ E.K s = x → P s)
    (.forall_pointGroup (.imp (.eq_tuple (.point .snd) .fst) (hP.comp .snd))) (fun v s hs => ?_)
    (pt E.Λ E.K s) s rfl
  obtain ⟨g, rfl⟩ := N.exists_incl_eq s v hs
  exact h g

/-- A condition that is definable with parameters from `R` and holds for an element of the
enlargement holds for an element of `G`. -/
theorem exists_of_exists {P : N.S → Prop} (hP : E.Λ.DefinableOver E.params P) (h : ∃ s, P s) :
    ∃ g, P (N.incl g) := by
  by_contra! h₁
  obtain ⟨s, hs⟩ := h
  exact N.forall_of_forall (P := fun s => ¬ P s) hP.not h₁ s hs

/-- The elements of `G` are definable over `R`. -/
theorem definableOver_incl {X : Type*} [PlotSpace E.Λ E.K X] (g : G) :
    E.Λ.DefinableOver E.params fun _ : X => N.incl g := by
  refine definableOver_iff_pt.2 ?_
  rw [N.pt_incl]
  exact .const_tuple fun k => (E.Λ.dcl E.K).le_closure _ ⟨e g k, rfl⟩

/-- The trace in `G` of a definable subset of the enlargement with parameters from `R` is
definable. -/
theorem definableOver_trace [PlotSpace L R G] (he : L.DefinableOver (univ : Set R) e)
    {P : N.S → Prop} (hP : E.Λ.DefinableOver E.params P) :
    L.DefinableOver (univ : Set R) fun g => P (N.incl g) := by
  have h := (E.definable_trace (P := fun x => P (ofPt E.Λ N.S x))
    (hP.comp definableOver_ofPt)).comp he
  refine (congrArg _ (funext fun g => ?_)).mp h
  rw [← N.pt_incl, ofPt_pt]

end Enlargement

end P0109.General
