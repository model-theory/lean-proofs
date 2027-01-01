module

public import Formalized.Common.GenericallyStable.Commute
public import Formalized.Common.NSOP1.Sequences

/-!
# Independent families of realizations of a generically stable type

Let `p` be a global type that is generically stable over a set `A`. A family of realizations of
`p` is *independent over `A`* on a set `S` of indices if every member with index in `S` realizes
`p` over `A` and any finitely many other members with indices in `S`
(`FirstOrder.Language.GlobalType.IsIndepOn`). For a Morley sequence this holds on all indices, in
any order (`IsMorleyOn.isIndepOn`).

* `IsIndepOn.insert`: a realization of `p` over `A` and the members with index in `S` can be
  added to `S`.
* `IsIndepOn.of_sameTypeOver`: the property depends only on the type of the family over `A`.
* `IsDefinableOver.realizes_union_of_finitelySatisfiable`: if `p` is definable over `M`, the
  tuple `b` realizes `p` over `M` and `z`, and the type of `w` over `M`, `b` and `z` is finitely
  satisfiable in `M`, then `b` realizes `p` over `M`, `z` and `w`.
-/

@[expose] public section

universe u v w u₁

open Cardinal

namespace FirstOrder.Language.GlobalType

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {α : Type} {p : L.GlobalType U α}
  {A B : Set U} {ι : Type u₁} {a : ι → α → U} {S T : Set ι}

variable (p) in
/-- The members of the family `a` with index in `S` are **independent realizations** of the global
type `p` over `A`: each of them realizes `p` over `A` and any finitely many other ones. -/
def IsIndepOn (A : Set U) (a : ι → α → U) (S : Set ι) : Prop :=
  ∀ i ∈ S, ∀ F : Finset ι, ↑F ⊆ S → i ∉ F →
    p.Realizes (A ∪ {x | ∃ j ∈ F, ∃ k, x = a j k}) (a i)

theorem IsIndepOn.mono_set (h : p.IsIndepOn A a S) (hTS : T ⊆ S) : p.IsIndepOn A a T :=
  fun i hi F hF hiF => h i (hTS hi) F (hF.trans hTS) hiF

theorem IsIndepOn.mono_base (h : p.IsIndepOn A a S) (hBA : B ⊆ A) : p.IsIndepOn B a S :=
  fun i hi F hF hiF => (h i hi F hF hiF).mono (Set.union_subset_union_left _ hBA)

/-- A member realizes the type over `A`. -/
theorem IsIndepOn.realizes (h : p.IsIndepOn A a S) {i : ι} (hi : i ∈ S) : p.Realizes A (a i) :=
  (h i hi ∅ (by simp) (by simp)).mono Set.subset_union_left

/-- The members of a Morley sequence of a generically stable type are independent. -/
theorem IsMorleyOn.isIndepOn [Finite α] [LinearOrder ι] (hp : p.IsGenericallyStableOver A)
    (ha : p.IsMorleyOn A a) : p.IsIndepOn A a Set.univ :=
  fun i _ F _ hiF => ha.realizes_finset hp F i hiF

/-- **A new independent member.** If the member `a i` realizes `p` over `A` and the members with
index in `S`, then it can be added to `S`. -/
theorem IsIndepOn.insert [Finite α] (hp : p.IsGenericallyStableOver A) (h : p.IsIndepOn A a S)
    {i : ι} (hi : ∀ F : Finset ι, ↑F ⊆ S → p.Realizes (A ∪ {x | ∃ j ∈ F, ∃ k, x = a j k}) (a i))
    (hiS : i ∉ S) : p.IsIndepOn A a (insert i S) := by
  classical
  intro j hj F hF hjF
  rcases Set.mem_insert_iff.1 hj with rfl | hjS
  · refine hi F fun x hx => ?_
    rcases Set.mem_insert_iff.1 (hF hx) with rfl | hxS
    · exact absurd hx hjF
    · exact hxS
  · by_cases hiF : i ∈ F
    · -- exchange `a i` and `a j`
      have hji : j ≠ i := fun h => hiS (h ▸ hjS)
      have hF' : (↑(F.erase i) : Set ι) ⊆ S := fun x hx => by
        have hx' := Finset.mem_erase.1 hx
        rcases Set.mem_insert_iff.1 (hF hx'.2) with rfl | hxS
        · exact absurd rfl hx'.1
        · exact hxS
      have h1 := h j hjS (F.erase i) hF' fun hx => hjF (Finset.mem_of_mem_erase hx)
      have h2 : p.Realizes ((A ∪ {x | ∃ j' ∈ F.erase i, ∃ k, x = a j' k}) ∪ Set.range (a j))
          (a i) := by
        refine (hi (Insert.insert j (F.erase i)) ?_).mono ?_
        · intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hjS
          · exact hF' hx
        · rintro x ((hx | ⟨j', hj', k, rfl⟩) | ⟨k, rfl⟩)
          · exact Or.inl hx
          · exact Or.inr ⟨j', Finset.mem_insert_of_mem hj', k, rfl⟩
          · exact Or.inr ⟨j, Finset.mem_insert_self _ _, k, rfl⟩
      have hA' : A ⊆ A ∪ {x | ∃ j' ∈ F.erase i, ∃ k, x = a j' k} := Set.subset_union_left
      refine ((hp.1.mono hA').realizes_union_range (hp.2.mono hA') h1 h2).mono ?_
      rintro x (hx | ⟨j', hj', k, rfl⟩)
      · exact Or.inl (Or.inl hx)
      · by_cases hj'i : j' = i
        · subst hj'i
          exact Or.inr ⟨k, rfl⟩
        · exact Or.inl (Or.inr ⟨j', Finset.mem_erase.2 ⟨hj'i, hj'⟩, k, rfl⟩)
    · refine h j hjS F (fun x hx => ?_) hjF
      rcases Set.mem_insert_iff.1 (hF hx) with rfl | hxS
      · exact absurd hx hiF
      · exact hxS

/-- Independence of a subfamily. -/
theorem IsIndepOn.comp {ι' : Type*} {e : ι' → ι} {S' : Set ι'} (h : p.IsIndepOn A a (e '' S'))
    (he : Set.InjOn e S') : p.IsIndepOn A (a ∘ e) S' := by
  classical
  intro i hi F hF hiF
  refine (h (e i) ⟨i, hi, rfl⟩ (F.image e) ?_ ?_).mono (Set.union_subset_union_right _ ?_)
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact ⟨j, hF hj, rfl⟩
  · intro hx
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hx
    exact hiF (he (hF hj) hi hji ▸ hj)
  · rintro x ⟨j, hj, k, rfl⟩
    exact ⟨e j, Finset.mem_image_of_mem e hj, k, rfl⟩

/-- Independence of a subfamily, read in the larger family. -/
theorem IsIndepOn.image {ι' : Type*} {e : ι' → ι} {S' : Set ι'} (h : p.IsIndepOn A (a ∘ e) S') :
    p.IsIndepOn A a (e '' S') := by
  classical
  rintro _ ⟨i, hi, rfl⟩ F hF hiF
  obtain ⟨F', hF', rfl⟩ := Finset.subset_set_image_iff.1 hF
  refine (h i hi F' hF' fun hx => hiF (Finset.mem_image_of_mem e hx)).mono
    (Set.union_subset_union_right _ ?_)
  rintro x ⟨j, hj, k, rfl⟩
  obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hj
  exact ⟨j', hj', k, rfl⟩

/-- Independence depends only on the type of the family over `A`. -/
theorem IsIndepOn.of_sameTypeOver (hp : p.IsInvariant A) {a' : ι → α → U}
    (h : L.SameTypeOver A (Function.uncurry a) (Function.uncurry a')) (ha : p.IsIndepOn A a S) :
    p.IsIndepOn A a' S := by
  classical
  intro i hi F hF hiF
  rw [realizes_iff_forall_fin]
  intro n φ c hc hφ
  have hk : ∀ k : Fin n, c k ∉ A → ∃ j ∈ F, ∃ y, c k = a' j y := fun k hk =>
    (hc k).resolve_left hk
  choose j hj y hy using hk
  let c' : Fin n → U := fun k => if h : c k ∈ A then c k else a (j k h) (y k h)
  have hcc : L.SameTypeOver A (Sum.elim (a i) c') (Sum.elim (a' i) c) := by
    refine SameTypeOver.of_forall_exists h ?_ fun d hd => Or.inr hd
    rintro (z | k)
    · exact Or.inl ⟨(i, z), rfl, rfl⟩
    · by_cases hkA : c k ∈ A
      · exact Or.inr ⟨by simp [c', hkA], by simp [c', hkA]⟩
      · exact Or.inl ⟨(j k hkA, y k hkA), by simp [c', hkA], by simp [hy k hkA]⟩
  have hc' : ∀ k, c' k ∈ A ∪ {x | ∃ j ∈ F, ∃ k, x = a j k} := by
    intro k
    by_cases hkA : c k ∈ A
    · exact Or.inl (by simp [c', hkA])
    · exact Or.inr ⟨j k hkA, hj k hkA, y k hkA, by simp [c', hkA]⟩
  have h1 : L.SameTypeOver A c' c := by
    have := SameType.comp hcc (Sum.map Sum.inr id)
    rwa [Sum.elim_comp_map, Sum.elim_comp_map] at this
  have h2 := ((ha i hi F hF hiF).realize_iff φ c' hc').1 ((hp.contains_iff φ h1).2 hφ)
  exact (hcc.realize_formula_iff φ).1 h2

/-- To realize a type over `A` and the entries of a family it is enough to realize it over `A` and
the entries of every finite subfamily. -/
theorem realizes_union_entries_of_forall_finset {β : Type*} {γ : Type*} {q : L.GlobalType U β}
    {b : β → U} {X : Set ι} {a : ι → γ → U}
    (h : ∀ F : Finset ι, ↑F ⊆ X → q.Realizes (A ∪ {x | ∃ j ∈ F, ∃ k, x = a j k}) b) :
    q.Realizes (A ∪ entries a X) b := by
  classical
  rw [realizes_iff_forall_fin]
  intro n φ c hc hφ
  have hk : ∀ k : Fin n, c k ∉ A → ∃ j ∈ X, ∃ y, a j y = c k := fun k hk =>
    (hc k).resolve_left hk
  choose j hj y hy using hk
  let F : Finset ι := Finset.univ.biUnion fun k : Fin n => if h : c k ∈ A then ∅ else {j k h}
  have hF : (↑F : Set ι) ⊆ X := by
    intro x hx
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
    by_cases hkA : c k ∈ A
    · simp [hkA] at hk
    · simp only [hkA, dite_false, Finset.mem_singleton] at hk
      exact hk ▸ hj k hkA
  refine ((h F hF).realize_iff φ c fun k => ?_).1 hφ
  by_cases hkA : c k ∈ A
  · exact Or.inl hkA
  · exact Or.inr ⟨j k hkA, Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k, by simp [hkA]⟩, y k hkA,
      (hy k hkA).symm⟩

/-- A member realizes the type over `A` and all other members of a subfamily. -/
theorem IsIndepOn.realizes_entries (h : p.IsIndepOn A a S) {i : ι} (hi : i ∈ S) {X : Set ι}
    (hX : X ⊆ S) (hiX : i ∉ X) : p.Realizes (A ∪ entries a X) (a i) :=
  realizes_union_entries_of_forall_finset fun F hF =>
    h i hi F (hF.trans hX) fun hiF => hiX (hF hiF)

/-- A realization of `p` over `A` and the members with index in `S` can be added to `S`. -/
theorem IsIndepOn.insert_of_realizes [Finite α] (hp : p.IsGenericallyStableOver A)
    (h : p.IsIndepOn A a S) {i : ι} (hi : p.Realizes (A ∪ entries a S) (a i)) (hiS : i ∉ S) :
    p.IsIndepOn A a (Insert.insert i S) :=
  h.insert hp (fun F hF => hi.mono (Set.union_subset_union_right _ (by
    rintro x ⟨j, hj, k, rfl⟩
    exact ⟨j, hF hj, k, rfl⟩))) hiS

/-- For an invariant type, whether `b` realizes it over `A` and `c` depends only on the type of
`(b, c)` over `A`. -/
theorem IsInvariant.realizes_union_range_of_sameTypeOver (hp : p.IsInvariant A) {β : Type}
    {b b' : α → U} {c c' : β → U} (h : L.SameTypeOver A (Sum.elim b c) (Sum.elim b' c'))
    (hb : p.Realizes (A ∪ Set.range c) b) : p.Realizes (A ∪ Set.range c') b' := by
  refine realizes_union_range_of_forall fun δ _ θ d hd hθ => ?_
  have hc : L.SameTypeOver A c c' := by
    have := SameType.comp h (Sum.map Sum.inr id)
    rwa [Sum.elim_comp_map, Sum.elim_comp_map] at this
  have h1 : p.Contains θ (Sum.elim c d) := (hp.contains_iff θ (hc.sumElim hd)).2 hθ
  have h2 := (hb.realize_iff θ (Sum.elim c d) (by
    rintro (i | i)
    · exact Or.inr ⟨i, rfl⟩
    · exact Or.inl (hd i))).1 h1
  have h3 := (h.sumElim hd).realize_formula_iff
    (θ.relabel (Sum.elim (fun x => .inl (.inl x)) (Sum.elim (fun x => .inl (.inr x)) .inr)))
  rw [Formula.realize_relabel, Formula.realize_relabel] at h3
  have e : ∀ (b₀ : α → U) (c₀ : β → U), Sum.elim (Sum.elim b₀ c₀) d ∘
      Sum.elim (fun x => .inl (.inl x)) (Sum.elim (fun x => .inl (.inr x)) .inr) =
      Sum.elim b₀ (Sum.elim c₀ d) := by
    intro b₀ c₀
    funext x
    rcases x with x | x | x <;> rfl
  rw [e, e] at h3
  exact h3.1 h2

/-- The first `n` members of two families that are independent over `A` have the same type over
`A`. -/
theorem IsIndepOn.sameTypeOver_of_lt [Finite α] {κ : Cardinal.{w}} (hU : L.IsSaturated κ U)
    (hκ : ℵ₀ < κ) (hA : #A < κ) (hp : p.IsInvariant A) {a b : ℕ → α → U} {n : ℕ}
    (ha : p.IsIndepOn A a {i | i < n}) (hb : p.IsIndepOn A b {i | i < n}) :
    L.SameTypeOver A (fun x : Fin n × α => a x.1 x.2) fun x => b x.1 x.2 := by
  classical
  -- every family that is independent on the first `n` indices begins a Morley sequence
  have key : ∀ a : ℕ → α → U, p.IsIndepOn A a {i | i < n} →
      ∃ a' : ℕ → α → U, p.IsMorleySequence A a' ∧ ∀ i < n, a' i = a i := by
    intro a ha
    have hfin : (entries a {i | i < n}).Finite := by
      rw [entries_eq_iUnion]
      have : Finite {i | i < n} := Set.finite_lt_nat n
      exact Set.finite_iUnion fun i => Set.finite_range _
    have hA' : #(A ∪ entries a {i | i < n} : Set U) < κ :=
      (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le hA (hfin.mk_lt_aleph0.trans hκ))
    obtain ⟨t, ht⟩ := exists_isMorleySequence hU hκ hA' p
    refine ⟨fun i => if i < n then a i else t (i - n), fun i => ?_, fun i hi => by simp [hi]⟩
    by_cases hi : i < n
    · simp only [hi, ite_true]
      refine (ha i hi (Finset.range i) (fun j hj => (Finset.mem_range.1 hj).trans hi)
        (by simp)).mono (Set.union_subset_union_right _ ?_)
      rintro x ⟨j, hj, k, rfl⟩
      exact ⟨j, Finset.mem_range.2 hj, k, by simp [hj.trans hi]⟩
    · simp only [hi, ite_false]
      refine (ht (i - n)).mono ?_
      rintro x (hx | ⟨j, hj, k, rfl⟩)
      · exact Or.inl (Or.inl hx)
      · by_cases hjn : j < n
        · exact Or.inl (Or.inr ⟨j, hjn, k, by simp [hjn]⟩)
        · exact Or.inr ⟨j - n, by omega, k, by simp [hjn]⟩
  obtain ⟨a', ha', haa⟩ := key a ha
  obtain ⟨b', hb', hbb⟩ := key b hb
  have := SameType.comp (hp.sameTypeOver_of_isMorleySequence ha' hb')
    (Sum.map (fun x : Fin n × α => ((x.1 : ℕ), x.2)) id)
  rw [Sum.elim_comp_map, Sum.elim_comp_map, Function.comp_id] at this
  have hx : (fun x : Fin n × α => a x.1 x.2) =
      Function.uncurry a' ∘ fun x : Fin n × α => ((x.1 : ℕ), x.2) :=
    funext fun x => congrFun (haa x.1 x.1.2).symm x.2
  have hy : (fun x : Fin n × α => b x.1 x.2) =
      Function.uncurry b' ∘ fun x : Fin n × α => ((x.1 : ℕ), x.2) :=
    funext fun x => congrFun (hbb x.1 x.1.2).symm x.2
  rw [hx, hy]
  exact this

/-- Two independent families with the same finite index type have the same type over `A`. -/
theorem IsIndepOn.sameTypeOver [Finite α] [Finite ι] {κ : Cardinal.{w}}
    (hU : L.IsSaturated κ U) (hκ : ℵ₀ < κ) (hA : #A < κ) (hp : p.IsInvariant A)
    {a b : ι → α → U} (ha : p.IsIndepOn A a Set.univ) (hb : p.IsIndepOn A b Set.univ) :
    L.SameTypeOver A (Function.uncurry a) (Function.uncurry b) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [show Function.uncurry a = Function.uncurry b from funext fun x => isEmptyElim x.1]
    exact SameTypeOver.refl _ _
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let e' : ℕ → ι := fun i => if h : i < n then e.symm ⟨i, h⟩ else i₀
  have he' : Set.InjOn e' {i | i < n} := by
    intro i hi j hj hij
    have hi' : i < n := hi
    have hj' : j < n := hj
    simp only [e', hi', hj', dite_true] at hij
    exact Fin.mk.inj (e.symm.injective hij)
  have key := IsIndepOn.sameTypeOver_of_lt hU hκ hA hp
    (IsIndepOn.comp (ha.mono_set (Set.subset_univ _)) he')
    (IsIndepOn.comp (hb.mono_set (Set.subset_univ _)) he')
  have := SameType.comp key (Sum.map (fun z : ι × α => (e z.1, z.2)) id)
  rw [Sum.elim_comp_map, Sum.elim_comp_map, Function.comp_id] at this
  have hx : ∀ c : ι → α → U, (fun x : Fin n × α => (c ∘ e') x.1 x.2) ∘
      (fun z : ι × α => (e z.1, z.2)) = Function.uncurry c := by
    intro c
    funext z
    simp [e', Function.uncurry]
  rw [hx a, hx b] at this
  exact this

/-- In an indiscernible sequence whose first `t` members are independent, any `t` members are
independent. -/
theorem IsIndepOn.of_isIndiscernibleSeq (hp : p.IsInvariant A) {u : ℕ → α → U}
    (hu : L.IsIndiscernibleSeq A u) {t : ℕ} (h : p.IsIndepOn A u {i | i < t}) {K : Finset ℕ}
    (hK : K.card ≤ t) : p.IsIndepOn A u ↑K := by
  classical
  let f : Fin K.card → ℕ := K.orderEmbOfFin rfl
  let g : Fin K.card → ℕ := fun i => i
  have hf : StrictMono f := (K.orderEmbOfFin rfl).strictMono
  have hg : StrictMono g := fun i j hij => hij
  have h1 : p.IsIndepOn A (u ∘ g) Set.univ := by
    refine IsIndepOn.comp (h.mono_set ?_) (fun i _ j _ hij => Fin.ext hij)
    rintro _ ⟨i, -, rfl⟩
    exact lt_of_lt_of_le i.2 hK
  have h2 : p.IsIndepOn A (u ∘ f) Set.univ :=
    h1.of_sameTypeOver hp (show L.SameTypeOver A (Function.uncurry (u ∘ g))
      (Function.uncurry (u ∘ f)) from hu.sameTypeOver (e := g) (e' := f)
      fun j j' => by rw [hf.lt_iff_lt, hg.lt_iff_lt])
  have h3 := h2.image
  rwa [Set.image_univ, Finset.range_orderEmbOfFin] at h3

/-- **A definable type and a finitely satisfiable type commute**, for a type over a set. If `p` is
definable over `M`, the tuple `b` realizes `p` over `M` and `z`, and the type of `w` over `M`,
`b` and `z` is finitely satisfiable in `M`, then `b` realizes `p` over `M`, `z` and `w`. -/
theorem IsDefinableOver.realizes_union_of_finitelySatisfiable [Finite α] {M C : Set U}
    {γ : Type} [Finite γ] (hp : p.IsDefinableOver M) {b : α → U} {w : γ → U}
    (hb : p.Realizes (M ∪ C) b)
    (hw : ∀ (δ : Type) [Finite δ] (φ : L.Formula (γ ⊕ δ)) (d : δ → U),
      (∀ i, d i ∈ M ∪ C ∪ Set.range b) → φ.Realize (Sum.elim w d) →
        ∃ m : γ → U, (∀ i, m i ∈ M) ∧ φ.Realize (Sum.elim m d)) :
    p.Realizes (M ∪ C ∪ Set.range w) b := by
  classical
  refine realizes_union_range_of_forall fun δ _ θ d hd hθ => ?_
  obtain ⟨m, ψ, e, he, hψ⟩ := hp.exists_formula θ
  by_contra hcon
  -- the formula about `w` that says that `θ` belongs to `p` but is false for `b`
  let χ : L.Formula (γ ⊕ ((δ ⊕ Fin m) ⊕ α)) :=
    ψ.relabel (Sum.elim (Sum.elim (fun x => .inl x) fun z => .inr (.inl (.inl z)))
      fun z => .inr (.inl (.inr z))) ⊓
    (θ.relabel (Sum.elim (fun x => .inr (.inr x))
      (Sum.elim (fun x => .inl x) fun z => .inr (.inl (.inl z))))).not
  have hχ : ∀ w' : γ → U, χ.Realize (Sum.elim w' (Sum.elim (Sum.elim d e) b)) ↔
      ψ.Realize (Sum.elim (Sum.elim w' d) e) ∧ ¬ θ.Realize (Sum.elim b (Sum.elim w' d)) := by
    intro w'
    simp only [χ, Formula.realize_inf, Formula.realize_not, Formula.realize_relabel]
    refine and_congr (iff_of_eq (congrArg _ ?_)) (not_congr (iff_of_eq (congrArg _ ?_)))
    · funext x
      rcases x with (x | x) | x <;> rfl
    · funext x
      rcases x with x | x | x <;> rfl
  obtain ⟨w', hw', h1⟩ := hw _ χ (Sum.elim (Sum.elim d e) b) (by
    rintro ((i | i) | i)
    · exact Or.inl (hd i)
    · exact Or.inl (Or.inl (he i))
    · exact Or.inr ⟨i, rfl⟩) ((hχ w).2 ⟨(hψ _).1 hθ, hcon⟩)
  obtain ⟨h2, h3⟩ := (hχ w').1 h1
  exact h3 ((hb.realize_iff θ (Sum.elim w' d) (by
    rintro (i | i)
    · exact Or.inl (hw' i)
    · exact hd i)).1 ((hψ _).2 h2))

end FirstOrder.Language.GlobalType
