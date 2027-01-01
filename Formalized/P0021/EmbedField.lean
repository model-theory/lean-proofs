module

public import Formalized.P0021.Codes
public import Formalized.P0021.Kinds
public import Formalized.P0021.Vanishing
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Embeddings into powers of the field

Let `M` be a sort of the algebraically closed valued field `K` such that no infinite definable
subset of `M` is related to the residue field, to `K/O` or to the value group (`P0021.NoKinds`).
Then `M` has a definable embedding into a power of `K` (`P0021.exists_embedding_K`). This is the
first case of Theorem 1.2 (i) of the paper.

An element `w` of `M` is represented by a definable set `[w]` of tuples. For every set `J` of
coordinates such that the projection of `[w]` to these coordinates does not contain a box, there is
a canonical polynomial in the variables in `J` that vanishes on `[w]`. The coefficients of these
polynomials give a definable map from `M` to a power of `K` (`P0021.vanCode`). Its fibres are finite
(`P0021.exists_encard_fiber_le`): let `J` be a maximal set of coordinates such that the projection
of `[w]` contains a box. If the polynomials are given, then for almost every tuple `y` of
coordinates in `J` there are only finitely many `w` such that `y` can be completed to an element of
`[w]`. So the claim follows from `P0021.NoKinds.exists_encard_box_le`.

By finite definable choice there is a definable finite set of tuples that contains representatives
of all elements of the fibre. So every `w` has a definable finite set of representatives, and we can
use a code of this finite set.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u

namespace P0021

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K]

variable {M : Type*} [PlotSpace valLang K M] [IsSort valLang K M]

/-! ### Finite representatives -/

/-- If there is a definable map from `M` to a power of `K` with finite fibres of bounded size, then
there is a definable embedding of `M` into a power of `K`. -/
theorem exists_embedding_of_finite_fibers {E : Type} [Finite E] {p : M → E → K} (hp : Def[K] p)
    {N : ℕ} (hN : ∀ u, {w | p w = u}.encard ≤ N) :
    ∃ (n : ℕ) (e : M → Fin n → K), Function.Injective e ∧ Def[K] e := by
  obtain ⟨n, π, hπ, hπ'⟩ := IsSort.exists_param valLang K M
  -- tuples of representatives of all elements of a fibre
  let S (u : E → K) : Set (Fin N × Fin n → K) := {X | (∃ w, p w = u) ∧
    ∀ w, p w = u ↔ ∃ l, π (fun i => X (l, i)) = w}
  have hS : Def[K] S := by
    refine .ofPred (.and (.exists_sort (.eq_sort (hp.comp .snd) (by fun_prop))) (.forall_sort
      (.iff (.eq_sort (hp.comp .snd) (by fun_prop)) (.exists_finite fun l => .eq_sort (hπ'.comp
        (g := fun x : ((E → K) × (Fin N × Fin n → K)) × M => fun i => x.1.2 (l, i)) (by fun_prop))
          (by fun_prop)))))
  have hSne (w : M) : (S (p w)).Nonempty := by
    -- enumerate the fibre
    have hfin := finite_of_encard_le_coe (hN (p w))
    have hcard : hfin.toFinset.card ≤ N := by
      have h := hN (p w)
      rw [← hfin.coe_toFinset, encard_coe_eq_coe_finsetCard] at h
      exact_mod_cast h
    obtain ⟨f, hf⟩ : ∃ f : Fin N → M, range f = {w' | p w' = p w} := by
      obtain ⟨e⟩ : Nonempty (hfin.toFinset ↪ Fin N) := by
        refine Function.Embedding.nonempty_of_card_le ?_
        simpa using hcard
      have : Nonempty hfin.toFinset := ⟨⟨w, hfin.mem_toFinset.2 rfl⟩⟩
      refine ⟨fun l => (Function.invFun e l : hfin.toFinset), ?_⟩
      ext w'
      constructor
      · rintro ⟨l, rfl⟩
        exact hfin.mem_toFinset.1 (Function.invFun e l).2
      · intro hw'
        exact ⟨e ⟨w', hfin.mem_toFinset.2 hw'⟩,
          congrArg Subtype.val (Function.leftInverse_invFun e.injective _)⟩
    choose x hx using fun l => hπ (f l)
    refine ⟨fun q => x q.1 q.2, ⟨w, rfl⟩, fun w' => ?_⟩
    simp only [hx]
    exact (Set.ext_iff.1 hf w').symm
  obtain ⟨A, hA, hA'⟩ := exists_finite_choice hS
  -- the representatives of `w` that belong to one of the chosen tuples
  let C (w : M) : Set (Fin n → K) := {x | π x = w ∧ ∃ X l, X ∈ A (p w) ∧ (fun i => X (l, i)) = x}
  have hC : Def[K] C := by
    refine .ofPred (.and (.eq_sort (hπ'.comp .snd) .fst) (.exists_sort (.exists_finite fun l =>
      .and (.mem (hA.comp (hp.comp (.comp .fst .fst))) .snd) (.eq_sort (by fun_prop)
        (by fun_prop)))))
  have hCfin (w) : (C w).Finite := by
    refine ((finite_iUnion fun l : Fin N => (hA' (p w)).2.1.image fun X i => X (l, i))).subset ?_
    rintro x ⟨-, X, l, hX, rfl⟩
    exact mem_iUnion.2 ⟨l, X, hX, rfl⟩
  have hCne (w) : (C w).Nonempty := by
    obtain ⟨X, hX⟩ := (hA' (p w)).2.2 (hSne w)
    obtain ⟨l, hl⟩ := (((hA' (p w)).1 hX).2 w).1 rfl
    exact ⟨_, hl, X, l, hX, rfl⟩
  obtain ⟨N', hN'⟩ := exists_infinite_or_encard_le hC
  obtain ⟨m, q, hq, hq'⟩ := exists_code (F := K) (by fun_prop) (by fun_prop) hC
    fun w => (hN' w).resolve_left (not_infinite.2 (hCfin w))
  refine ⟨m, q, fun w w' h => ?_, hq⟩
  obtain ⟨x, hx, hx'⟩ := hq' w w' h (hCne w)
  exact hx.1.symm.trans hx'.1

/-! ### The canonical polynomials -/

section VanCode

variable {n : ℕ} (π : (Fin n → K) → M)

/-- The polynomials in the variables in `J`, of degree at most `d` in every variable, that vanish at
all representatives of `w`. -/
def van (J : Finset (Fin n)) (d : ℕ) (w : M) : Set ((Fin n → Fin (d + 1)) → K) :=
  {c | SuppIn J c ∧ ∀ x, π x = w → pol c x = 0}

open Classical in
/-- The canonical polynomial that vanishes at all representatives of `w`, if there is one that is
not zero. -/
noncomputable def vanCode (J : Finset (Fin n)) (d : ℕ) (w : M) : (Fin n → Fin (d + 1)) → K :=
  if h : ∃ c, c ∈ canonical (van π J d w) then h.choose else 0

omit [ValuedField K] [IsAlgClosed K] [PlotSpace valLang K M] [IsSort valLang K M] in
theorem sub_mem_van {J : Finset (Fin n)} {d : ℕ} {w : M} {c c' : (Fin n → Fin (d + 1)) → K}
    (hc : c ∈ van π J d w) (hc' : c' ∈ van π J d w) : c - c' ∈ van π J d w :=
  ⟨fun ν hν => by simp [hc.1 ν hν, hc'.1 ν hν], fun x hx => by
    rw [pol_sub, hc.2 x hx, hc'.2 x hx, sub_zero]⟩

omit [ValuedField K] [IsAlgClosed K] [PlotSpace valLang K M] [IsSort valLang K M] in
theorem smul_mem_van {J : Finset (Fin n)} {d : ℕ} {w : M} (a : K) {c : (Fin n → Fin (d + 1)) → K}
    (hc : c ∈ van π J d w) : a • c ∈ van π J d w :=
  ⟨fun ν hν => by simp [hc.1 ν hν], fun x hx => by rw [pol_smul, hc.2 x hx, mul_zero]⟩

omit [ValuedField K] [IsAlgClosed K] [PlotSpace valLang K M] [IsSort valLang K M] in
/-- If a polynomial that is not zero vanishes at the representatives of `w`, then the canonical
polynomial vanishes there and is not zero. -/
theorem vanCode_mem {J : Finset (Fin n)} {d : ℕ} {w : M} (h : ∃ c ∈ van π J d w, c ≠ 0) :
    vanCode π J d w ∈ van π J d w ∧ vanCode π J d w ≠ 0 := by
  have h₁ := exists_mem_canonical (fun a c hc => smul_mem_van π a hc) h
  have h₂ : vanCode π J d w ∈ canonical (van π J d w) := by
    rw [vanCode, dite_eq_left h₁]
    exact h₁.choose_spec
  refine ⟨h₂.1, fun h₀ => ?_⟩
  obtain ⟨-, i, ⟨hi, -⟩, -⟩ := h₂
  rw [h₀] at hi
  exact zero_ne_one hi

omit [IsAlgClosed K] in
theorem def_vanCode {π : (Fin n → K) → M} (hπ : Def[K] π) (J : Finset (Fin n)) (d : ℕ) :
    Def[K] (vanCode π J d) := by
  have hV : Def[K] (van π J d) := by
    refine .ofPred (.and ?_ (.forall_sort (.imp (.eq_sort (hπ.comp .snd) (by fun_prop))
      (by fun_prop))))
    unfold SuppIn
    fun_prop
  have hcan : Def[K] fun q : M × ((Fin n → Fin (d + 1)) → K) =>
      q.2 ∈ canonical (van π J d q.1) := by
    unfold canonical
    fun_prop
  have hcan' : Def[K] fun q : M × ((Fin n → Fin (d + 1)) → K) =>
      ∃ c, c ∈ canonical (van π J d q.1) :=
    .exists_sort (P := fun (q : M × ((Fin n → Fin (d + 1)) → K)) c =>
      c ∈ canonical (van π J d q.1)) (hcan.comp (g := fun x : (M × ((Fin n → Fin (d + 1)) → K)) ×
        ((Fin n → Fin (d + 1)) → K) => (x.1.1, x.2)) (by fun_prop))
  refine .of_graph_sort ((congrArg Def[K] (funext fun q => propext ?_)).mp (.or hcan
    (.and (.not hcan') (.eq_sort .snd (.const_sort 0)))))
  by_cases h : ∃ c, c ∈ canonical (van π J d q.1)
  · have h₁ : vanCode π J d q.1 ∈ canonical (van π J d q.1) := by
      rw [vanCode, dite_eq_left h]
      exact h.choose_spec
    constructor
    · rintro (h₂ | ⟨h₂, -⟩)
      · exact canonical_unique (fun c hc c' hc' => sub_mem_van π hc hc') h₁ h₂
      · exact (h₂ h).elim
    · intro h₂
      exact .inl (h₂ ▸ h₁)
  · have h₁ : vanCode π J d q.1 = 0 := dite_eq_right h
    rw [h₁]
    constructor
    · rintro (h₂ | ⟨-, h₂⟩)
      · exact (h ⟨_, h₂⟩).elim
      · exact h₂.symm
    · exact fun h₂ => .inr ⟨h, h₂.symm⟩

omit [IsAlgClosed K] in
@[fun_prop]
theorem def_update {X : Type*} [PlotSpace valLang K X] {f : X → Fin n → K} {g : X → K}
    (hf : Def[K] f) (hg : Def[K] g) (i : Fin n) :
    Def[K] fun x => Function.update (f x) i (g x) := by
  refine .pi fun j => ?_
  by_cases hj : j = i
  · subst hj
    simpa using hg
  · simp only [Function.update_of_ne hj]
    fun_prop

/-- The points `y` such that a representative of `w` has the coordinates in `J` in common with `y`,
where the other coordinates satisfy nontrivial equations with the coefficients `u`. -/
def compl (J : Finset (Fin n)) {d : ℕ} (u : Finset (Fin n) × (Fin n → Fin (d + 1)) → K) (w : M) :
    Set (Fin n → K) :=
  {y | ∃ x, π x = w ∧ (∀ j, j ∈ J → x j = y j) ∧ ∀ i, i ∉ J →
    SuppIn (insert i J) (fun ν => u (insert i J, ν)) ∧ pol (fun ν => u (insert i J, ν)) x = 0 ∧
      ∃ t, pol (fun ν => u (insert i J, ν)) (Function.update x i t) ≠ 0}

omit [PlotSpace valLang K M] [IsSort valLang K M] in
/-- Every point belongs to a bounded number of the sets `compl J u w`. -/
theorem exists_encard_compl_le (J : Finset (Fin n)) (d : ℕ) : ∃ N : ℕ,
    ∀ (u : Finset (Fin n) × (Fin n → Fin (d + 1)) → K) (y : Fin n → K),
      {w | y ∈ compl π J u w}.encard ≤ N := by
  -- the possible representatives
  let X (q : (Finset (Fin n) × (Fin n → Fin (d + 1)) → K) × (Fin n → K)) : Set (Fin n → K) :=
    {x | (∀ j, j ∈ J → x j = q.2 j) ∧ ∀ i, i ∉ J →
      SuppIn (insert i J) (fun ν => q.1 (insert i J, ν)) ∧
        pol (fun ν => q.1 (insert i J, ν)) x = 0 ∧
          ∃ t, pol (fun ν => q.1 (insert i J, ν)) (Function.update x i t) ≠ 0}
  have hX : Def[K] X := by
    refine .ofPred (.and (by fun_prop) (.forall_finite fun i => .imp (.const_prop _) (.and ?_
      (by fun_prop))))
    unfold SuppIn
    fun_prop
  have hfin (q) : (X q).Finite := by
    rcases (X q).eq_empty_or_nonempty with h | ⟨x₀, hx₀, hx₀'⟩
    · rw [h]
      exact finite_empty
    have hupd {x : Fin n → K} (hx : x ∈ X q) {i : Fin n} (hi : i ∉ J) (t : K) :
        pol (fun ν => q.1 (insert i J, ν)) (Function.update x i t) =
          pol (fun ν => q.1 (insert i J, ν)) (Function.update q.2 i t) := by
      refine (hx.2 i hi).1.pol_eq fun j hj => ?_
      by_cases hji : j = i
      · subst hji
        simp
      · rw [Function.update_of_ne hji, Function.update_of_ne hji]
        exact hx.1 j ((Finset.mem_insert.1 hj).resolve_left hji)
    have hR (i : Fin n) : ({t | i ∈ J ∧ t = q.2 i} ∪
        {t | i ∉ J ∧ pol (fun ν => q.1 (insert i J, ν)) (Function.update q.2 i t) = 0}).Finite := by
      refine ((finite_singleton (q.2 i)).subset (by rintro t ⟨-, ht⟩; exact ht)).union ?_
      by_cases hi : i ∈ J
      · exact finite_empty.subset fun t ht => ht.1 hi
      · refine (finite_update_eq_zero _ q.2 i ?_).subset (by rintro t ⟨-, ht⟩; exact ht)
        obtain ⟨t, ht⟩ := (hx₀' i hi).2.2
        exact ⟨t, by rwa [← hupd ⟨hx₀, hx₀'⟩ hi]⟩
    refine (Finite.pi' hR).subset fun x hx i => ?_
    by_cases hi : i ∈ J
    · exact .inl ⟨hi, hx.1 i hi⟩
    · refine .inr ⟨hi, ?_⟩
      rw [← hupd hx hi, Function.update_eq_self]
      exact (hx.2 i hi).2.1
  obtain ⟨N, hN⟩ := exists_infinite_or_encard_le hX
  refine ⟨N, fun u y => ?_⟩
  refine le_trans (encard_le_encard ?_) ((encard_image_le π (X (u, y))).trans
    ((hN (u, y)).resolve_left (not_infinite.2 (hfin _))))
  rintro w ⟨x, rfl, hx⟩
  exact ⟨x, hx, rfl⟩

/-- **The fibres are finite.** Let `π` be a definable map from `K ^ n` onto `M`. If `M` has no
infinite definable subset that is related to the residue field, to `K/O` or to the value group, then
the coefficients of the canonical polynomials define a map from `M` to a power of `K` whose fibres
have a bounded number of elements. -/
theorem exists_encard_fiber_le (hM : NoKinds K M) {π : (Fin n → K) → M}
    (hπ : Function.Surjective π) (hπ' : Def[K] π) : ∃ d N : ℕ,
      ∀ u : Finset (Fin n) × (Fin n → Fin (d + 1)) → K,
        {w | (fun x => vanCode π x.1 d w x.2) = u}.encard ≤ N := by
  classical
  obtain ⟨d, hd⟩ := exists_vanishing_all (S := fun s : Fin n → K => {x | π x = π s})
    (.ofPred (.eq_sort (hπ'.comp .snd) (hπ'.comp .fst)))
  have hvan (J : Finset (Fin n)) (w : M) (h : ¬ BoxOn J {x | π x = w}) :
      vanCode π J d w ∈ van π J d w ∧ vanCode π J d w ≠ 0 := by
    obtain ⟨s, rfl⟩ := hπ w
    obtain ⟨p, hp, hpJ, hp'⟩ := hd J s h
    exact vanCode_mem π ⟨p, ⟨hpJ, hp'⟩, hp⟩
  -- the bounds for the sets `J` of coordinates
  have hbound (J : Finset (Fin n)) : ∃ N : ℕ,
      ∀ u : Finset (Fin n) × (Fin n → Fin (d + 1)) → K,
        {w | HasBox (compl π J u w)}.encard ≤ N := by
    obtain ⟨N, hN⟩ := exists_encard_compl_le π J d
    refine hM.exists_encard_box_le n (S := fun u w => compl π J u w) ?_ hN
    refine .ofPred (.exists_sort (.and (.eq_sort (hπ'.comp .snd) (by fun_prop)) (.and
      (by fun_prop) (.forall_finite fun i => .imp (.const_prop _) (.and ?_ (by fun_prop))))))
    unfold SuppIn
    fun_prop
  choose N hN using hbound
  refine ⟨d, ∑ J, N J, fun u => ?_⟩
  have h₁ : {w | (fun x => vanCode π x.1 d w x.2) = u} ⊆
      ⋃ J ∈ (Finset.univ : Finset (Finset (Fin n))), {w | HasBox (compl π J u w)} := by
    rintro w rfl
    -- a maximal set of coordinates such that the projection contains a box
    obtain ⟨J, hJ, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun J => BoxOn J {x | π x = w}) Finset.card (by
        obtain ⟨s, hs⟩ := hπ w
        exact ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, 1, one_ne_zero, fun y _ =>
          ⟨s, hs, fun j hj => (Finset.notMem_empty j hj).elim⟩⟩⟩)
    obtain ⟨a, ρ, hρ, ha⟩ := (Finset.mem_filter.1 hJ).2
    have hJ' (i : Fin n) (hi : i ∉ J) : ¬ BoxOn (insert i J) {x | π x = w} := fun h => by
      have := hmax _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      rw [Finset.card_insert_of_notMem hi] at this
      omega
    -- a smaller box in which the polynomials are not zero
    obtain ⟨a', ha', hne⟩ := exists_ne_zero_near
      (fun i : {i // i ∉ J} => vanCode π (insert i.1 J) d w) (fun i => (hvan _ w (hJ' i i.2)).2)
      a hρ
    obtain ⟨ρ', hρ', hv⟩ := exists_near_v_pol_eq
      (fun i : {i // i ∉ J} => vanCode π (insert i.1 J) d w) a' hne
    refine mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ J)) ⟨a', min ρ ρ', ?_, fun y hy => ?_⟩
    · rcases min_choice ρ ρ' with h | h <;> rw [h]
      · exact hρ
      · exact hρ'
    obtain ⟨x, hx, hxy⟩ := ha y fun j _ => by
      have h₂ : y j - a j = (y j - a' j) + (a' j - a j) := by ring
      rw [h₂]
      exact v.map_add_lt ((hy j).trans_le (min_le_left _ _)) (ha' j)
    refine ⟨x, hx, hxy, fun i hi => ?_⟩
    obtain ⟨⟨h₃, h₄⟩, -⟩ := hvan _ w (hJ' i hi)
    refine ⟨h₃, h₄ x hx, y i, fun h₅ => ?_⟩
    have h₆ : pol (vanCode π (insert i J) d w) (Function.update x i (y i)) =
        pol (vanCode π (insert i J) d w) y := h₃.pol_eq fun j hj => by
      by_cases hji : j = i
      · subst hji
        simp
      · rw [Function.update_of_ne hji]
        exact hxy j ((Finset.mem_insert.1 hj).resolve_left hji)
    have h₇ := hv y (fun j => (hy j).trans_le (min_le_right _ _)) ⟨i, hi⟩
    rw [← h₆, show pol (vanCode π (insert i J) d w) (Function.update x i (y i)) = 0 from h₅,
      map_zero] at h₇
    exact v_ne_zero (hne ⟨i, hi⟩) h₇.symm
  refine (encard_le_encard h₁).trans ((Finset.set_encard_biUnion_le _ _).trans ?_)
  push_cast
  exact Finset.sum_le_sum fun J _ => hN J u

end VanCode

/-- **Embeddings into a power of the field.** Let `M` be a sort of `K` such that no infinite
definable subset of `M` is covered by the residue field or is in a finite-to-finite correspondence
with a subset of a power of `K/O` or of the value group. Then there is a definable embedding of `M`
into a power of `K`. -/
theorem exists_embedding_K (hM : NoKinds K M) :
    ∃ (n : ℕ) (e : M → Fin n → K), Function.Injective e ∧ Def[K] e := by
  obtain ⟨n, π, hπ, hπ'⟩ := IsSort.exists_param valLang K M
  obtain ⟨d, N, hN⟩ := exists_encard_fiber_le hM hπ hπ'
  refine exists_embedding_of_finite_fibers (.pi fun x => ?_) hN
  have := def_vanCode hπ' x.1 d
  fun_prop

end P0021
