module

public import Formalized.Common.SameType
public import Formalized.P0062.Structure
public import Formalized.Vendor.TauCeti.ModelTheory.ModelCompleteness
import Mathlib.Data.Set.Card

/-!
# The theory of the generic graphs with orientations

We show that the class of the graphs with an orientation for every point has the local extension
property. So it has a model completion `P0062.theory`, and this theory has quantifier elimination.

The point is the extension of a graph with orientations `F` on `M` by a new point `p` whose
orientation is prescribed on a finite set `Y` of vertices. Let all other vertices `v` send an edge
to `up v`. Then only the edges `{y, up y}` with `y ∈ Y` and `up y ∉ Y` still need an orientation.
The vertex `up y` has one more edge that may leave it, and this can be the edge to `y`, if `y` is
the only element of `Y` with this vertex `up y`. This can be achieved by a larger choice of the
finite set `Y` (`P0062.exists_finite_superset_injOn`).

* `P0062.exists_orientation`: the extension of one orientation that is prescribed on a set.
* `P0062.Orientations.exists_extension`: the extension of a graph with orientations by finitely many
  points.
* `P0062.localExtensionProperty_isOriented`: the local extension property.
* `P0062.theory`, `P0062.isModelCompletionOf_theory`: the model completion.
* `P0062.Orientations.exists_model`: every graph with orientations embeds into that of a model.
* `P0062.sameType_of_partialOn`: the type of a tuple in a model depends only on the graph with
  orientations that it generates.
-/

@[expose] public noncomputable section

open FirstOrder Language Structure Set

namespace P0062

/-! ### Two lemmas on functions -/

/-- Let `A` be closed under the function `up`, and let `S` be a finite subset of `A`. Then there is
a finite set `Y` between `S` and `A` such that `up` is injective on the set of those elements of `Y`
that it maps out of `Y`. (If `x ≠ y` are mapped to the same element outside of `S`, then add this
element to `S`. This makes the number of the elements that are mapped out of the set smaller.) -/
theorem exists_finite_superset_injOn {X : Type*} (up : X → X) {A S : Set X}
    (hA : ∀ x ∈ A, up x ∈ A) (hS : S.Finite) (hSA : S ⊆ A) :
    ∃ Y : Set X, Y.Finite ∧ S ⊆ Y ∧ Y ⊆ A ∧
      ∀ x ∈ Y, ∀ y ∈ Y, up x ∉ Y → up x = up y → x = y := by
  induction hn : {x ∈ S | up x ∉ S}.ncard using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  by_cases h : ∀ x ∈ S, ∀ y ∈ S, up x ∉ S → up x = up y → x = y
  · exact ⟨S, hS, subset_rfl, hSA, h⟩
  push Not at h
  obtain ⟨x, hx, y, hy, hxS, hxy, hne⟩ := h
  have hfin : {z ∈ S | up z ∉ S}.Finite := hS.subset (sep_subset _ _)
  have hsub : {z ∈ insert (up x) S | up z ∉ insert (up x) S} ⊆
      insert (up x) (({z ∈ S | up z ∉ S} \ {x}) \ {y}) := by
    rintro z ⟨rfl | hz, hz'⟩
    · exact mem_insert _ _
    · refine .inr ⟨⟨⟨hz, fun h => hz' (.inr h)⟩, ?_⟩, ?_⟩
      · rintro rfl
        exact hz' (mem_insert _ _)
      · rintro rfl
        exact hz' (.inl hxy.symm)
  have hlt : {z ∈ insert (up x) S | up z ∉ insert (up x) S}.ncard < n := by
    have h₁ := ncard_le_ncard hsub (((hfin.subset sdiff_subset).subset sdiff_subset).insert _)
    have h₂ := ncard_insert_le (up x) (({z ∈ S | up z ∉ S} \ {x}) \ {y})
    have h₃ := ncard_sdiff_singleton_add_one (s := {z ∈ S | up z ∉ S}) (a := x) ⟨hx, hxS⟩ hfin
    have h₄ := ncard_sdiff_singleton_add_one (s := {z ∈ S | up z ∉ S} \ {x}) (a := y)
      ⟨⟨hy, hxy ▸ hxS⟩, hne.symm⟩ (hfin.subset sdiff_subset)
    omega
  obtain ⟨Y, hY, hSY, hYA, hinj⟩ :=
    ih _ hlt (hS.insert (up x)) (insert_subset (hA x (hSA hx)) hSA) rfl
  exact ⟨Y, hY, (subset_insert _ _).trans hSY, hYA, hinj⟩

/-- **The extension of one orientation.** Consider the graph with the edges `{x, up x}` on `X`. Let
`D` be a set of vertices, and let the ends `o i x` of the edges that leave `x` be prescribed for
some elements `x` of `D`, namely for those in `P i`. Suppose that all edges between vertices in `D`
are oriented by these values, and that `up` is injective on the set of those elements of `D` that it
maps out of `D`. Then the prescribed values belong to an orientation of the whole graph in which at
most two edges leave a vertex. -/
theorem exists_orientation {X : Type*} (up : X → X) (D : Set X) (P : Bool → Set X)
    (o : Bool → X → X) (hP : ∀ i, P i ⊆ D)
    (hinj : ∀ x ∈ D, ∀ y ∈ D, up x ∉ D → up x = up y → x = y)
    (ho : ∀ x ∈ D, up x ∈ D → up x = x ∨ (∃ i, x ∈ P i ∧ o i x = up x) ∨
      ∃ i, up x ∈ P i ∧ o i (up x) = x) :
    ∃ o' : Bool → X → X, (∀ i, ∀ x ∈ P i, o' i x = o i x) ∧
      ∀ x, up x = x ∨ (∃ i, o' i x = up x) ∨ ∃ i, o' i (up x) = x := by
  classical
  -- Outside of `D`, one edge leads from `x` to `up x`, and the other one to an element `y` of `D`
  -- with `up y = x`, if there is one.
  refine ⟨fun i x => if x ∈ P i then o i x else
    if h : x ∉ D ∧ i = true ∧ ∃ y ∈ D, up y = x then h.2.2.choose else up x,
    fun i x hx => ite_eq_left hx, fun x => ?_⟩
  by_cases hx : x ∈ D
  · by_cases hux : up x ∈ D
    · rcases ho x hx hux with h | ⟨i, hi, h⟩ | ⟨i, hi, h⟩
      · exact .inl h
      · exact .inr (.inl ⟨i, (ite_eq_left hi).trans h⟩)
      · exact .inr (.inr ⟨i, (ite_eq_left hi).trans h⟩)
    · refine .inr (.inr ⟨true, ?_⟩)
      have h : up x ∉ D ∧ true = true ∧ ∃ y ∈ D, up y = up x := ⟨hux, rfl, x, hx, rfl⟩
      dsimp only
      rw [ite_eq_right fun h' => hux (hP _ h'), dite_eq_left h]
      exact (hinj x hx _ h.2.2.choose_spec.1 hux h.2.2.choose_spec.2.symm).symm
  · refine .inr (.inl ⟨false, ?_⟩)
    dsimp only
    rw [ite_eq_right fun h => hx (hP _ h), dite_eq_right (by simp)]

/-! ### Extension by finitely many points -/

/-- **Extension by finitely many points.** Let `E` be a graph with orientations on `N`, let `A` be a
subset of `N` that is closed under the functions, and let `S` be a finite subset of `N`. There is a
finite subset `Z` of `A` with the following property: if `h` is a partial embedding on `Z` into a
graph with orientations `F` on `M`, then `F` has an extension `G` with a partial embedding `j` on
`S` that agrees with `h` on `S ∩ A`. -/
theorem Orientations.exists_extension {N : Type*} (E : Orientations N) {A S : Set N}
    (hS : S.Finite) (hup : ∀ x ∈ A, E.up x ∈ A)
    (hout : ∀ i, ∀ p ∈ A, ∀ v ∈ A, E.out i p v ∈ A) :
    ∃ Z : Set N, Z.Finite ∧ Z ⊆ A ∧ ∀ {M : Type*} (F : Orientations M) (h : N → M),
      E.PartialOn F h Z →
        ∃ (G : Orientations (M ⊕ {x // x ∈ S ∧ x ∉ A})) (j : N → M ⊕ {x // x ∈ S ∧ x ∉ A}),
          F.PartialOn G Sum.inl univ ∧ E.PartialOn G j S ∧ ∀ x ∈ S, x ∈ A → j x = .inl (h x) := by
  classical
  obtain ⟨Y, hY, hSY, hYA, hinj⟩ :=
    exists_finite_superset_injOn E.up hup (hS.inter_of_left A) inter_subset_right
  refine ⟨Y ∪ E.up '' Y, hY.union (hY.image _), union_subset hYA ?_, fun {M} F h hh => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hup x (hYA hx)
  -- `T` is the finite set on which `j` will be a partial embedding
  let W := {x // x ∈ S ∧ x ∉ A}
  let T : Set N := Y ∪ (S \ A)
  let j : N → M ⊕ W := fun x => if hx : x ∈ S ∧ x ∉ A then .inr ⟨x, hx⟩ else .inl (h x)
  have hjA (x) (hx : x ∈ A) : j x = .inl (h x) := dite_eq_right fun h => h.2 hx
  have hjW (w : W) : j w = .inr w := dite_eq_left w.2
  have hST : S ⊆ T := fun x hx => by
    by_cases hxA : x ∈ A
    exacts [.inl (hSY ⟨hx, hxA⟩), .inr ⟨hx, hxA⟩]
  have hWT (w : W) : w.1 ∈ T := .inr w.2
  have hTA (x) (hx : x ∈ T) (hxA : x ∈ A) : x ∈ Y := hx.resolve_right fun h => h.2 hxA
  have hTW (x) (hx : x ∈ T) (hxA : x ∉ A) : ∃ w : W, w.1 = x :=
    ⟨⟨x, hx.resolve_left fun h => hxA (hYA h)⟩, rfl⟩
  have hjinj : InjOn j T := by
    intro x hx y hy hxy
    by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
    · rw [hjA x hxA, hjA y hyA] at hxy
      exact hh.injOn (.inl (hTA x hx hxA)) (.inl (hTA y hy hyA)) (Sum.inl_injective hxy)
    · obtain ⟨w, rfl⟩ := hTW y hy hyA
      rw [hjA x hxA, hjW] at hxy
      cases hxy
    · obtain ⟨w, rfl⟩ := hTW x hx hxA
      rw [hjA y hyA, hjW] at hxy
      cases hxy
    · obtain ⟨w, rfl⟩ := hTW x hx hxA
      obtain ⟨w', rfl⟩ := hTW y hy hyA
      rw [hjW, hjW] at hxy
      rw [Sum.inr_injective hxy]
  -- A new vertex `w` keeps its edge if the other end belongs to `T`. Otherwise it gets no edge.
  let up' : M ⊕ W → M ⊕ W := Sum.elim (fun m => .inl (F.up m)) fun w =>
    if E.up w ∈ T then j (E.up w) else .inr w
  have hupW (w : W) (hw : E.up w ∉ T) : up' (.inr w) = .inr w := ite_eq_right hw
  have hupj (x) (hx : x ∈ T) (hux : E.up x ∈ T) : up' (j x) = j (E.up x) := by
    by_cases hxA : x ∈ A
    · have hxY := hTA x hx hxA
      rw [hjA x hxA, hjA _ (hup x hxA)]
      exact congrArg Sum.inl (hh.up x (.inl hxY) (.inr ⟨x, hxY, rfl⟩)).symm
    · obtain ⟨w, rfl⟩ := hTW x hx hxA
      rw [hjW]
      exact ite_eq_left hux
  have hupY (x) (hx : x ∈ Y) : up' (j x) = .inl (h (E.up x)) := by
    rw [hjA x (hYA hx)]
    exact congrArg Sum.inl (hh.up x (.inl hx) (.inr ⟨x, hx, rfl⟩)).symm
  -- the orientation of one point `p` of the new graph
  have key (p : M ⊕ W) : ∃ o : Bool → M ⊕ W → M ⊕ W,
      (∀ m, p = .inl m → ∀ i m', o i (.inl m') = .inl (F.out i m m')) ∧
      (∀ q ∈ T, j q = p → ∀ v ∈ T, ∀ i, ¬(q ∈ A ∧ v ∈ A) → E.out i q v ∈ T →
        o i (j v) = j (E.out i q v)) ∧
      ∀ x, up' x = x ∨ (∃ i, o i x = up' x) ∨ ∃ i, o i (up' x) = x := by
    rcases p with m | w
    · by_cases hm : ∃ q ∈ Y, h q = m
      · -- an old point that is the image of a point `q`: both orientations are prescribed
        obtain ⟨q, hq, rfl⟩ := hm
        obtain ⟨o, ho, ho'⟩ := exists_orientation up' univ
          (fun i => {x | ∀ w : W, x = .inr w → E.out i q w ∈ T})
          (fun i => Sum.elim (fun m => .inl (F.out i (h q) m)) fun w => j (E.out i q w))
          (fun _ => subset_univ _) (fun x _ y _ h => absurd (mem_univ _) h) <| by
            rintro (m | w) - -
            · rcases F.oriented (h q) m with h | ⟨i, hi⟩ | ⟨i, hi⟩
              exacts [.inl (congrArg _ h), .inr (.inl ⟨i, nofun, congrArg _ hi⟩),
                .inr (.inr ⟨i, nofun, congrArg _ hi⟩)]
            · by_cases hu : E.up w ∈ T
              · have huw : up' (.inr w) = j (E.up w) := by rw [← hjW, hupj _ (hWT w) hu]
                rw [huw]
                rcases E.oriented q w with h | ⟨i, hi⟩ | ⟨i, hi⟩
                · exact .inl (by rw [h, hjW])
                · refine .inr (.inl ⟨i, ?_, congrArg j hi⟩)
                  rintro _ ⟨⟩
                  exact hi ▸ hu
                · obtain ⟨w', hw'⟩ := hTW _ hu fun hA => w.2.2 (hi ▸ hout i q (hYA hq) _ hA)
                  rw [← hw'] at hi ⊢
                  rw [hjW]
                  refine .inr (.inr ⟨i, ?_, (congrArg j hi).trans (hjW w)⟩)
                  rintro _ ⟨⟩
                  exact hi ▸ hWT w
              · exact .inl (hupW w hu)
        refine ⟨o, fun m hm i m' => ?_, fun q' hq' hqq' v hv i hqv hT => ?_, ho'⟩
        · rw [← Sum.inl_injective hm]
          exact ho i _ nofun
        · obtain rfl : q' = q := hjinj hq' (.inl hq) (hqq'.trans (hjA q (hYA hq)).symm)
          obtain ⟨w, rfl⟩ := hTW v hv fun hvA => hqv ⟨hYA hq, hvA⟩
          rw [hjW]
          exact ho i _ (by rintro _ ⟨⟩; exact hT)
      · -- another old point: its orientation is prescribed on `M`
        obtain ⟨o, ho, ho'⟩ := exists_orientation up' (range Sum.inl) (fun _ => range Sum.inl)
          (fun i => Sum.elim (fun m' => .inl (F.out i m m')) .inr) (fun _ => subset_rfl)
          (by rintro _ ⟨x, rfl⟩ _ - h; exact absurd ⟨_, rfl⟩ h) <| by
            rintro _ ⟨m', rfl⟩ -
            rcases F.oriented m m' with h | ⟨i, hi⟩ | ⟨i, hi⟩
            exacts [.inl (congrArg _ h), .inr (.inl ⟨i, ⟨_, rfl⟩, congrArg _ hi⟩),
              .inr (.inr ⟨i, ⟨_, rfl⟩, congrArg _ hi⟩)]
        refine ⟨o, fun m₁ hm₁ i m' => ?_, fun q hq hqm => ?_, ho'⟩
        · rw [← Sum.inl_injective hm₁]
          exact ho i _ ⟨m', rfl⟩
        · by_cases hqA : q ∈ A
          · rw [hjA q hqA] at hqm
            exact absurd ⟨q, hTA q hq hqA, Sum.inl_injective hqm⟩ hm
          · obtain ⟨w, rfl⟩ := hTW q hq hqA
            rw [hjW] at hqm
            cases hqm
    · -- a new point: its orientation is prescribed on the copy of `T`
      have : Nonempty N := ⟨w⟩
      have hinv (x) (hx : x ∈ T) : Function.invFunOn j T (j x) = x :=
        hjinj.leftInvOn_invFunOn hx
      have hbd (x) (hx : x ∈ T) (hux : up' (j x) ∉ j '' T) : x ∈ Y ∧ E.up x ∉ T := by
        have hu : E.up x ∉ T := fun hu => hux ⟨_, hu, (hupj x hx hu).symm⟩
        refine ⟨by_contra fun hxY => hux ?_, hu⟩
        obtain ⟨w', rfl⟩ := hTW x hx fun hxA => hxY (hTA x hx hxA)
        exact ⟨w', hx, by rw [hjW, hupW w' hu]⟩
      obtain ⟨o, ho, ho'⟩ := exists_orientation up' (j '' T)
        (fun i => {x | ∃ v ∈ T, j v = x ∧ E.out i w v ∈ T})
        (fun i x => j (E.out i w (Function.invFunOn j T x)))
        (fun i x ⟨v, hv, hvx, _⟩ => ⟨v, hv, hvx⟩)
        (by
          rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hux hxy
          obtain ⟨hxY, hxT⟩ := hbd x hx hux
          obtain ⟨hyY, -⟩ := hbd y hy (hxy ▸ hux)
          rw [hupY x hxY, hupY y hyY] at hxy
          rw [hinj x hxY y hyY (fun h => hxT (.inl h)) (hh.injOn (.inr ⟨x, hxY, rfl⟩)
            (.inr ⟨y, hyY, rfl⟩) (Sum.inl_injective hxy))]) <| by
          rintro _ ⟨x, hx, rfl⟩ hux
          by_cases hu : E.up x ∈ T
          · rw [hupj x hx hu]
            rcases E.oriented w x with h | ⟨i, hi⟩ | ⟨i, hi⟩
            · exact .inl (congrArg j h)
            · exact .inr (.inl ⟨i, ⟨x, hx, rfl, hi ▸ hu⟩, by rw [hinv x hx, hi]⟩)
            · exact .inr (.inr ⟨i, ⟨_, hu, rfl, hi.symm ▸ hx⟩, by rw [hinv _ hu, hi]⟩)
          · by_cases hxA : x ∈ A
            · have hxY := hTA x hx hxA
              obtain ⟨y, hy, hxy⟩ := hux
              rw [hupY x hxY] at hxy
              have hyA : y ∈ A := by_contra fun hyA => by
                obtain ⟨w', rfl⟩ := hTW y hy hyA
                rw [hjW] at hxy
                cases hxy
              rw [hjA y hyA] at hxy
              refine absurd (.inl ?_) hu
              rw [← hh.injOn (.inl (hTA y hy hyA)) (.inr ⟨x, hxY, rfl⟩) (Sum.inl_injective hxy)]
              exact hTA y hy hyA
            · obtain ⟨w', rfl⟩ := hTW x hx hxA
              exact .inl (by rw [hjW, hupW w' hu])
      refine ⟨o, nofun, fun q hq hqw v hv i _ hT => ?_, ho'⟩
      obtain rfl : q = w := hjinj hq (hWT w) (hqw.trans (hjW w).symm)
      rw [ho i _ ⟨v, hv, rfl, hT⟩, hinv v hv]
  choose o ho₁ ho₂ ho₃ using key
  refine ⟨⟨up', fun i p => o p i, ho₃⟩, j, ⟨Sum.inl_injective.injOn, fun _ _ _ => rfl,
    fun i m _ m' _ _ => (ho₁ _ m rfl i m').symm⟩, ⟨hjinj.mono hST, fun v hv hv' =>
      (hupj v (hST hv) (hST hv')).symm, fun i p hp v hv hpv => ?_⟩, fun x _ hxA => hjA x hxA⟩
  by_cases hA : p ∈ A ∧ v ∈ A
  · have hY' (x) (hx : x ∈ S) (hxA : x ∈ A) : x ∈ Y ∪ E.up '' Y := .inl (hSY ⟨hx, hxA⟩)
    have hpvA := hout i p hA.1 v hA.2
    rw [hjA p hA.1, hjA v hA.2, hjA _ hpvA,
      hh.out i p (hY' p hp hA.1) v (hY' v hv hA.2) (hY' _ hpv hpvA)]
    exact (ho₁ _ _ rfl i _).symm
  · exact (ho₂ _ p (hST hp) rfl v (hST hv) i hA (hST hpv)).symm

/-! ### The theory -/

/-- **The structures that belong to graphs with orientations have the local extension property.** -/
theorem localExtensionProperty_isOriented :
    LocalExtensionProperty fun (M : Type) [lang.Structure M] => IsOriented M := by
  refine .of_isPartialEmbeddingOn fun N _ ⟨E, hE⟩ A S hS => ?_
  obtain ⟨Z, hZ, hZA, H⟩ := E.exists_extension (A := A) hS
    (fun x hx => by
      have := A.fun_mem upSymb ![x] (by simpa using hx)
      rwa [hE.funMap_up] at this)
    fun i p hp v hv => by
      have := A.fun_mem (outSymb i) ![p, v] (by simpa [Fin.forall_fin_two] using ⟨hp, hv⟩)
      rwa [hE.funMap_out] at this
  refine ⟨Z, hZ, hZA, fun M _ _ ⟨F, hF⟩ h hh => ?_⟩
  obtain ⟨G, j, hG, hj, hjA⟩ := H F h ((hE.isPartialEmbeddingOn_iff hF).1 hh)
  let _ := G.toStructure
  exact ⟨_, inferInstance, hG.toEmbedding hF G.fits_toStructure, j, G.isOriented_toStructure,
    (hE.isPartialEmbeddingOn_iff G.fits_toStructure).2 hj, hjA⟩

/-- **The theory of the generic graphs with orientations**: the model completion of the class of the
graphs with an orientation for every point. -/
def theory : lang.Theory :=
  (universalTheory fun (M : Type) [lang.Structure M] => IsOriented M).ecAxioms

theorem isModelCompletionOf_theory :
    theory.IsModelCompletionOf fun (M : Type) [lang.Structure M] => IsOriented M :=
  isUniversalClass_isOriented.isModelCompletionOf localExtensionProperty_isOriented

/-- Every embedding between models of the theory is elementary. -/
theorem isModelComplete_theory : theory.IsModelComplete :=
  isModelCompletionOf_theory.hasQuantifierElimination.isModelComplete

/-- Every graph with orientations embeds into the one of a model of the theory. -/
theorem Orientations.exists_model {N : Type} [Nonempty N] (E : Orientations N) :
    ∃ (M : Type) (_ : lang.Structure M) (_ : Nonempty M) (_ : M ⊨ theory) (F : Orientations M)
      (f : N → M), F.Fits ∧ E.PartialOn F f univ := by
  let _ := E.toStructure
  obtain ⟨M, ⟨f⟩⟩ := isModelCompletionOf_theory.exists_embedding N E.isOriented_toStructure
  obtain ⟨F, hF⟩ := isModelCompletionOf_theory.of_model M
  exact ⟨M, inferInstance, inferInstance, inferInstance, F, f, hF,
    E.fits_toStructure.partialOn_embedding hF f⟩

/-- **Types are given by graphs with orientations.** If one graph with orientations embeds into the
graphs of two models of the theory, then its images have the same type. -/
theorem sameType_of_partialOn {B M M' : Type} [lang.Structure M] [lang.Structure M'] [Nonempty M]
    [Nonempty M'] [M ⊨ theory] [M' ⊨ theory] {D : Orientations B} {F : Orientations M}
    {F' : Orientations M'} (hF : F.Fits) (hF' : F'.Fits) {f : B → M} {f' : B → M'}
    (h : D.PartialOn F f univ) (h' : D.PartialOn F' f' univ) : lang.SameType f f' := by
  intro φ
  let _ := D.toStructure
  obtain ⟨ψ, hψ, hφψ⟩ :=
    (isModelCompletionOf_theory.hasQuantifierElimination.isQFEquivalent φ).exists_representative
  have key {M : Type} [lang.Structure M] [Nonempty M] [M ⊨ theory] {F : Orientations M}
      (hF : F.Fits) {f : B → M} (h : D.PartialOn F f univ) :
      φ.Realize f ↔ Formula.Realize (M := B) ψ id :=
    (hφψ.realize_iff (M := M) (v := f)).trans
      (hψ.realize_formula_embedding (h.toEmbedding D.fits_toStructure hF) (v := id))
  exact (key hF h).trans (key hF' h').symm

end P0062
