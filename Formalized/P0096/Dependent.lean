module

public import Formalized.P0096.Iso
public import Formalized.P0096.Colours
public import Formalized.P0096.Formulas

/-!
# P0096: the field is `n`-dependent

Theorem 7.4 of the paper on P0096, for a structure `M` with the properties `P0096.IsModel`: no
formula `φ(x; y₁, …, yₙ)` of the language of rings has the `n`-independence property in the field of
`M`.

Suppose that `φ` has this property for an array `b l m`. The combinatorial lemma gives an index type
`I` and a relation `R` on `n`-tuples of elements of `I`. In an ultrapower of `M` there are a tuple
`c` and tuples `a l i` for `i : I` such that `φ(c; a 0 (i 0), …, a (n - 1) (i (n - 1)))` is true if
and only if `i ∈ R`. The element `a l i` is the germ of a function that depends only on the `l`-th
coordinate. The truth of the formula is determined by colours that depend on fewer than `n` indices,
and this is a contradiction.

## Main definitions

* `P0096.Setting`: the ultrapower, the array, and the small substructure `P` that contains `c`.
* `P0096.Setting.VS S i l`: the elements that belong to the indices `i r` for `r < l`.

## Main statements

* `P0096.Setting.strong_VS`, `P0096.Setting.union_P`: Step 2 of the proof in the paper.
* `P0096.Setting.exists_iso`: Step 4 of the proof.
-/

@[expose] public section

namespace P0096

open MvPolynomial Filter FirstOrder Language

/-- The elements that are considered for one coordinate: values for the names of the elements of the
small substructure, and the entries of a tuple of length `q`. -/
abbrev Pt (n p q : ℕ) (Ω : Type) : Type := Tm n p Ω ⊕ Fin q → Ω

/-- Names for elements: an element of the small substructure, or a function of the elements that are
considered for the `r`-th coordinate. -/
abbrev Nm (n p q : ℕ) (Ω : Type) : Type := Tm n p Ω ⊕ (Fin n × (Pt n p q Ω → Ω))

/-- The colours. -/
abbrev Col (n p q : ℕ) (Ω : Type) : Type :=
  (Fin n → Option (Ultrafilter (Pt n p q Ω))) × Set (Fin n → Nm n p q Ω)

/-- The substructures of the elements that depend on one coordinate only. -/
noncomputable def sorts {n p : ℕ} {Ω I : Type} [Field Ω]
    (U : Ultrafilter ((Fin n → I → ℕ) × (Fin p → Ω)))
    (K : Subfield Ω) : Option (Fin n) → Set (UP U Ω)
  | none => prodField U fun _ ↦ K
  | some r => funField U K fun y ↦ y.1 r

/-- The setting of Section 7 of the paper: an ultrapower of `M` with an ultrafilter that extends a
tensor power, an array `b`, a small substructure `P`, and functions `g` that describe those elements
of `P` that depend on one coordinate only. -/
structure Setting (G : GeneralTypeFacts) {Ω : Type} [Field Ω] {n : ℕ} (k₀ : Subfield Ω)
    (M : HField n Ω) (p q : ℕ) (I : Type) where
  model : IsModel G k₀ M
  pos : 0 < n
  /-- The ultrafilter for one coordinate. -/
  W : Ultrafilter (I → ℕ)
  /-- The ultrafilter. -/
  U : Ultrafilter ((Fin n → I → ℕ) × (Fin p → Ω))
  map_fst : U.map Prod.fst = tensor W n
  /-- The array. -/
  b : Fin n → ℕ → Fin q → Ω
  b_mem : ∀ l m t, b l m t ∈ M.K
  /-- The small substructure. -/
  P : Subfield (UP U Ω)
  /-- The element that belongs to a name. -/
  ev : Tm n p Ω → UP U Ω
  range_ev : (P : Set (UP U Ω)) = Set.range ev
  P_le : P ≤ (M.up U).K
  small : ∀ (m s : ℕ) (sort : Fin s → Option (Fin n)) (R : (Fin m → Ω) → (Fin s → Ω) → Prop)
    (a : Fin m → UP U Ω) (v : Fin s → UP U Ω), (∀ j, a j ∈ P) →
    (∀ j, v j ∈ sorts U M.K (sort j)) →
    (∀ᶠ i in U, R (fun j ↦ rep (a j) i) fun j ↦ rep (v j) i) →
    ∃ v' : Fin s → UP U Ω, (∀ j, v' j ∈ P ∧ v' j ∈ sorts U M.K (sort j)) ∧
      ∀ᶠ i in U, R (fun j ↦ rep (a j) i) fun j ↦ rep (v' j) i
  /-- The functions of one coordinate that belong to the names. -/
  g : Fin n → Tm n p Ω → (I → ℕ) → Ω
  g_mem : ∀ r x μ, g r x μ ∈ M.K
  g_eq : ∀ r x, ev x ∈ funField U M.K (fun y ↦ y.1 r) →
    germ U (fun y ↦ g r x (y.1 r)) = ev x

namespace Setting

variable {G : GeneralTypeFacts} {Ω : Type} [Field Ω] {n : ℕ} {k₀ : Subfield Ω} {M : HField n Ω}
  {p q : ℕ} {I : Type} (S : Setting G k₀ M p q I)

/-- The values that are considered for the coordinate `r` and the index `i₀`. -/
def pt (r : Fin n) (i₀ : I) (μ : I → ℕ) : Pt n p q Ω :=
  Sum.elim (fun x ↦ S.g r x μ) fun t ↦ S.b r (μ i₀) t

/-- The elements that are functions of the values that are considered for the coordinate `r` and the
index `i₀`. -/
noncomputable def N (r : Fin n) (i₀ : I) : Subfield (UP S.U Ω) :=
  funField S.U M.K fun y ↦ S.pt r i₀ (y.1 r)

/-- The constants of the ultrapower and the elements that belong to the indices `i r` for
`r < l`. -/
noncomputable def VS (i : Fin n → I) (l : ℕ) : Set (UP S.U Ω) :=
  (M.K.map (cst S.U) : Set (UP S.U Ω)) ∪ {x | ∃ r : Fin n, (r : ℕ) < l ∧ x ∈ S.N r (i r)}

theorem N_le (r : Fin n) (i₀ : I) : S.N r i₀ ≤ funField S.U M.K fun y ↦ y.1 r :=
  funField_comp_le (S.pt r i₀) fun y : (Fin n → I → ℕ) × (Fin p → Ω) ↦ y.1 r

theorem eventually_fst {p' : (Fin n → I → ℕ) → Prop} :
    (∀ᶠ y : (Fin n → I → ℕ) × (Fin p → Ω) in S.U, p' y.1) ↔
      ∀ᶠ μ : Fin n → I → ℕ in tensor S.W n, p' μ := by
  rw [← S.map_fst]
  rfl

/-- Elements that depend on the coordinates `r < l` only. -/
theorem exists_fun_of_mem_VS {i : Fin n → I} {l : ℕ} {x : UP S.U Ω} (hx : x ∈ S.VS i l) :
    ∃ B : (Fin n → I → ℕ) → Ω, (∀ μ, B μ ∈ M.K) ∧
      (∀ μ μ', (∀ r : Fin n, (r : ℕ) < l → μ r = μ' r) → B μ = B μ') ∧
      germ S.U (fun y ↦ B y.1) = x := by
  rcases hx with ⟨c, hc, rfl⟩ | ⟨r, hr, hx⟩
  · exact ⟨fun _ ↦ c, fun _ ↦ hc, fun _ _ _ ↦ rfl, rfl⟩
  · obtain ⟨f, hf, rfl⟩ := S.N_le r (i r) hx
    exact ⟨fun μ ↦ f (μ r), fun _ ↦ hf _, fun μ μ' h ↦ congrArg f (h r hr), rfl⟩

/-- Coheirs: the elements that belong to the coordinates `r < l` can be replaced by constants. -/
theorem down_cst {i : Fin n → I} {l : ℕ} (hl : l < n) :
    Down S.U (S.N ⟨l, hl⟩ (i ⟨l, hl⟩)) (S.VS i l) (M.K.map (cst S.U) : Set (UP S.U Ω)) := by
  intro m s R a v ha hv hR
  choose α hα hαa using fun j ↦ S.N_le _ _ (ha j)
  choose B hBK hBl hBv using fun j ↦ S.exists_fun_of_mem_VS (hv j)
  have h1 : ∀ᶠ y in S.U, ∀ j, rep (a j) y = α j (y.1 ⟨l, hl⟩) := eventually_forall.2 fun j ↦ by
    rw [← hαa j]
    exact rep_germ _
  have h2 : ∀ᶠ y in S.U, ∀ j, rep (v j) y = B j y.1 := eventually_forall.2 fun j ↦ by
    rw [← hBv j]
    exact rep_germ _
  have h3 : ∀ᶠ y : (Fin n → I → ℕ) × (Fin p → Ω) in S.U,
      R (fun j ↦ α j (y.1 ⟨l, hl⟩)) fun j ↦ B j y.1 := by
    filter_upwards [hR, h1, h2] with y h4 h5 h6
    have h7 : (fun j ↦ α j (y.1 ⟨l, hl⟩)) = fun j ↦ rep (a j) y := funext fun j ↦ (h5 j).symm
    have h8 : (fun j ↦ B j y.1) = fun j ↦ rep (v j) y := funext fun j ↦ (h6 j).symm
    rwa [h7, h8]
  rw [S.eventually_fst (p' := fun μ ↦ R (fun j ↦ α j (μ ⟨l, hl⟩)) fun j ↦ B j μ)] at h3
  obtain ⟨ν, hν⟩ := tensor_coheir ⟨l, hl⟩ (p := fun x μ ↦ R (fun j ↦ α j x) fun j ↦ B j μ)
    (fun x μ μ' hμ h4 ↦ by
      have h5 : (fun j ↦ B j μ') = fun j ↦ B j μ := funext fun j ↦
        (hBl j μ μ' fun r hr ↦ hμ r (Fin.lt_def.2 hr)).symm
      rwa [h5]) h3
  refine ⟨fun j ↦ cst S.U (B j ν), fun j ↦ ⟨_, hBK j ν, rfl⟩, ?_⟩
  rw [← S.eventually_fst (p' := fun μ ↦ R (fun j ↦ α j (μ ⟨l, hl⟩)) fun j ↦ B j ν)] at hν
  filter_upwards [hν, h1, eventually_forall.2 fun j ↦ rep_cst (U := S.U) (B j ν)] with y h4 h5 h6
  simpa only [h5, h6] using h4

variable [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosed k₀]

/-- The pairs that belong to the coordinates `r < l` are strong. -/
theorem strong_VS (i : Fin n → I) {l : ℕ} (hl : l ≤ n) : StrongSet G (M.up S.U) (S.VS i l) := by
  induction l with
  | zero =>
    have h1 : S.VS i 0 = (M.K.map (cst S.U) : Set (UP S.U Ω)) := by
      refine Set.union_eq_left.2 ?_
      rintro x ⟨r, hr, -⟩
      exact absurd hr (Nat.not_lt_zero _)
    rw [h1]
    exact (starClosed_cst S.U M).strongSet S.model
  | succ l ih =>
    have hl' : l < n := hl
    have hA : StarClosed M S.U (S.N ⟨l, hl'⟩ (i ⟨l, hl'⟩)) := starClosed_funField M _
    have h1 := (ih hl'.le).union S.model hA (V' := (M.K.map (cst S.U) : Set (UP S.U Ω)))
      (map_cst_le_funField _) Set.subset_union_left (S.down_cst hl')
    have h2 : S.VS i (l + 1) = S.VS i l ∪ S.N ⟨l, hl'⟩ (i ⟨l, hl'⟩) := by
      ext x
      constructor
      · rintro (hx | ⟨r, hr, hx⟩)
        · exact Or.inl (Or.inl hx)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | hr
          · exact Or.inl (Or.inr ⟨r, hr, hx⟩)
          · obtain rfl : r = ⟨l, hl'⟩ := Fin.ext hr
            exact Or.inr hx
      · rintro ((hx | ⟨r, hr, hx⟩) | hx)
        · exact Or.inl hx
        · exact Or.inr ⟨r, hr.trans (Nat.lt_succ_self l), hx⟩
        · exact Or.inr ⟨⟨l, hl'⟩, Nat.lt_succ_self l, hx⟩
    rw [h2]
    exact h1.2

/-! ### The small substructure -/

omit [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosed k₀] in
/-- The small substructure is an elementary substructure. -/
theorem starClosed_P : StarClosed M S.U S.P := by
  refine ⟨S.P_le, fun m f hf a ha ↦ ?_⟩
  have hK : ∀ᶠ y in S.U, ∀ j, rep (a j) y ∈ M.K :=
    eventually_forall.2 fun j ↦ mem_prodField.1 (S.P_le (ha j))
  obtain ⟨v', hv', h1⟩ := S.small m 1 (fun _ ↦ none) (fun a v ↦ v 0 = f a) a (fun _ ↦ star f a) ha
    (fun _ ↦ germ_mem_prodField.2 (hK.mono fun y hy ↦ hf _ hy)) (rep_germ _)
  have h2 : star f a = v' 0 := by
    rw [← germ_rep (v' 0)]
    exact germ_eq.2 (h1.mono fun y hy ↦ hy.symm)
  rw [h2]
  exact (hv' 0).1

omit [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosed k₀] in
/-- An element of the small substructure that depends on the `r`-th coordinate only is a function of
the values that are considered for this coordinate, for every index. -/
theorem exists_name {r : Fin n} {x : UP S.U Ω} (hx : x ∈ S.P)
    (hxr : x ∈ funField S.U M.K fun y ↦ y.1 r) :
    ∃ t : Tm n p Ω, S.ev t = x ∧
      ∀ i₀ : I, germ S.U (fun y ↦ S.pt r i₀ (y.1 r) (Sum.inl t)) = x := by
  have h1 : x ∈ (S.P : Set (UP S.U Ω)) := hx
  rw [S.range_ev] at h1
  obtain ⟨t, rfl⟩ := h1
  exact ⟨t, rfl, fun i₀ ↦ S.g_eq r t hxr⟩

omit [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosed k₀] in
theorem pt_mem (r : Fin n) (i₀ : I) (μ : I → ℕ) (t : Tm n p Ω ⊕ Fin q) :
    S.pt r i₀ μ t ∈ M.K := by
  rcases t with t | t
  · exact S.g_mem r t μ
  · exact S.b_mem _ _ _

omit [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosed k₀] in
theorem P_inter_le {r : Fin n} {x : UP S.U Ω} (hx : x ∈ S.P)
    (hxr : x ∈ funField S.U M.K fun y ↦ y.1 r) (i₀ : I) : x ∈ S.N r i₀ := by
  classical
  obtain ⟨t, -, ht⟩ := S.exists_name hx hxr
  refine ⟨fun Y ↦ if Y (Sum.inl t) ∈ M.K then Y (Sum.inl t) else 0, fun Y ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with h1
    · exact h1
    · exact M.K.zero_mem
  · rw [← ht i₀]
    congr 1
    funext y
    exact ite_eq_left (S.pt_mem r i₀ (y.1 r) (Sum.inl t))

omit [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosed k₀] in
/-- Every element that belongs to indices depends on one coordinate only. -/
theorem exists_coord {i : Fin n → I} {l : ℕ} {x : UP S.U Ω} (hx : x ∈ S.VS i l) :
    ∃ r : Fin n, x ∈ funField S.U M.K fun y ↦ y.1 r := by
  rcases hx with hx | ⟨r, -, hx⟩
  · exact ⟨⟨0, S.pos⟩, map_cst_le_funField _ hx⟩
  · exact ⟨r, S.N_le r (i r) hx⟩

omit [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosed k₀] in
theorem VS_inter_P (i j : Fin n → I) : S.VS i n ∩ S.P ⊆ S.VS j n ∩ S.P := by
  rintro x ⟨hx, hxP⟩
  obtain ⟨r, hr⟩ := S.exists_coord hx
  exact ⟨Or.inr ⟨r, r.2, S.P_inter_le hxP hr (j r)⟩, hxP⟩

omit [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosed k₀] in
/-- Relations between elements of the small substructure and elements that belong to indices descend
to the small substructure. -/
theorem down_P (i : Fin n → I) : Down S.U S.P (S.VS i n) (S.VS i n ∩ S.P) := by
  intro m s R a v ha hv hR
  choose r hr using fun j ↦ S.exists_coord (hv j)
  obtain ⟨v', hv', h1⟩ := S.small m s (fun j ↦ some (r j)) R a v ha hr hR
  exact ⟨v', fun j ↦ ⟨Or.inr ⟨r j, (r j).2, S.P_inter_le (hv' j).1 (hv' j).2 (i (r j))⟩,
    (hv' j).1⟩, h1⟩

/-- Step 2 of the proof: the small substructure can be added to the strong pair. -/
theorem union_P (i : Fin n → I) :
    LinDisj (baseOf (M.up S.U) S.P (S.VS i n ∩ S.P)) S.P
        (Subfield.closure (S.VS i n) ⊔ (M.up S.U).B) ∧
      StrongSet G (M.up S.U) (S.VS i n ∪ S.P) :=
  (S.strong_VS i le_rfl).union S.model S.starClosed_P Set.inter_subset_right Set.inter_subset_left
    (S.down_P i)

/-- The constants in the small substructure are linearly disjoint from the constants that belong to
indices. -/
theorem linDisj_kOf (i : Fin n → I) :
    LinDisj (kOf (M.up S.U) (S.VS i n ∩ S.P)) (kOf (M.up S.U) S.P)
      (kOf (M.up S.U) (S.VS i n)) := by
  have h1 := (S.down_P i).inter (M.k : Set Ω)
  have hVK : S.VS i n ⊆ prodField S.U fun _ ↦ M.K :=
    (Subfield.closure_le.1 (le_sup_left.trans (S.strong_VS i le_rfl).le) :
      S.VS i n ⊆ (M.up S.U).K)
  have h2 := S.starClosed_P.descend (S := ∅) (Set.empty_subset _)
    (Set.inter_subset_left.trans hVK) (Set.inter_subset_left.trans Set.inter_subset_right) h1
  have h3 : (prodSet S.U fun _ ↦ (∅ : Set Ω)) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
    obtain ⟨y, hy⟩ := (mem_prodSet.1 hx).exists
    exact hy
  rw [h3, Set.inter_empty, Set.union_empty, Set.union_empty] at h2
  have h4 := h2.linDisj (Subfield.closure_le.2 (Set.inter_subset_left.trans hVK))
  refine h4.mono_left ?_
  rw [kOf_coe]
  exact inf_le_right

/-! ### The isomorphism -/

/-- The name does not refer to the `l`-th coordinate. -/
def avoid (l : Fin n) : Nm n p q Ω → Prop
  | Sum.inl _ => True
  | Sum.inr s => s.1 ≠ l

/-- The element that belongs to a name and to a tuple of indices. -/
noncomputable def val (i : Fin n → I) : Nm n p q Ω → UP S.U Ω
  | Sum.inl t => S.ev t
  | Sum.inr s => germ S.U fun y ↦ s.2 (S.pt s.1 (i s.1) (y.1 s.1))

omit [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosed k₀] in
/-- The values that are considered for two tuples of indices give the same image of the ultrafilter,
if this is true for every coordinate. -/
theorem map_pt_eq {i j : Fin n → I} (hW : ∀ r, S.W.map (S.pt r (i r)) = S.W.map (S.pt r (j r))) :
    (S.U.map fun y r ↦ S.pt r (i r) (y.1 r)) = S.U.map fun y r ↦ S.pt r (j r) (y.1 r) := by
  refine Ultrafilter.ext fun s ↦ ?_
  change (∀ᶠ y : (Fin n → I → ℕ) × (Fin p → Ω) in S.U, (fun r ↦ S.pt r (i r) (y.1 r)) ∈ s) ↔
    ∀ᶠ y : (Fin n → I → ℕ) × (Fin p → Ω) in S.U, (fun r ↦ S.pt r (j r) (y.1 r)) ∈ s
  rw [S.eventually_fst (p' := fun μ ↦ (fun r ↦ S.pt r (i r) (μ r)) ∈ s),
    S.eventually_fst (p' := fun μ ↦ (fun r ↦ S.pt r (j r) (μ r)) ∈ s)]
  exact tensor_congr hW fun Y ↦ Y ∈ s

/-- Step 4 of the proof: if the colours for two tuples of indices are the same, then there is an
isomorphism of strong pairs that is the identity on the small substructure and maps the elements for
the first tuple of indices to the elements for the second one. -/
theorem exists_iso {i j : Fin n → I}
    (hW : ∀ r, S.W.map (S.pt r (i r)) = S.W.map (S.pt r (j r)))
    (hE : ∀ (l : Fin n) (ν : Fin n → Nm n p q Ω), (∀ t, avoid l (ν t)) →
      ((fun t ↦ S.val i (ν t)) ∈ (M.up S.U).E ↔ (fun t ↦ S.val j (ν t)) ∈ (M.up S.U).E)) :
    ∃ g, StrongEmb G (M.up S.U) (M.up S.U) (cOf (M.up S.U) (S.VS i n ∪ S.P))
        (kOf (M.up S.U) (S.VS i n ∪ S.P)) ((S.VS i n ∪ S.P) ∩ (M.up S.U).vert) g ∧
      (∀ x ∈ S.P, g x = x) ∧ ∀ (r : Fin n) (t : Tm n p Ω ⊕ Fin q),
        g (germ S.U fun y ↦ S.pt r (i r) (y.1 r) t) = germ S.U fun y ↦ S.pt r (j r) (y.1 r) t := by
  classical
  obtain ⟨σ, hσ, hσemb, hσS, hσE⟩ := exists_transport_emb S.model (S.map_pt_eq hW)
  have hσN : ∀ (r : Fin n) (F : Pt n p q Ω → Ω), σ (germ S.U fun y ↦ F (S.pt r (i r) (y.1 r))) =
      germ S.U fun y ↦ F (S.pt r (j r) (y.1 r)) := fun r F ↦ hσ fun Y ↦ F (Y r)
  have hσc : ∀ c : Ω, σ (cst S.U c) = cst S.U c := fun c ↦ hσ fun _ ↦ c
  have hVL : ∀ i : Fin n → I, S.VS i n ⊆
      funField S.U M.K fun y r ↦ S.pt r (i r) (y.1 r) := by
    rintro i x (hx | ⟨r, -, hx⟩)
    · exact map_cst_le_funField _ hx
    · exact funField_comp_le (fun Y : Fin n → Pt n p q Ω ↦ Y r)
        (fun y : (Fin n → I → ℕ) × (Fin p → Ω) ↦ fun r ↦ S.pt r (i r) (y.1 r)) hx
  have hS₁ := S.strong_VS i le_rfl
  have hS₂ := S.strong_VS j le_rfl
  have hkL : kOf (M.up S.U) (S.VS i n) ≤
      (M.up S.U).k ⊓ funField S.U M.K fun y r ↦ S.pt r (i r) (y.1 r) :=
    Subfield.closure_le.2 fun x hx ↦ ⟨hx.2, hVL i hx.1⟩
  have hvL : S.VS i n ∩ (M.up S.U).vert ⊆
      (M.up S.U).vert ∩ funField S.U M.K fun y r ↦ S.pt r (i r) (y.1 r) :=
    fun x hx ↦ ⟨hx.2, hVL i hx.1⟩
  have hCL : cOf (M.up S.U) (S.VS i n) ≤ funField S.U M.K fun y r ↦ S.pt r (i r) (y.1 r) :=
    sup_le (Subfield.closure_le.2 (hVL i)) ((HField.BS_mono hkL hvL).trans hσemb.BS_le)
  have hemb := hσemb.restrict hCL hkL hvL le_sup_right
  have himage : σ '' S.VS i n = S.VS j n := by
    ext x
    constructor
    · rintro ⟨x, hx | ⟨r, hr, F, hF, rfl⟩, rfl⟩
      · obtain ⟨c, hc, rfl⟩ := hx
        rw [hσc]
        exact Or.inl ⟨c, hc, rfl⟩
      · rw [hσN]
        exact Or.inr ⟨r, hr, F, hF, rfl⟩
    · rintro (hx | ⟨r, hr, F, hF, rfl⟩)
      · obtain ⟨c, hc, rfl⟩ := hx
        exact ⟨_, Or.inl ⟨c, hc, rfl⟩, hσc c⟩
      · exact ⟨_, Or.inr ⟨r, hr, F, hF, rfl⟩, hσN r F⟩
  have hfix : ∀ x ∈ S.VS i n, x ∈ S.P → σ x = x := by
    intro x hx hxP
    obtain ⟨r, hr⟩ := S.exists_coord hx
    obtain ⟨t, -, ht⟩ := S.exists_name hxP hr
    have h1 := hσN r fun Y ↦ Y (Sum.inl t)
    rwa [ht, ht] at h1
  have hinter : S.VS i n ∩ S.P = S.VS j n ∩ S.P :=
    Set.Subset.antisymm (S.VS_inter_P i j) (S.VS_inter_P j i)
  obtain ⟨g, hg, hgσ, hgP⟩ := exists_extend_id (S.model.up S.U) hemb himage
    (fun x hx ↦ hσS M.k x (hVL i hx)) (fun x hx l ↦ hσS (M.V l) x (hVL i hx)) hfix hinter hS₁ hS₂
    (S.union_P i).1 (S.union_P j).1 (S.linDisj_kOf i) (S.linDisj_kOf j) (S.union_P i).2
    (S.union_P j).2 (S.starClosed_P.BS_le S.model) (by
      intro ϑ hϑ₁ hϑP e he
      by_cases hall : ∀ l, e l ∈ S.VS i n
      · have h1 : (fun l ↦ ϑ (e l)) = fun l ↦ σ (e l) := funext fun l ↦ hϑ₁ _ (hall l)
        rw [h1]
        exact hσE e fun l ↦ hVL i (hall l)
      · push Not at hall
        obtain ⟨t₀, ht₀⟩ := hall
        -- names for the entries
        have h1 : ∀ t, ∃ (r : Fin n) (ν : Nm n p q Ω), (∀ l, t = t₀ ∨ r ≠ l → avoid l ν) ∧
            S.val i ν = e t ∧ S.val j ν = ϑ (e t) := by
          intro t
          by_cases htP : e t ∈ S.P
          · have h2 : e t ∈ (S.P : Set (UP S.U Ω)) := htP
            rw [S.range_ev] at h2
            obtain ⟨x, hx⟩ := h2
            refine ⟨t₀, Sum.inl x, fun _ _ ↦ trivial, hx, ?_⟩
            rw [hϑP _ htP]
            exact hx
          · have hV := (he t).resolve_right htP
            have ht : t ≠ t₀ := by
              rintro rfl
              exact ht₀ hV
            have h2 : ∃ (r : Fin n) (F : Pt n p q Ω → Ω),
                (germ S.U fun y ↦ F (S.pt r (i r) (y.1 r))) = e t := by
              rcases hV with ⟨c, -, hc⟩ | ⟨r, -, F, -, hF⟩
              · exact ⟨t₀, fun _ ↦ c, hc⟩
              · exact ⟨r, F, hF⟩
            obtain ⟨r, F, hF⟩ := h2
            refine ⟨r, Sum.inr (r, F), fun l hl ↦ hl.resolve_left ht, hF, ?_⟩
            rw [hϑ₁ _ hV, ← hF, hσN]
            rfl
        choose r ν hν hνi hνj using h1
        -- a coordinate that no name refers to
        have h2 : ∃ l, ∀ t, t = t₀ ∨ r t ≠ l := by
          by_contra h3
          push Not at h3
          have h4 : (Finset.univ : Finset (Fin n)) ⊆ (Finset.univ.erase t₀).image r := by
            intro l _
            obtain ⟨t, ht, htl⟩ := h3 l
            exact Finset.mem_image.2 ⟨t, Finset.mem_erase.2 ⟨ht, Finset.mem_univ t⟩, htl⟩
          have h5 := (Finset.card_le_card h4).trans Finset.card_image_le
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin] at h5
          have := S.pos
          omega
        obtain ⟨l, hl⟩ := h2
        have h3 := hE l ν fun t ↦ hν t l (hl t)
        simpa only [hνi, hνj] using h3)
  refine ⟨g, hg, hgP, fun r t ↦ ?_⟩
  have h1 : (germ S.U fun y ↦ S.pt r (i r) (y.1 r) t) ∈ S.VS i n := by
    refine Or.inr ⟨r, r.2, fun Y ↦ if Y t ∈ M.K then Y t else 0, fun Y ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with h1
      · exact h1
      · exact M.K.zero_mem
    · congr 1
      funext y
      exact ite_eq_left (S.pt_mem r (i r) (y.1 r) t)
  rw [hgσ _ h1]
  exact hσN r fun Y ↦ Y t

/-- Step 5 of the proof: a formula has the same truth value for two tuples of indices with the same
colours. -/
theorem sat_iff {i j : Fin n → I} (hW : ∀ r, S.W.map (S.pt r (i r)) = S.W.map (S.pt r (j r)))
    (hE : ∀ (l : Fin n) (ν : Fin n → Nm n p q Ω), (∀ t, avoid l (ν t)) →
      ((fun t ↦ S.val i (ν t)) ∈ (M.up S.U).E ↔ (fun t ↦ S.val j (ν t)) ∈ (M.up S.U).E))
    (hc : ∀ t, (germ S.U fun y ↦ y.2 t) ∈ S.P)
    (φ : Language.ring.BoundedFormula (Fin p ⊕ (Fin n × Fin q)) 0) :
    (∀ᶠ y : (Fin n → I → ℕ) × (Fin p → Ω) in S.U,
        Sat M.K φ (Sum.elim y.2 fun x ↦ S.b x.1 (y.1 x.1 (i x.1)) x.2) Fin.elim0) ↔
      ∀ᶠ y : (Fin n → I → ℕ) × (Fin p → Ω) in S.U,
        Sat M.K φ (Sum.elim y.2 fun x ↦ S.b x.1 (y.1 x.1 (j x.1)) x.2) Fin.elim0 := by
  obtain ⟨g, hg, hgP, hgt⟩ := S.exists_iso hW hE
  let v : (Fin n → I) → Fin p ⊕ (Fin n × Fin q) → (Fin n → I → ℕ) × (Fin p → Ω) → Ω :=
    fun i t y ↦ Sum.elim y.2 (fun x ↦ S.b x.1 (y.1 x.1 (i x.1)) x.2) t
  have key : ∀ i : Fin n → I, Sat (M.up S.U).K φ (fun t ↦ germ S.U (v i t)) Fin.elim0 ↔
      ∀ᶠ y : (Fin n → I → ℕ) × (Fin p → Ω) in S.U,
        Sat M.K φ (Sum.elim y.2 fun x ↦ S.b x.1 (y.1 x.1 (i x.1)) x.2) Fin.elim0 := by
    intro i
    have h1 := sat_germ (U := S.U) M.K φ (v i) Fin.elim0
    have h2 : (fun j ↦ germ S.U ((Fin.elim0 : Fin 0 → (Fin n → I → ℕ) × (Fin p → Ω) → Ω) j)) =
        Fin.elim0 := funext fun j ↦ j.elim0
    rw [h2] at h1
    refine h1.trans (Filter.eventually_congr (Eventually.of_forall fun y ↦ ?_))
    have h3 : (fun j ↦ (Fin.elim0 : Fin 0 → (Fin n → I → ℕ) × (Fin p → Ω) → Ω) j y) =
        Fin.elim0 := funext fun j ↦ j.elim0
    rw [h3]
  rw [← key, ← key]
  have hmem : ∀ t, germ S.U (v i t) ∈ cOf (M.up S.U) (S.VS i n ∪ S.P) := by
    have h1 : S.VS i n ∪ S.P ⊆ cOf (M.up S.U) (S.VS i n ∪ S.P) :=
      Subfield.subset_closure.trans
        (le_sup_left : Subfield.closure (S.VS i n ∪ S.P) ≤ cOf (M.up S.U) (S.VS i n ∪ S.P))
    rintro (t | ⟨r, t⟩)
    · exact h1 (Or.inr (hc t))
    · refine h1 (Or.inl (Or.inr ⟨r, r.2, ?_⟩))
      classical
      refine ⟨fun Y ↦ if Y (Sum.inr t) ∈ M.K then Y (Sum.inr t) else 0, fun Y ↦ ?_, ?_⟩
      · dsimp only
        split_ifs with h2
        · exact h2
        · exact M.K.zero_mem
      · congr 1
        funext y
        exact ite_eq_left (S.pt_mem r (i r) (y.1 r) (Sum.inr t))
  have hgv : (fun t ↦ g (germ S.U (v i t))) = fun t ↦ germ S.U (v j t) := by
    funext t
    rcases t with t | ⟨r, t⟩
    · exact hgP _ (hc t)
    · exact hgt r (Sum.inr t)
  have h1 := hg.sat_iff φ (S.model.up S.U) (S.model.up S.U) (S.union_P i).2 _ Fin.elim0 hmem
    fun j ↦ j.elim0
  have h2 : (fun j ↦ g ((Fin.elim0 : Fin 0 → UP S.U Ω) j)) = Fin.elim0 := funext fun j ↦ j.elim0
  rw [h1, hgv, h2]

end Setting

/-- Theorem 7.4 of the paper: no formula has the `n`-independence property in the field. -/
theorem IsModel.not_ip {G : GeneralTypeFacts} {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    {n : ℕ} {k₀ : Subfield Ω} [IsAlgClosed k₀] {M : HField n Ω} (h : IsModel G k₀ M) (hn : 2 ≤ n)
    {p q : ℕ} (φ : Language.ring.BoundedFormula (Fin p ⊕ (Fin n × Fin q)) 0)
    (b : Fin n → ℕ → Fin q → Ω) (hb : ∀ l m t, b l m t ∈ M.K) :
    ¬ ∀ (N : ℕ) (R : Set (Fin n → ℕ)), ∃ c : Fin p → Ω, (∀ t, c t ∈ M.K) ∧
      ∀ m : Fin n → ℕ, (∀ l, m l < N) →
        (Sat M.K φ (Sum.elim c fun x ↦ b x.1 (m x.1) x.2) Fin.elim0 ↔ m ∈ R) := by
  classical
  intro hIP
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have : Nonempty (Col (n + 1) p q Ω) := ⟨(fun _ ↦ none, ∅)⟩
  obtain ⟨I, R, hR⟩ := exists_colours (Col (n + 1) p q Ω) n
  obtain ⟨W, hW⟩ := exists_separating I
  -- the ultrafilter
  let Q : Fin p ⊕ (Fin (n + 1) → I) → (Fin (n + 1) → I → ℕ) → (Fin p → Ω) → Prop :=
    Sum.elim (fun t _ c ↦ c t ∈ M.K) fun i μ c ↦
      (Sat M.K φ (Sum.elim c fun x ↦ b x.1 (μ x.1 (i x.1)) x.2) Fin.elim0 ↔ i ∈ R)
  obtain ⟨U, hU1, hU2⟩ := exists_realize (W := tensor W (n + 1)) Q (by
    intro S
    let T : Finset (Fin (n + 1) → I) := S.preimage Sum.inr Sum.inr_injective.injOn
    have h1 : ∀ᶠ μ : Fin (n + 1) → I → ℕ in tensor W (n + 1), ∀ i ∈ T, ∀ j ∈ T, ∀ l,
        i l ≠ j l → μ l (i l) ≠ μ l (j l) := by
      refine (Filter.eventually_all_finset T).2 fun i _ ↦
        (Filter.eventually_all_finset T).2 fun j _ ↦ eventually_forall.2 fun l ↦ ?_
      by_cases hij : i l = j l
      · exact Eventually.of_forall fun μ h2 ↦ absurd hij h2
      · exact (((eventually_tensor_apply (W := W) l).2 (hW _ _ hij))).mono fun μ hμ _ ↦ hμ
    refine h1.mono fun μ hμ ↦ ?_
    obtain ⟨c, hc, hcR⟩ := hIP ((T.sup fun i ↦ Finset.univ.sup fun l ↦ μ l (i l)) + 1)
      {m | ∃ i ∈ T, i ∈ R ∧ m = fun l ↦ μ l (i l)}
    refine ⟨c, ?_⟩
    rintro (t | i) hi
    · exact hc t
    · have hiT : i ∈ T := Finset.mem_preimage.2 hi
      refine (hcR (fun l ↦ μ l (i l)) fun l ↦ Nat.lt_succ_of_le ?_).trans ?_
      · exact (Finset.le_sup (f := fun l ↦ μ l (i l)) (Finset.mem_univ l)).trans
          (Finset.le_sup (f := fun i ↦ Finset.univ.sup fun l ↦ μ l (i l)) hiT)
      · constructor
        · rintro ⟨j, hj, hjR, hij⟩
          have h2 : i = j := by
            funext l
            by_contra h3
            exact hμ i hiT j hj l h3 (congrFun hij l)
          rw [h2]
          exact hjR
        · exact fun hiR ↦ ⟨i, hiT, hiR, rfl⟩)
  -- the small substructure
  obtain ⟨P, ev, hP, hcP, hPK, hsmall⟩ := exists_small (U := U) (n := n + 1) M.K (sorts U M.K) rfl
    (by
      rintro (_ | r)
      · exact subset_rfl
      · exact funField_le _) (c := fun t ↦ germ U fun y ↦ y.2 t)
    fun t ↦ germ_mem_prodField.2 (hU2 (Sum.inl t))
  have hg : ∀ (r : Fin (n + 1)) (x : Tm (n + 1) p Ω), ∃ g : (I → ℕ) → Ω, (∀ μ, g μ ∈ M.K) ∧
      (ev x ∈ funField U M.K (fun y ↦ y.1 r) → germ U (fun y ↦ g (y.1 r)) = ev x) := by
    intro r x
    by_cases h1 : ev x ∈ funField U M.K fun y ↦ y.1 r
    · obtain ⟨g, hgK, hg⟩ := h1
      exact ⟨g, hgK, fun _ ↦ hg⟩
    · exact ⟨fun _ ↦ 0, fun _ ↦ M.K.zero_mem, fun h2 ↦ absurd h2 h1⟩
  choose g hgK hgev using hg
  let S : Setting G k₀ M p q I :=
    ⟨h, n.succ_pos, W, U, hU1, b, hb, P, ev, hP, hPK, hsmall, g, hgK, hgev⟩
  -- the colours
  let col : Fin (n + 1) → (Fin (n + 1) → I) → Col (n + 1) p q Ω := fun l i ↦
    (fun r ↦ if r = l then none else some (W.map (S.pt r (i r))),
      {ν | (∀ t, Setting.avoid l (ν t)) ∧ (fun t ↦ S.val i (ν t)) ∈ (M.up U).E})
  have hcol : ∀ l i j, (∀ r, r ≠ l → i r = j r) → ∀ ν : Nm (n + 1) p q Ω, Setting.avoid l ν →
      S.val i ν = S.val j ν := by
    rintro l i j hij (x | ⟨r, F⟩) hν
    · rfl
    · change (germ U fun y ↦ F (S.pt r (i r) (y.1 r))) = germ U fun y ↦ F (S.pt r (j r) (y.1 r))
      rw [hij r hν]
  obtain ⟨i, hi, j, hj, hij⟩ := hR col fun l i j hlij ↦ by
    refine Prod.ext (funext fun r ↦ ?_) (Set.ext fun ν ↦ ?_)
    · by_cases hr : r = l
      · simp only [col, hr, ite_true]
      · simp only [col, hr, ite_false, hlij r hr]
    · refine and_congr_right fun hν ↦ ?_
      have h1 : (fun t ↦ S.val i (ν t)) = fun t ↦ S.val j (ν t) :=
        funext fun t ↦ hcol l i j hlij _ (hν t)
      rw [h1]
  have hW' : ∀ r, S.W.map (S.pt r (i r)) = S.W.map (S.pt r (j r)) := by
    intro r
    obtain ⟨l, hl⟩ : ∃ l : Fin (n + 1), r ≠ l := by
      by_cases hr : r = 0
      · exact ⟨⟨1, by omega⟩, fun h1 ↦ by simp [hr, Fin.ext_iff] at h1⟩
      · exact ⟨0, hr⟩
    have h1 := congrFun (congrArg Prod.fst (hij l)) r
    simp only [col, hl, ite_false] at h1
    exact Option.some_injective _ h1
  have hE : ∀ (l : Fin (n + 1)) (ν : Fin (n + 1) → Nm (n + 1) p q Ω),
      (∀ t, Setting.avoid l (ν t)) → ((fun t ↦ S.val i (ν t)) ∈ (M.up S.U).E ↔
        (fun t ↦ S.val j (ν t)) ∈ (M.up S.U).E) := by
    intro l ν hν
    have h1 := Set.ext_iff.1 (congrArg Prod.snd (hij l)) ν
    exact ⟨fun h2 ↦ (h1.1 ⟨hν, h2⟩).2, fun h2 ↦ (h1.2 ⟨hν, h2⟩).2⟩
  have h1 := S.sat_iff hW' hE hcP φ
  have h2 : ∀ᶠ y : (Fin (n + 1) → I → ℕ) × (Fin p → Ω) in U,
      Sat M.K φ (Sum.elim y.2 fun x ↦ b x.1 (y.1 x.1 (i x.1)) x.2) Fin.elim0 :=
    (hU2 (Sum.inr i)).mono fun y hy ↦ hy.2 hi
  obtain ⟨y, hy, hy'⟩ := ((h1.1 h2).and (hU2 (Sum.inr j))).exists
  exact hj (hy'.1 hy)

end P0096
