module

public import Formalized.P0109.General.Criterion.Equivariant
public import Formalized.P0109.General.Criterion.FiniteIndex
public import Formalized.P0109.General.Criterion.Words
public import Formalized.P0109.General.Groups
public import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Group

/-!
# A criterion for the definability of finite central extensions

Let `Q` be an interpretable group in an o-minimal structure. We show that all central extensions of
`Q` by finite groups are definable, if this is true for enough subgroups of `Q`.

* `IsSmall D H`: the subgroup `H` is definable, and all its definable subgroups are `Nice`. In the
  induction on the dimension this holds for all proper definable subgroups of a definably connected
  group (`isSmall_of_ne_top`).
* `nice_of_linked`, `nice_of_chain`: **the criterion**. Let `H` and `K₀, …, Kᵣ` be small subgroups
  such that every element of `Q` is a product of `l` elements of the groups `Kᵢ`. Suppose that for
  each `i < r` almost all elements of `Q` lie in finitely many double cosets of `H` and `Kᵢ ∩ Kᵢ₊₁`.
  Then `Q` is `Nice`. Here *almost all* refers to any proper filter on `Q` that is invariant under
  right translations. For example, one can take the sets whose complement has a smaller dimension.

*Idea of the proof.* Let `1 → Γ → E → Q → 1` be a central extension, and write `E_K` for the
preimage of a subgroup `K`. The products `a * y * b` with `a ∈ E_H`, `b ∈ E_K` and finitely many
`y ∈ E` give a definable structure on the preimage of a union `V` of double cosets, and the
multiplication by elements of `E_K` from the right is definable for it. If `K'` is another subgroup,
and `V` is a union of finitely many double cosets of `H` and `K ∩ K'`, then `K` and `K'` give the
same structure on the preimage of `V`. So all `Kᵢ` give the same structure on the preimage of a
large set, and the multiplication by elements of each `E_Kᵢ` is definable. Two elements of `E` are
equal if they have the same product with one element from the left. So the multiplication of `E` is
definable, if we write the elements of `E` as products of elements of the groups `E_Kᵢ`.
-/

@[expose] public section

-- All statements are about o-minimal expansions of dense linear orders without endpoints.
set_option linter.unusedSectionVars false

open FirstOrder FirstOrder.Language Set
open scoped Pointwise

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]
  {Q : Type w} [Group Q] {D : L.InterpGroup M Q}

/-! ### Small subgroups, and the criterion -/

variable (D) in
/-- The subgroup `H` is definable, and all its definable subgroups are `Nice`. In the induction on
the dimension this holds for all definable subgroups of smaller dimension. -/
def IsSmall (H : Subgroup Q) : Prop :=
  D.IsDefinable (H : Set Q) ∧
    ∀ (H' : Subgroup Q) (hH' : D.IsDefinable (H' : Set Q)), H' ≤ H → Nice (D.subgroup H' hH')

/-- Definable subgroups of smaller dimension are small, by the induction hypothesis. -/
theorem isSmall_of_dim_lt (hD : IsTame D)
    (ih : ∀ (Q' : Type w) [Group Q'] (D' : L.InterpGroup M Q'), IsTame D' → dim D' < dim D →
      Nice D')
    {H : Subgroup Q} {hH : D.IsDefinable (H : Set Q)} (h : dim (D.subgroup H hH) < dim D) :
    IsSmall D H :=
  ⟨hH, fun _ hH' h' => ih _ _ (hD.subgroup hH') ((dim_subgroup_mono hH hH' h').trans_lt h)⟩

/-- In a definably connected group all proper definable subgroups are small, by the induction
hypothesis. -/
theorem isSmall_of_ne_top (hD : IsTame D) (hc : IsDefinablyConnected D)
    (ih : ∀ (Q' : Type w) [Group Q'] (D' : L.InterpGroup M Q'), IsTame D' → dim D' < dim D →
      Nice D')
    {H : Subgroup Q} (hH : D.IsDefinable (H : Set Q)) (h : H ≠ ⊤) : IsSmall D H :=
  isSmall_of_dim_lt hD ih (dim_subgroup_lt hD hc hH h)

/-- Small subgroups are `Nice`. -/
theorem IsSmall.nice {H : Subgroup Q} (hH : IsSmall D H) : Nice (D.subgroup H hH.1) :=
  hH.2 H hH.1 le_rfl

/-- Definable subgroups of small subgroups are small. -/
theorem IsSmall.mono {H H' : Subgroup Q} (hH : IsSmall D H) (hH' : D.IsDefinable (H' : Set Q))
    (h : H' ≤ H) : IsSmall D H' :=
  ⟨hH', fun H'' hH'' h' => hH.2 H'' hH'' (h'.trans h)⟩

variable (D) in
/-- Let `F` be a filter on `Q` and let `H` be a subgroup. Two subgroups `K` and `K'` are *linked*
if there are a definable subgroup `B` of `K ∩ K'` and a finite set `X` such that the union of the
double cosets `H x B`, `x ∈ X`, belongs to `F`. -/
def Linked (F : Filter Q) (H K K' : Subgroup Q) : Prop :=
  ∃ (B : Subgroup Q) (X : Set Q), D.IsDefinable (B : Set Q) ∧ B ≤ K ∧ B ≤ K' ∧ X.Finite ∧
    {g | ∃ h ∈ H, ∃ x ∈ X, ∃ b ∈ B, g = h * x * b} ∈ F

/-- The intersection of a small subgroup with a conjugate of a definable subgroup. -/
theorem IsSmall.exists_inter_conj {H K : Subgroup Q} (hH : IsSmall D H)
    (hK : D.IsDefinable (K : Set Q)) (g : Q) :
    ∃ (R : Subgroup Q) (hR : D.IsDefinable (R : Set Q)),
      FiniteIndexDefinable (D.subgroup R hR) ∧ ∀ q, q ∈ R ↔ q ∈ H ∧ g⁻¹ * q * g ∈ K := by
  let := plots D
  have := isSort_plots D
  have := definableMul_plots D
  let R : Subgroup Q := H ⊓ K.comap (MulAut.conj g⁻¹).toMonoidHom
  have hRmem (q : Q) : q ∈ R ↔ q ∈ H ∧ g⁻¹ * q * g ∈ K := by
    refine and_congr_right fun _ => ?_
    change g⁻¹ * q * g⁻¹⁻¹ ∈ K ↔ _
    rw [inv_inv]
  have hR : D.IsDefinable (R : Set Q) := by
    refine isDefinable_iff_plots.2 ((congrArg _ (funext fun q => propext (hRmem q))).mpr (.and
      (isDefinable_iff_plots.1 hH.1) ?_))
    exact DefinableOver.comp (g := fun q : Q => g⁻¹ * q * g) (isDefinable_iff_plots.1 hK)
      (by fun_prop)
  exact ⟨R, hR, (hH.2 R hR inf_le_left).finiteIndexDefinable, hRmem⟩

section Extension

variable {Γ E : Type w} [CommGroup Γ] [Finite Γ] [Group E] {S : GroupExtension Γ E Q}

/-- An element of `E` over a double coset is a product of the form `a * y * b`. -/
theorem exists_tripleProd_eq {H K : Subgroup Q} {Y : Type*} {j : Y → E} {e : E} {h b : Q} {y : Y}
    (hh : h ∈ H) (hb : b ∈ K) (he : S.rightHom e = h * S.rightHom (j y) * b) :
    ∃ z, tripleProd S H K j z = e := by
  obtain ⟨b, rfl⟩ := S.rightHom_surjective b
  have ha : e * b⁻¹ * (j y)⁻¹ ∈ H.comap S.rightHom := by
    rw [Subgroup.mem_comap, map_mul, map_mul, he, map_inv, map_inv, mul_inv_cancel_right,
      mul_inv_cancel_right]
    exact hh
  refine ⟨((⟨_, ha⟩, y), ⟨b, hb⟩), ?_⟩
  change e * b⁻¹ * (j y)⁻¹ * j y * b = e
  group

/-- The extension in the criterion `nice_of_linked` is definable, if the first subgroup `K i₀` is
linked to at least one of the subgroups. -/
theorem isDefinableExt_of_linked [Nonempty M] (hS : S.inl.range ≤ Subgroup.center E) (F : Filter Q)
    [F.NeBot] (hF : ∀ g : Q, Filter.Tendsto (· * g) F F) {H : Subgroup Q} (hH : IsSmall D H)
    {ι : Type*} [Finite ι] {K : ι → Subgroup Q} (hK : ∀ i, IsSmall D (K i)) (i₀ : ι)
    (hbase : ∃ i, Linked D F H (K i₀) (K i))
    (hlink : ∀ i, Relation.ReflTransGen (fun i j => Linked D F H (K i) (K j)) i₀ i)
    {l : ℕ} (hl : (⋃ i, (K i : Set Q)) ^ l = univ) : IsDefinableExt D S := by
  classical
  have : Infinite M := NoMaxOrder.infinite
  have : Nonempty ι := ⟨i₀⟩
  -- A finite set of representatives of double cosets for all links.
  have hX (i i' : ι) : ∃ X : Set Q, X.Finite ∧ (Linked D F H (K i) (K i') →
      {g | ∃ h ∈ H, ∃ x ∈ X, ∃ b ∈ K i ⊓ K i', g = h * x * b} ∈ F) := by
    by_cases h : Linked D F H (K i) (K i')
    · obtain ⟨B, X, -, hB, hB', hX, hXF⟩ := h
      refine ⟨X, hX, fun _ => Filter.mem_of_superset hXF ?_⟩
      rintro g ⟨h, hh, x, hx, b, hb, rfl⟩
      exact ⟨h, hh, x, hx, b, ⟨hB hb, hB' hb⟩, rfl⟩
    · exact ⟨∅, finite_empty, fun h' => (h h').elim⟩
  choose X hXf hXF using hX
  let Y : Set Q := ⋃ i, ⋃ i', X i i'
  have hY : Y.Finite := finite_iUnion fun i => finite_iUnion fun i' => hXf i i'
  have := hY.to_subtype
  choose j hj using fun y : Y => S.rightHom_surjective y
  -- The union of the double cosets of `H` and `K i ∩ K i'`.
  let W (i i' : ι) : Set Q := {g | ∃ h ∈ H, ∃ y : Y, ∃ b ∈ K i ⊓ K i', g = h * S.rightHom (j y) * b}
  have hWF (i i' : ι) (h : Linked D F H (K i) (K i')) : W i i' ∈ F := by
    refine Filter.mem_of_superset (hXF i i' h) ?_
    rintro g ⟨h, hh, x, hx, b, hb, rfl⟩
    exact ⟨h, hh, ⟨x, mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨i', hx⟩⟩⟩, b, hb, by rw [hj]⟩
  have : Nonempty Y := by
    obtain ⟨i, hi⟩ := hbase
    obtain ⟨g, h, hh, y, -⟩ := Filter.nonempty_of_mem (hWF i₀ i hi)
    exact ⟨y⟩
  -- The preimages of `H` and of `K i` as interpretable groups.
  obtain ⟨DH, hDH⟩ := exists_interpGroup_comap hS hH.nice
  choose DK hDK using fun i => exists_interpGroup_comap hS (hK i).nice
  let := plots D
  have := isSort_plots D
  have := definableMul_plots D
  let := plots DH
  have := isSort_plots DH
  let (i : ι) : PlotSpace L M ((K i).comap S.rightHom) := plots (DK i)
  have (i : ι) : IsSort L M ((K i).comap S.rightHom) := isSort_plots (DK i)
  have (i : ι) : DefinableMul L M ((K i).comap S.rightHom) := definableMul_plots (DK i)
  let := PlotSpace.discrete L M Y
  have := isSort_discrete L M Y
  have hKi (i : ι) : D.IsDefinable (K i : Set Q) := (hK i).1
  let f (i : ι) : (H.comap S.rightHom × Y) × (K i).comap S.rightHom → E := tripleProd S H (K i) j
  have hfπ (i : ι) : L.DefinableOver (univ : Set M) fun p => S.rightHom (f i p) :=
    definableOver_rightHom_tripleProd hDH (hDK i)
  have hKK (i i' : ι) : D.IsDefinable ((K i ⊓ K i' : Subgroup Q) : Set Q) := (hKi i).inter (hKi i')
  have hWD (i i' : ι) : L.DefinableOver (univ : Set M) fun q => q ∈ W i i' := by
    have hH' : L.DefinableOver (univ : Set M) fun q => q ∈ H := isDefinable_iff_plots.1 hH.1
    have hKK' : L.DefinableOver (univ : Set M) fun q => q ∈ K i ⊓ K i' :=
      isDefinable_iff_plots.1 (hKK i i')
    have hj' : L.DefinableOver (univ : Set M) fun y => S.rightHom (j y) := .discrete_map _
    refine .exists_sort (.and (hH'.comp .snd) (.exists_sort (.exists_sort (.and (hKK'.comp .snd)
      (.eq_sort (.comp .fst (.comp .fst .fst)) (.mul_group (.mul_group
        (.comp .snd (.comp .fst .fst)) (hj'.comp (.comp .snd .fst))) .snd))))))
  -- Over a set of the filter the parametrizations for `i₀` and `i` agree.
  have hchain (i : ι) : ∃ V ∈ F, L.DefinableOver (univ : Set M) (fun q => q ∈ V) ∧
      (∀ q ∈ V, ∃ h ∈ H, ∃ y : Y, ∃ b ∈ K i, q = h * S.rightHom (j y) * b) ∧
        L.DefinableOver (univ : Set M) fun p : ((H.comap S.rightHom × Y) ×
          (K i₀).comap S.rightHom) × ((H.comap S.rightHom × Y) × (K i).comap S.rightHom) =>
            S.rightHom (f i₀ p.1) ∈ V ∧ f i₀ p.1 = f i p.2 := by
    induction hlink i with
    | refl =>
      obtain ⟨i, hi⟩ := hbase
      refine ⟨W i₀ i, hWF i₀ i hi, hWD i₀ i, ?_, .and ((hWD i₀ i).comp ((hfπ i₀).comp .fst))
        (definableOver_tripleProd_eq hS hDH (hDK i₀) (hH.exists_inter_conj (hKi i₀)))⟩
      rintro q ⟨h, hh, y, b, hb, rfl⟩
      exact ⟨h, hh, y, b, hb.1, rfl⟩
    | @tail a b _ hab ih =>
      obtain ⟨V, hVF, hVD, hV, hVf⟩ := ih
      refine ⟨V ∩ W a b, Filter.inter_mem hVF (hWF a b hab), .and hVD (hWD a b), ?_, ?_⟩
      · rintro q ⟨-, h, hh, y, b, hb, rfl⟩
        exact ⟨h, hh, y, b, hb.2, rfl⟩
      · have h₁ := definableOver_tripleProd_eq' hS hDH (hDK a) (hDK b)
          (hH.exists_inter_conj (hKi a)) (hH.exists_inter_conj (hKi b)) (hKK' := hKK a b)
          ((hK a).2 _ (hKK a b) inf_le_left).finiteIndexDefinable
          (isDefinable_iff_plots.2 (hWD a b)) fun q hq => hq
        have h₂ : L.DefinableOver (univ : Set M) fun p : ((H.comap S.rightHom × Y) ×
            (K i₀).comap S.rightHom) × ((H.comap S.rightHom × Y) × (K b).comap S.rightHom) =>
              ∃ q : (H.comap S.rightHom × Y) × (K a).comap S.rightHom,
                (S.rightHom (f i₀ p.1) ∈ V ∧ f i₀ p.1 = f a q) ∧
                  S.rightHom (f a q) ∈ W a b ∧ f a q = f b p.2 :=
          .exists_sort (.and (hVf.comp (.prodMk (.comp .fst .fst) .snd))
            (h₁.comp (.prodMk .snd (.comp .snd .fst))))
        refine (congrArg _ (funext fun p => propext ?_)).mp h₂
        constructor
        · rintro ⟨q, ⟨h₃, h₄⟩, h₅, h₆⟩
          exact ⟨⟨h₃, h₄ ▸ h₅⟩, h₄.trans h₆⟩
        · rintro ⟨⟨h₃, h₄⟩, h₅⟩
          obtain ⟨h, hh, y, c, hc, h₆⟩ := h₄
          obtain ⟨q, hq⟩ : ∃ q, f a q = f i₀ p.1 := exists_tripleProd_eq hh hc.1 h₆
          exact ⟨q, ⟨h₃, hq.symm⟩, hq ▸ ⟨h, hh, y, c, hc, h₆⟩, hq.trans h₅⟩
  choose V hVF hVD hV hVf using hchain
  -- The common part.
  let U : Set Q := ⋂ i, V i
  have hUF : U ∈ F := Filter.iInter_mem.2 hVF
  have hUD : L.DefinableOver (univ : Set M) fun q => q ∈ U := by
    refine (congrArg _ (funext fun q => propext mem_iInter.symm)).mp (.forall_finite hVD)
  have hfU (i : ι) (e : E) (he : S.rightHom e ∈ U) : ∃ z, f i z = e := by
    obtain ⟨h, hh, y, b, hb, h₁⟩ := hV i _ (mem_iInter.1 he i)
    exact exists_tripleProd_eq hh hb h₁
  have hgood (i : ι) : IsGood L M S.rightHom F U (f i₀)
      (Subtype.val : (K i).comap S.rightHom → E) := by
    have h₀ : L.DefinableOver (univ : Set M) fun e : (K i).comap S.rightHom => S.rightHom e :=
      isDefinableHom_iff_plots.1 (hDK i)
    refine ⟨h₀, {p | p.1 ∈ U ∧ p.1 * S.rightHom (p.2 : E) ∈ U}, ?_, fun b => ?_,
      fun _ _ h => h, ?_⟩
    · exact .and (hUD.comp .fst) (hUD.comp (.mul_group .fst (h₀.comp .snd)))
    · exact Filter.inter_mem hUF (hF (S.rightHom (b : E)) hUF)
    · have hmul (q : (H.comap S.rightHom × Y) × (K i).comap S.rightHom)
          (b : (K i).comap S.rightHom) : f i (q.1, q.2 * b) = f i q * b := by
        simp only [f, tripleProd, Subgroup.coe_mul, mul_assoc]
      have h₁ : L.DefinableOver (univ : Set M) fun p : (((H.comap S.rightHom × Y) ×
          (K i₀).comap S.rightHom) × (K i).comap S.rightHom) × ((H.comap S.rightHom × Y) ×
            (K i₀).comap S.rightHom) => (∃ q : (H.comap S.rightHom × Y) × (K i).comap S.rightHom,
              (S.rightHom (f i₀ p.1.1) ∈ V i ∧ f i₀ p.1.1 = f i q) ∧
                S.rightHom (f i₀ p.2) ∈ V i ∧ f i₀ p.2 = f i (q.1, q.2 * p.1.2)) ∧
              S.rightHom (f i₀ p.1.1) ∈ U ∧ S.rightHom (f i₀ p.1.1) * S.rightHom (p.1.2 : E) ∈ U :=
        .and (.exists_sort (.and ((hVf i).comp (.prodMk (.comp .fst (.comp .fst .fst)) .snd))
          ((hVf i).comp (.prodMk (.comp .snd .fst) (.prodMk (.comp .fst .snd)
            (.mul_group (.comp .snd .snd) (.comp .snd (.comp .fst .fst))))))))
          (.and (hUD.comp ((hfπ i₀).comp (.comp .fst .fst))) (hUD.comp (.mul_group
            ((hfπ i₀).comp (.comp .fst .fst)) (h₀.comp (.comp .snd .fst)))))
      refine (congrArg _ (funext fun p => propext ?_)).mp h₁
      constructor
      · rintro ⟨⟨q, ⟨-, h₂⟩, -, h₃⟩, h₄⟩
        refine ⟨h₄, ?_⟩
        rw [h₂, h₃, hmul]
      · rintro ⟨⟨h₂, h₃⟩, h₄⟩
        obtain ⟨q, hq⟩ := hfU i _ h₂
        refine ⟨⟨q, ⟨mem_iInter.1 h₂ i, hq.symm⟩, ?_, ?_⟩, h₂, h₃⟩
        · rw [← h₄, map_mul]
          exact mem_iInter.1 h₃ i
        · rw [hmul, hq, h₄]
  obtain ⟨Z, _, _, g, hg, hgs⟩ := exists_isGood_iUnion hgood
  -- Every element of `E` is a product of `l + 1` elements of the preimages of the `K i`.
  let T : Set E := ⋃ i, {e | S.rightHom e ∈ K i}
  have hTg : T ⊆ range g := by
    intro e he
    obtain ⟨i, hi⟩ := mem_iUnion.1 he
    exact hgs i ⟨e, hi⟩
  obtain ⟨Z', _, _, g', hg', hT'⟩ := hg.exists_pow hF (hfU i₀) hTg l
  have hsurj : Function.Surjective g' := by
    intro e
    have h₁ : S.rightHom '' T = ⋃ i, (K i : Set Q) := by
      ext q
      obtain ⟨e, rfl⟩ := S.rightHom_surjective q
      constructor
      · rintro ⟨e', he', h⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 he'
        exact mem_iUnion.2 ⟨i, h ▸ hi⟩
      · intro hq
        obtain ⟨i, hi⟩ := mem_iUnion.1 hq
        exact ⟨e, mem_iUnion.2 ⟨i, hi⟩, rfl⟩
    have h₂ : S.rightHom '' (T ^ l) = univ := by rw [Set.image_pow, h₁, hl]
    obtain ⟨t, ht, hte⟩ := h₂.ge (mem_univ (S.rightHom e))
    refine hT' ?_
    rw [pow_succ, ← mul_inv_cancel_left t e]
    refine Set.mul_mem_mul ht (mem_iUnion.2 ⟨i₀, ?_⟩)
    change S.rightHom (t⁻¹ * e) ∈ K i₀
    rw [map_mul, map_inv, hte, inv_mul_cancel]
    exact one_mem _
  obtain ⟨DE, hDE⟩ := exists_interpGroup_of_isGood hF S.rightHom_surjective (hfU i₀) hg' hsurj
  exact isDefinableExt_of_interpGroup (DE := DE) (isDefinableHom_iff_plots.2 hDE)

end Extension

/-- **The criterion.** Let `F` be a proper filter on `Q` that is invariant under right translations
(think of the sets with a complement of smaller dimension). Let `H` and `K i` be small subgroups
such that all `K i` are linked by chains, and such that every element of `Q` is a product of `l`
elements of the `K i`. Then `Q` is `Nice`.

A definable structure on the preimage of the open part of `H \ Q` is determined by its equivariance
under one of the groups `K i`, and all `K i` give the same structure. -/
theorem nice_of_linked (F : Filter Q) [F.NeBot] (hF : ∀ g : Q, Filter.Tendsto (· * g) F F)
    {H : Subgroup Q} (hH : IsSmall D H) {ι : Type*} [Finite ι] {K : ι → Subgroup Q}
    (hK : ∀ i, IsSmall D (K i)) (i₀ : ι)
    (hlink : ∀ i, Relation.ReflTransGen (fun i j => Linked D F H (K i) (K j)) i₀ i)
    {l : ℕ} (hl : (⋃ i, (K i : Set Q)) ^ l = univ) : Nice D := by
  refine ⟨fun Γ E _ _ _ S hS => ?_, finiteIndexDefinable_of_generated (hK := fun i => (hK i).1)
    (fun i => (hK i).nice.finiteIndexDefinable) hl⟩
  cases isEmpty_or_nonempty M with
  | inl hM => exact isDefinableExt_of_isEmpty
  | inr hM =>
    by_cases hbase : ∃ i, Linked D F H (K i₀) (K i)
    · exact isDefinableExt_of_linked hS F hF hH hK i₀ hbase hlink hl
    · -- Then all subgroups `K i` are equal to `K i₀`, so this is the whole group.
      have h₁ (i : ι) : i₀ = i := by
        obtain h | ⟨j, hj, -⟩ := (hlink i).cases_head
        · exact h
        · exact (hbase ⟨j, hj⟩).elim
      have h₂ : (⋃ i, (K i : Set Q)) = (K i₀ : Set Q) := by
        ext q
        rw [mem_iUnion]
        exact ⟨fun ⟨i, hi⟩ => h₁ i ▸ hi, fun h => ⟨i₀, h⟩⟩
      have h₃ : K i₀ = ⊤ := by
        refine eq_top_iff.2 fun q _ => ?_
        have h₄ : q ∈ (K i₀ : Set Q) ^ l := by
          rw [← h₂, hl]
          exact mem_univ q
        exact Subgroup.pow_subset subset_rfl h₄
      obtain ⟨s, hs⟩ := exists_isStructureOn hS (hK i₀).nice
      rw [h₃] at hs
      exact isDefinableExt_of_isStructureOn hS hs

/-- The criterion for a chain `K 0, K 1, …, K r` of small subgroups, each one linked to the next. -/
theorem nice_of_chain (F : Filter Q) [F.NeBot] (hF : ∀ g : Q, Filter.Tendsto (· * g) F F)
    {H : Subgroup Q} (hH : IsSmall D H) {r : ℕ} {K : ℕ → Subgroup Q}
    (hK : ∀ i ≤ r, IsSmall D (K i)) (hlink : ∀ i < r, Linked D F H (K i) (K (i + 1)))
    {l : ℕ} (hl : (⋃ i ≤ r, (K i : Set Q)) ^ l = univ) : Nice D := by
  refine nice_of_linked F hF hH (ι := Fin (r + 1)) (K := fun i => K i)
    (fun i => hK i (Nat.le_of_lt_succ i.2)) 0 (fun ⟨i, hi⟩ => ?_) (l := l) ?_
  · induction i with
    | zero => exact .refl
    | succ i ih => exact (ih (by omega)).tail (hlink i (by omega))
  · rw [← hl]
    congr 1
    ext g
    simp only [mem_iUnion, Fin.exists_iff, Nat.lt_succ_iff]

end P0109.General
