module

public import Formalized.Common.DefinableSort
public import Formalized.Common.ValuedFieldQE

/-!
# Algebraically closed valued fields and their sorts

Let `K` be a field with a nontrivial valuation, given by its valuation ring `O`
(`P0021.ValuedField`). We regard `K` as a structure for the language of rings with one more
relation, the divisibility with respect to `O`. The valuation is written multiplicatively: `v x` is
small if `x` is close to `0`, and `O = {x | v x ≤ 1}`.

We use four sorts: `K` itself, the value group with `0` (`P0021.Γ K`), the residue field
(`P0021.k K`), and the quotient `K/O` of the additive group (`P0021.D K`). They are sorts in the
sense of `Formalized.Common.DefinableSort`. *Definable* always means definable with parameters:
`Def[K] f` says that the map `f` between sorts of `K` is definable, and `DefSet[K] S` says that the
subset `S` of a sort is definable. The tactic `fun_prop` proves such statements.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u

namespace P0021

/-- A field with a nontrivial valuation. The valuation is given by its valuation ring. -/
class ValuedField (K : Type u) [Field K] where
  /-- The valuation ring. -/
  O : ValuationSubring K
  /-- The valuation is not trivial. -/
  ne_top : O ≠ ⊤

variable (K : Type u) [Field K] [ValuedField K]

/-- The valuation ring. -/
abbrev O : ValuationSubring K := ValuedField.O

/-- The value group, written multiplicatively, together with `0`. -/
abbrev Γ : Type u := (O K).ValueGroup

/-- The residue field. -/
abbrev k : Type u := IsLocalRing.ResidueField (O K)

/-- The quotient `K/O` of the additive group of `K` by the valuation ring. -/
abbrev D : Type u := K ⧸ (O K).toSubring.toAddSubgroup

variable {K}

/-- The valuation of `K`, written multiplicatively. -/
noncomputable abbrev v : Valuation K (Γ K) := (O K).valuation

/-- The structure of a valued field. -/
instance instStructure : valLang.Structure K := (O K).valStructure

/-- `Def[K] f`: the map `f` between sorts of the valued field `K` is definable with parameters. -/
scoped notation:max "Def[" K "]" =>
  FirstOrder.Language.DefinableOver TauCeti.valLang (Set.univ : Set K)

/-- `DefSet[K] S`: the subset `S` of a sort of the valued field `K` is definable with parameters. -/
scoped notation:max "DefSet[" K "]" =>
  FirstOrder.Language.IsDefinableSetOver TauCeti.valLang (Set.univ : Set K)

/-- The definition of definable sets, in the form that is needed for `fun_prop`. -/
theorem defSet_iff {X : Type*} [PlotSpace valLang K X] {S : Set X} :
    DefSet[K] S ↔ Def[K] fun x => x ∈ S := Iff.rfl

/-- `def_set` proves that a set that is given by a condition on its elements is definable. -/
macro "def_set" : tactic => `(tactic|
  (refine P0021.defSet_iff.2 ?_
   try simp only [Set.mem_ofPred_eq]
   fun_prop (disch := assumption)))

/-! ### The field operations and the valuation -/

/-- The field operations are definable. -/
instance instDefinableField : DefinableField valLang K := by
  let := Ring.compatibleRingOfRing K
  have : (LHom.sumInl : Language.ring →ᴸ valLang).IsExpansionOn K :=
    (O K).valStructure_isExpansionOn
  constructor
  · refine Set.Definable.map_expansion (L := Language.ring) (empty_definable_iff.2
      ⟨((Term.var (some 0) + Term.var (some 1) : Language.ring.Term (Option (Fin 2)))).equal
        (Term.var none), ?_⟩) (LHom.sumInl : Language.ring →ᴸ valLang)
    ext w
    simp [Function.tupleGraph]
  · refine Set.Definable.map_expansion (L := Language.ring) (empty_definable_iff.2
      ⟨((Term.var (some 0) * Term.var (some 1) : Language.ring.Term (Option (Fin 2)))).equal
        (Term.var none), ?_⟩) (LHom.sumInl : Language.ring →ᴸ valLang)
    ext w
    simp [Function.tupleGraph]

variable {X : Type*} [PlotSpace valLang K X] {A : Set K}

/-- The comparison of the values of two elements of `K` is definable. -/
@[fun_prop]
theorem definableOver_v_le {f g : X → K} (hf : valLang.DefinableOver A f)
    (hg : valLang.DefinableOver A g) : valLang.DefinableOver A fun x => v (f x) ≤ v (g x) := by
  have h : valLang.DefinableOver A fun z : Fin 2 → K => v (z 1) ≤ v (z 0) := by
    refine definableOver_iff_definable.2 (Set.Definable.mono ?_ (empty_subset A))
    refine empty_definable_iff.2 ⟨Relations.formula₂ valDvd (Term.var 0) (Term.var 1),
      Set.ext fun z => ?_⟩
    refine Iff.trans ?_ (Formula.realize_rel₂.trans
      ((O K).valStructure_relMap_valDvd_iff_exists _)).symm
    simp [(O K).valuation_le_iff]
  exact h.comp (g := fun x => ![g x, f x]) (by fun_prop)

@[fun_prop]
theorem definableOver_v_lt {f g : X → K} (hf : valLang.DefinableOver A f)
    (hg : valLang.DefinableOver A g) : valLang.DefinableOver A fun x => v (f x) < v (g x) := by
  simpa using (definableOver_v_le hg hf).not

/-- A map of two variables from sorts is definable if it is definable in terms of representatives of
the variables in `K`. -/
theorem def₂_of_surjective {Y₁ Y₂ Z : Type*} [PlotSpace valLang K Y₁] [PlotSpace valLang K Y₂]
    [PlotSpace valLang K Z] [IsSort valLang K Y₁] [IsSort valLang K Y₂] [IsSort valLang K Z]
    {π₁ : K → Y₁} {π₂ : K → Y₂} (h₁ : Function.Surjective π₁) (h₂ : Function.Surjective π₂)
    (h₁' : Def[K] π₁) (h₂' : Def[K] π₂) {F : Y₁ → Y₂ → Z}
    (h : Def[K] fun p : K × K => F (π₁ p.1) (π₂ p.2)) {f : X → Y₁} {g : X → Y₂}
    (hf : Def[K] f) (hg : Def[K] g) : Def[K] fun x => F (f x) (g x) := by
  have h₃ : Def[K] fun p : Y₁ × Y₂ => F p.1 p.2 :=
    .of_comp_surjective (h₁.prodMap h₂) (.prodMk (h₁'.comp .fst) (h₂'.comp .snd)) h
  exact h₃.comp (hf.prodMk hg)

/-- A map from a sort is definable if it is definable in terms of a representative of the variable
in `K`. -/
theorem def₁_of_surjective {Y Z : Type*} [PlotSpace valLang K Y] [PlotSpace valLang K Z]
    [IsSort valLang K Y] [IsSort valLang K Z] {π : K → Y} (h₁ : Function.Surjective π)
    (h₁' : Def[K] π) {F : Y → Z} (h : Def[K] fun p => F (π p)) {f : X → Y} (hf : Def[K] f) :
    Def[K] fun x => F (f x) :=
  (DefinableOver.of_comp_surjective h₁ h₁' h : Def[K] F).comp hf

@[fun_prop]
theorem def_pow {f : X → K} (hf : Def[K] f) (n : ℕ) : Def[K] fun x => f x ^ n := by
  induction n with
  | zero => simpa using DefinableOver.one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

@[fun_prop]
theorem def_prod {I : Type*} [Fintype I] {f : I → X → K} (hf : ∀ i, Def[K] (f i)) :
    Def[K] fun x => ∏ i, f i x := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simpa using DefinableOver.one
  | insert i s hi ih => simpa [Finset.prod_insert hi] using (hf i).mul ih

theorem def_finset_sum {I : Type*} (s : Finset I) {f : I → X → K} (hf : ∀ i, Def[K] (f i)) :
    Def[K] fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DefinableOver.zero
  | insert i s hi ih => simpa [Finset.sum_insert hi] using (hf i).add ih

/-! ### The value group -/

/-- The value group (with `0`) as a sort of `K`. -/
noncomputable def sortΓ : SortOver valLang (univ : Set K) (Γ K) where
  n := 1
  proj u := v (u 0)
  surjective γ := by
    obtain ⟨x, hx⟩ := (O K).valuation_surjective γ
    exact ⟨fun _ => x, hx⟩
  definable_eq := by
    refine (definableOver_iff_definable (P := fun z : Fin 1 ⊕ Fin 1 → K =>
      v (z (.inl 0)) = v (z (.inr 0)))).1 ?_
    simp only [le_antisymm_iff]
    fun_prop

noncomputable instance : PlotSpace valLang K (Γ K) := sortΓ.plotSpace

instance : IsSort valLang K (Γ K) := sortΓ.isSort

/-- The valuation is a definable map. -/
@[fun_prop]
theorem def_v {f : X → K} (hf : Def[K] f) : Def[K] fun x => v (f x) :=
  (sortΓ.definableOver_proj subset_rfl).comp (g := fun x _ => f x) (by fun_prop)

theorem v_surjective : Function.Surjective (v : K → Γ K) := (O K).valuation_surjective

@[fun_prop]
theorem def_Γ_le {f g : X → Γ K} (hf : Def[K] f) (hg : Def[K] g) : Def[K] fun x => f x ≤ g x :=
  def₂_of_surjective v_surjective v_surjective (def_v .id) (def_v .id)
    (F := fun a b => a ≤ b) (by fun_prop) hf hg

@[fun_prop]
theorem def_Γ_lt {f g : X → Γ K} (hf : Def[K] f) (hg : Def[K] g) : Def[K] fun x => f x < g x := by
  simpa using (def_Γ_le hg hf).not

@[fun_prop]
theorem def_Γ_mul {f g : X → Γ K} (hf : Def[K] f) (hg : Def[K] g) : Def[K] fun x => f x * g x :=
  def₂_of_surjective v_surjective v_surjective (def_v .id) (def_v .id)
    (F := fun a b => a * b) (by simp only [← map_mul]; fun_prop) hf hg

@[fun_prop]
theorem def_Γ_inv {f : X → Γ K} (hf : Def[K] f) : Def[K] fun x => (f x)⁻¹ :=
  def₁_of_surjective v_surjective (def_v .id) (F := fun a => a⁻¹)
    (by simp only [← map_inv₀]; fun_prop) hf

@[fun_prop]
theorem def_Γ_div {f g : X → Γ K} (hf : Def[K] f) (hg : Def[K] g) : Def[K] fun x => f x / g x := by
  simpa only [div_eq_mul_inv] using def_Γ_mul hf (def_Γ_inv hg)

@[fun_prop]
theorem def_Γ_pow {f : X → Γ K} (hf : Def[K] f) (n : ℕ) : Def[K] fun x => f x ^ n := by
  induction n with
  | zero => simpa using DefinableOver.const_sort (1 : Γ K)
  | succ n ih => simpa only [pow_succ] using def_Γ_mul ih hf

@[fun_prop]
theorem def_Γ_max {f g : X → Γ K} (hf : Def[K] f) (hg : Def[K] g) :
    Def[K] fun x => max (f x) (g x) := by
  classical
  simp only [max_def]
  fun_prop

theorem def_Γ_sup {I : Type*} (s : Finset I) {f : I → X → Γ K} (hf : ∀ i, Def[K] (f i)) :
    Def[K] fun x => s.sup fun i => f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DefinableOver.const_sort (⊥ : Γ K)
  | insert i s hi ih => simpa only [Finset.sup_insert] using def_Γ_max (hf i) ih

/-! ### The quotient `K/O` -/

/-- The class of `x` in `K/O`. -/
def mkD (x : K) : D K := QuotientAddGroup.mk x

theorem mkD_surjective : Function.Surjective (mkD : K → D K) := QuotientAddGroup.mk_surjective

theorem mkD_eq_mkD {x y : K} : mkD x = mkD y ↔ v (x - y) ≤ 1 := by
  rw [mkD, mkD, eq_comm, QuotientAddGroup.eq, (O K).valuation_le_one_iff]
  rw [neg_add_eq_sub]
  exact Iff.rfl

@[simp] theorem mkD_add (x y : K) : mkD (x + y) = mkD x + mkD y := rfl

@[simp] theorem mkD_sub (x y : K) : mkD (x - y) = mkD x - mkD y := rfl

@[simp] theorem mkD_neg (x : K) : mkD (-x) = -mkD x := rfl

@[simp] theorem mkD_zero : mkD (0 : K) = 0 := rfl

/-- The quotient `K/O` as a sort of `K`. -/
def sortD : SortOver valLang (univ : Set K) (D K) where
  n := 1
  proj u := mkD (u 0)
  surjective d := by
    obtain ⟨x, hx⟩ := mkD_surjective d
    exact ⟨fun _ => x, hx⟩
  definable_eq := by
    refine (definableOver_iff_definable (P := fun z : Fin 1 ⊕ Fin 1 → K =>
      mkD (z (.inl 0)) = mkD (z (.inr 0)))).1 ?_
    simp only [mkD_eq_mkD, ← map_one (v : Valuation K (Γ K))]
    fun_prop

instance : PlotSpace valLang K (D K) := sortD.plotSpace

instance : IsSort valLang K (D K) := sortD.isSort

/-- The projection from `K` to `K/O` is definable. -/
@[fun_prop]
theorem def_mkD {f : X → K} (hf : Def[K] f) : Def[K] fun x => mkD (f x) :=
  (sortD.definableOver_proj subset_rfl).comp (g := fun x _ => f x) (by fun_prop)

@[fun_prop]
theorem def_D_add {f g : X → D K} (hf : Def[K] f) (hg : Def[K] g) : Def[K] fun x => f x + g x :=
  def₂_of_surjective mkD_surjective mkD_surjective (def_mkD .id) (def_mkD .id)
    (F := fun a b => a + b) (by simp only [← mkD_add]; fun_prop) hf hg

@[fun_prop]
theorem def_D_neg {f : X → D K} (hf : Def[K] f) : Def[K] fun x => -f x :=
  def₁_of_surjective mkD_surjective (def_mkD .id) (F := fun a => -a)
    (by simp only [← mkD_neg]; fun_prop) hf

@[fun_prop]
theorem def_D_sub {f g : X → D K} (hf : Def[K] f) (hg : Def[K] g) : Def[K] fun x => f x - g x := by
  simpa only [sub_eq_add_neg] using def_D_add hf (def_D_neg hg)

/-! ### The residue field -/

open Classical in
/-- The residue of an element of the valuation ring, and `0` for all other elements. -/
noncomputable def rs (x : K) : k K :=
  if h : x ∈ O K then IsLocalRing.residue (O K) ⟨x, h⟩ else 0

theorem rs_of_le {x : K} (h : v x ≤ 1) :
    rs x = IsLocalRing.residue (O K) ⟨x, ((O K).valuation_le_one_iff x).1 h⟩ :=
  dite_eq_left ..

theorem rs_of_lt {x : K} (h : 1 < v x) : rs x = 0 :=
  dite_eq_right fun h' => h.not_ge (((O K).valuation_le_one_iff x).2 h')

theorem rs_surjective : Function.Surjective (rs : K → k K) := by
  intro α
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective α
  exact ⟨x, rs_of_le (((O K).valuation_le_one_iff _).2 x.2)⟩

theorem exists_rs_eq (α : k K) : ∃ x : K, v x ≤ 1 ∧ rs x = α := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective α
  have h := ((O K).valuation_le_one_iff _).2 x.2
  exact ⟨x, h, rs_of_le h⟩

@[simp] theorem rs_eq_zero_iff {x : K} (h : v x ≤ 1) : rs x = 0 ↔ v x < 1 := by
  rw [rs_of_le h, IsLocalRing.residue_eq_zero_iff]
  exact (O K).valuation_lt_one_iff ⟨x, ((O K).valuation_le_one_iff x).1 h⟩

theorem rs_add {x y : K} (hx : v x ≤ 1) (hy : v y ≤ 1) : rs (x + y) = rs x + rs y := by
  rw [rs_of_le hx, rs_of_le hy, rs_of_le ((v.map_add x y).trans (max_le hx hy)), ← map_add]
  rfl

theorem rs_neg (x : K) : rs (-x) = -rs x := by
  rcases le_or_gt (v x) 1 with hx | hx
  · rw [rs_of_le hx, rs_of_le (by rwa [Valuation.map_neg]), ← map_neg]
    rfl
  · rw [rs_of_lt hx, rs_of_lt (by rwa [Valuation.map_neg]), neg_zero]

theorem rs_sub {x y : K} (hx : v x ≤ 1) (hy : v y ≤ 1) : rs (x - y) = rs x - rs y := by
  rw [sub_eq_add_neg, rs_add hx (by rwa [Valuation.map_neg]), rs_neg, sub_eq_add_neg]

theorem rs_mul {x y : K} (hx : v x ≤ 1) (hy : v y ≤ 1) : rs (x * y) = rs x * rs y := by
  have hxy : v (x * y) ≤ 1 := by rw [map_mul]; exact mul_le_one hx hy
  rw [rs_of_le hx, rs_of_le hy, rs_of_le hxy, ← map_mul]
  rfl

@[simp] theorem rs_zero : rs (0 : K) = 0 := (rs_eq_zero_iff (by simp)).2 (by simp)

@[simp] theorem rs_one : rs (1 : K) = 1 := by
  rw [rs_of_le (by simp), ← map_one (IsLocalRing.residue (O K))]
  rfl

theorem rs_eq_rs {x y : K} (hx : v x ≤ 1) (hy : v y ≤ 1) : rs x = rs y ↔ v (x - y) < 1 := by
  rw [← sub_eq_zero, ← rs_sub hx hy, rs_eq_zero_iff ((v.map_sub x y).trans (max_le hx hy))]

/-- The residue field as a sort of `K`. -/
noncomputable def sortk : SortOver valLang (univ : Set K) (k K) where
  n := 1
  proj u := rs (u 0)
  surjective α := by
    obtain ⟨x, hx⟩ := rs_surjective α
    exact ⟨fun _ => x, hx⟩
  definable_eq := by
    refine (definableOver_iff_definable (P := fun z : Fin 1 ⊕ Fin 1 → K =>
      rs (z (.inl 0)) = rs (z (.inr 0)))).1 ?_
    have h (x y : K) : rs x = rs y ↔ (v x ≤ v (1 : K) ∧ v y ≤ v (1 : K) ∧ v (x - y) < v (1 : K)) ∨
        ((v x < v (1 : K) ∨ v (1 : K) < v x) ∧ (v y < v (1 : K) ∨ v (1 : K) < v y)) := by
      rw [map_one]
      have h₀ (z : K) : rs z = 0 ↔ v z < 1 ∨ 1 < v z := by
        rcases le_or_gt (v z) 1 with hz | hz
        · rw [rs_eq_zero_iff hz]
          exact ⟨.inl, fun h => h.resolve_right hz.not_gt⟩
        · exact iff_of_true (rs_of_lt hz) (.inr hz)
      constructor
      · intro hxy
        by_cases hx : rs x = 0
        · exact .inr ⟨(h₀ x).1 hx, (h₀ y).1 (hxy ▸ hx)⟩
        · have hy : rs y ≠ 0 := hxy ▸ hx
          rw [h₀, not_or, not_lt, not_lt] at hx
          rw [Ne, h₀, not_or, not_lt, not_lt] at hy
          exact .inl ⟨hx.2, hy.2, (rs_eq_rs hx.2 hy.2).1 hxy⟩
      · rintro (⟨hx, hy, hxy⟩ | ⟨hx, hy⟩)
        · exact (rs_eq_rs hx hy).2 hxy
        · rw [(h₀ x).2 hx, (h₀ y).2 hy]
    simp only [h]
    fun_prop

noncomputable instance : PlotSpace valLang K (k K) := sortk.plotSpace

instance : IsSort valLang K (k K) := sortk.isSort

/-- The residue is definable. -/
@[fun_prop]
theorem def_rs {f : X → K} (hf : Def[K] f) : Def[K] fun x => rs (f x) :=
  (sortk.definableOver_proj subset_rfl).comp (g := fun x _ => f x) (by fun_prop)

/-- A graph on the residue field in terms of representatives in the valuation ring. -/
theorem def_k_graph {F : k K → k K → k K} {G : K → K → K}
    (hG : ∀ x y, v x ≤ 1 → v y ≤ 1 → rs (G x y) = F (rs x) (rs y))
    (h : Def[K] fun p : K × K => G p.1 p.2) {f g : X → k K} (hf : Def[K] f) (hg : Def[K] g) :
    Def[K] fun x => F (f x) (g x) := by
  refine .of_graph_sort ((congrArg _ (funext fun p => propext ?_)).mp
    (?_ : Def[K] fun p : X × k K => ∃ x y : K, (v x ≤ 1 ∧ v y ≤ 1) ∧ (rs x = f p.1 ∧
      rs y = g p.1) ∧ rs (G x y) = p.2))
  · constructor
    · rintro ⟨x, y, ⟨hx, hy⟩, ⟨h₁, h₂⟩, h₃⟩
      rw [← h₁, ← h₂, ← hG x y hx hy, h₃]
    · intro h₁
      obtain ⟨x, hx, hx'⟩ := exists_rs_eq (f p.1)
      obtain ⟨y, hy, hy'⟩ := exists_rs_eq (g p.1)
      exact ⟨x, y, ⟨hx, hy⟩, ⟨hx', hy'⟩, by rw [hG x y hx hy, hx', hy', h₁]⟩
  · have h₁ : Def[K] fun q : ((X × k K) × K) × K => rs (G q.1.2 q.2) :=
      def_rs (h.comp (g := fun q : ((X × k K) × K) × K => (q.1.2, q.2)) (by fun_prop))
    refine .exists_sort (.exists_sort (.and (by fun_prop) (.and (by fun_prop) ?_)))
    exact .eq_sort h₁ (by fun_prop)

@[fun_prop]
theorem def_k_add {f g : X → k K} (hf : Def[K] f) (hg : Def[K] g) : Def[K] fun x => f x + g x :=
  def_k_graph (F := fun a b => a + b) (fun _ _ => rs_add) (by fun_prop) hf hg

@[fun_prop]
theorem def_k_sub {f g : X → k K} (hf : Def[K] f) (hg : Def[K] g) : Def[K] fun x => f x - g x :=
  def_k_graph (F := fun a b => a - b) (fun _ _ => rs_sub) (by fun_prop) hf hg

@[fun_prop]
theorem def_k_mul {f g : X → k K} (hf : Def[K] f) (hg : Def[K] g) : Def[K] fun x => f x * g x :=
  def_k_graph (F := fun a b => a * b) (fun _ _ => rs_mul) (by fun_prop) hf hg

@[fun_prop]
theorem def_k_sum {I : Type*} [Fintype I] {f : I → X → k K} (hf : ∀ i, Def[K] (f i)) :
    Def[K] fun x => ∑ i, f i x := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simpa using DefinableOver.const_sort (0 : k K)
  | insert i s hi ih => simpa [Finset.sum_insert hi] using def_k_add (hf i) ih

@[fun_prop]
theorem def_k_prod {I : Type*} [Fintype I] {f : I → X → k K} (hf : ∀ i, Def[K] (f i)) :
    Def[K] fun x => ∏ i, f i x := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simpa using DefinableOver.const_sort (1 : k K)
  | insert i s hi ih => simpa [Finset.prod_insert hi] using def_k_mul (hf i) ih

end P0021
