module

public import Formalized.P0021.FiniteChoice
public import Formalized.P0021.Norms

/-!
# Seminorms that are given by limits

Let `K` be an algebraically closed field with a nontrivial valuation, and let `M` be a sort of `K`
that is covered by the residue field. So every element `w` of `M` belongs to a finite set that is
given by a tuple `α` of elements of the residue field. If `z` is a tuple of elements of the
valuation ring with the residue classes `α`, then `w` has a representative in a finite set `Q z`
that depends definably on `z` (`P0021.exists_representatives`).

Now let `z` tend to the boundary of the polydisc of all tuples with the residue classes `α`. We can
choose representatives `x` in `Q z` of the element `w` such that the value of every polynomial `R`
at `x` has a limit `ν R` (`P0021.IsPiece.exists_limit`). The limits are a definable seminorm on the
space of the polynomials of bounded degree. By `P0021.exists_finite_forms` all these seminorms, for
all `w`, belong to a finite set of seminorms, and each of them is the maximum of the values of
linearly independent linear forms (`P0021.exists_finite_limitForms`).
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u

namespace P0021

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K]

/-! ### Finite sets of representatives -/

/-- If the sort `M` is covered by the residue field, then every element of `M` has a representative
in a finite set `Q z`, for all `z` whose residue classes are given by a suitable tuple of elements
of the residue field. -/
theorem exists_representatives {M : Type*} [PlotSpace valLang K M] [IsSort valLang K M]
    (hM : Cov K (univ : Set M)) {n : ℕ} {π : (Fin n → K) → M} (hπ : Function.Surjective π)
    (hπ' : Def[K] π) : ∃ (r : ℕ) (Q : (Fin r → K) → Set (Fin n → K)), Def[K] Q ∧
      (∀ z, (Q z).Finite) ∧ ∀ w, ∃ α : Fin r → k K, ∀ z : Fin r → K, (∀ i, rs (z i) = α i) →
        ∃ x ∈ Q z, π x = w := by
  obtain ⟨r, N, Z, hZ, hN, hcov⟩ := hM
  -- tuples of representatives of all elements that belong to `z`
  let S (z : Fin r → K) : Set (Fin N × Fin n → K) :=
    {X | ∀ w, w ∈ Z (fun i => rs (z i)) → ∃ l, π (fun i => X (l, i)) = w}
  have hS : Def[K] S := by
    refine .ofPred (.forall_sort (.imp (.mem (hZ.comp (by fun_prop)) .snd) (.exists_finite fun l =>
      .eq_sort (hπ'.comp (g := fun x : ((Fin r → K) × (Fin N × Fin n → K)) × M =>
        fun i => x.1.2 (l, i)) (by fun_prop)) .snd)))
  have hSne (z) : (S z).Nonempty := by
    let T := Z fun i => rs (z i)
    have hfin : T.Finite := finite_of_encard_le_coe (hN _)
    rcases T.eq_empty_or_nonempty with hT | ⟨w, hw⟩
    · exact ⟨0, fun w hw => (eq_empty_iff_forall_notMem.1 hT w hw).elim⟩
    have hcard : hfin.toFinset.card ≤ N := by
      have h := hN fun i => rs (z i)
      change T.encard ≤ N at h
      rw [← hfin.coe_toFinset, encard_coe_eq_coe_finsetCard] at h
      exact_mod_cast h
    obtain ⟨e⟩ : Nonempty (hfin.toFinset ↪ Fin N) := by
      refine Function.Embedding.nonempty_of_card_le ?_
      simpa using hcard
    have : Nonempty hfin.toFinset := ⟨⟨w, hfin.mem_toFinset.2 hw⟩⟩
    choose x hx using fun l => hπ (Function.invFun e l : hfin.toFinset)
    refine ⟨fun q => x q.1 q.2, fun w' hw' => ⟨e ⟨w', hfin.mem_toFinset.2 hw'⟩, ?_⟩⟩
    exact (hx _).trans (congrArg Subtype.val (Function.leftInverse_invFun e.injective _))
  obtain ⟨A, hA, hA'⟩ := exists_finite_choice hS
  refine ⟨r, fun z => {x | ∃ X l, X ∈ A z ∧ (fun i => X (l, i)) = x}, ?_, fun z => ?_, fun w => ?_⟩
  · refine .ofPred (.exists_sort (.exists_finite fun l => .and (.mem (hA.comp (.comp .fst .fst))
      .snd) (.eq_sort (by fun_prop) (by fun_prop))))
  · refine ((finite_iUnion fun l : Fin N => (hA' z).2.1.image fun X i => X (l, i))).subset ?_
    rintro x ⟨X, l, hX, rfl⟩
    exact mem_iUnion.2 ⟨l, X, hX, rfl⟩
  · obtain ⟨α, hα⟩ := mem_iUnion.1 (hcov (mem_univ w))
    refine ⟨α, fun z hz => ?_⟩
    obtain ⟨X, hX⟩ := (hA' z).2.2 (hSne z)
    obtain ⟨l, hl⟩ := (hA' z).1 hX w (by rwa [funext hz])
    exact ⟨_, ⟨X, l, hX, rfl⟩, hl⟩

/-! ### Homogeneous families of finite sets -/

section Piece

variable {r n : ℕ}

/-- The family `A z` of finite sets of tuples is homogeneous near the boundary of the polydisc
around `a`: for almost all `z` the set `A z` is not empty, and every definable family of nonempty
subsets of `A z` is equal to `A z` for almost all `z`. -/
structure IsPiece (a : Fin r → K) (A : (Fin r → K) → Set (Fin n → K)) : Prop where
  definable : Def[K] A
  finite : ∀ z, (A z).Finite
  nonempty : {z | (A z).Nonempty} ∈ genFilter a
  homogeneous : ∀ B : (Fin r → K) → Set (Fin n → K), Def[K] B → (∀ z, B z ⊆ A z) →
    {z | (B z).Nonempty} ∈ genFilter a → {z | B z = A z} ∈ genFilter a

/-- Every definable family of finite sets that are not empty for almost all `z` contains a
homogeneous family. -/
theorem exists_isPiece (a : Fin r → K) {F : (Fin r → K) → Set (Fin n → K)} (hF : Def[K] F)
    (hfin : ∀ z, (F z).Finite) (hne : {z | (F z).Nonempty} ∈ genFilter a) :
    ∃ A, IsPiece a A ∧ ∀ z, A z ⊆ F z := by
  classical
  obtain ⟨N, hN⟩ := exists_infinite_or_encard_le hF
  -- a family with the smallest possible number of elements
  let P (l : ℕ) : Prop := ∃ A : (Fin r → K) → Set (Fin n → K), Def[K] A ∧ (∀ z, A z ⊆ F z) ∧
    {z | (A z).Nonempty} ∈ genFilter a ∧ {z | (A z).encard ≤ l} ∈ genFilter a
  have hP : ∃ l, P l := ⟨N, F, hF, fun z => subset_rfl, hne, Filter.mem_of_superset Filter.univ_mem
    fun z _ => (hN z).resolve_left (not_infinite.2 (hfin z))⟩
  obtain ⟨A, hA, hAF, hAne, hAl⟩ := Nat.find_spec hP
  refine ⟨A, ⟨hA, fun z => (hfin z).subset (hAF z), hAne, fun B hB hBA hBne => ?_⟩, hAF⟩
  by_contra hcon
  have hBA' : DefSet[K] {z | B z = A z} := by
    change Def[K] fun z => B z = A z
    simp only [Set.ext_iff]
    fun_prop
  have h₁ : {z | B z = A z}ᶜ ∈ genFilter a :=
    (mem_or_compl_mem_genFilter a hBA').resolve_left hcon
  -- the family `B` has fewer elements
  have h₂ : ∀ᶠ z in genFilter a, (B z).encard < Nat.find hP := by
    filter_upwards [h₁, hAl] with z hz hz'
    have hBfin : (B z).Finite := (hfin z).subset ((hBA z).trans (hAF z))
    exact (hBfin.encard_lt_encard ((hBA z).ssubset_of_ne hz)).trans_le hz'
  obtain ⟨l, hl⟩ : ∃ l, Nat.find hP = l + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    obtain ⟨z, hz⟩ := h₂.exists
    rw [h] at hz
    exact not_lt_zero hz
  refine Nat.find_min hP (m := l) (by omega) ⟨B, hB, fun z => (hBA z).trans (hAF z), hBne, ?_⟩
  filter_upwards [h₂] with z hz
  rw [hl] at hz
  exact Order.le_of_lt_add_one (by exact_mod_cast hz)

/-- Conditions on the elements of a homogeneous family are true for almost all elements, or false
for almost all elements. -/
theorem IsPiece.forall_or_forall_not {a : Fin r → K} {A : (Fin r → K) → Set (Fin n → K)}
    (h : IsPiece a A) {p : (Fin n → K) → Prop} (hp : Def[K] p) :
    (∀ᶠ z in genFilter a, ∀ x ∈ A z, p x) ∨ ∀ᶠ z in genFilter a, ∀ x ∈ A z, ¬ p x := by
  have hA := h.definable
  rcases mem_or_compl_mem_genFilter a (S := {z | {x | x ∈ A z ∧ p x}.Nonempty}) (by
    change Def[K] fun z => ∃ x, x ∈ A z ∧ p x
    fun_prop) with h₁ | h₁
  · refine .inl ?_
    filter_upwards [h.homogeneous (fun z => {x | x ∈ A z ∧ p x}) (by fun_prop)
      (fun z => sep_subset _ _) h₁] with z hz x hx
    have hx' : x ∈ {x | x ∈ A z ∧ p x} := hz.symm ▸ hx
    exact hx'.2
  · refine .inr ?_
    filter_upwards [h₁] with z hz x hx hpx
    exact hz ⟨x, hx, hpx⟩

/-- **Limits.** The value of a definable function `f` at the elements of a homogeneous family has
a limit: up to factors that are close to `1` it is equal to an element `γ` of the value group. -/
theorem IsPiece.exists_limit {a : Fin r → K} {A : (Fin r → K) → Set (Fin n → K)} (h : IsPiece a A)
    {f : (Fin n → K) → K} (hf : Def[K] f) :
    ∃ γ : Γ K, ∀ σ : Γ K, 1 < σ → ∀ᶠ z in genFilter a, ∀ x ∈ A z, NearΓ σ (v (f x)) γ := by
  have hA := h.definable
  rcases h.forall_or_forall_not (p := fun x => f x = 0) (by fun_prop) with h₀ | h₀
  · refine ⟨0, fun σ hσ => ?_⟩
    filter_upwards [h₀] with z hz x hx
    rw [hz x hx, map_zero]
    exact ⟨zero_le, zero_le⟩
  -- the values are bounded, and also their inverses
  obtain ⟨C, hC⟩ := exists_mem_genFilter (C := fun z => {γ | ∀ x, x ∈ A z →
      v (f x) ≤ γ ∧ (f x = 0 ∨ 1 ≤ γ * v (f x))}) (by fun_prop)
    (fun z γ hγ γ' hγγ' x hx => ⟨(hγ x hx).1.trans hγγ', (hγ x hx).2.imp_right fun h₁ =>
      h₁.trans (by gcongr)⟩) (fun z => by
        obtain ⟨γ, hγ⟩ := (((h.finite z).image fun x => max (v (f x)) (v (f x))⁻¹)).bddAbove
        refine ⟨γ, fun x hx => ?_⟩
        have h₁ := hγ ⟨x, hx, rfl⟩
        refine ⟨(le_max_left _ _).trans h₁, or_iff_not_imp_left.2 fun hx₀ => ?_⟩
        rw [← inv_mul_cancel₀ (v_ne_zero hx₀)]
        gcongr
        exact (le_max_right _ _).trans h₁) a
  have hne : ∀ᶠ z in genFilter a, (A z).Nonempty := h.nonempty
  replace hC : ∀ᶠ z in genFilter a, ∀ x, x ∈ A z → v (f x) ≤ C ∧ (f x = 0 ∨ 1 ≤ C * v (f x)) := hC
  -- the upper bounds
  let U : Set (Γ K) := {γ | {z | ∀ x, x ∈ A z → v (f x) < γ} ∈ genFilter a}
  have hU : DefSet[K] U := by
    change Def[K] fun γ : Γ K => {z | ∀ x, x ∈ A z → v (f x) < γ} ∈ genFilter a
    fun_prop
  have hUne : U.Nonempty := by
    obtain ⟨c, rfl⟩ := v_surjective C
    obtain ⟨c', hc'⟩ := (O K).exists_lt_valuation ValuedField.ne_top c
    refine ⟨v c', ?_⟩
    filter_upwards [hC] with z hz x hx
    exact (hz x hx).1.trans_lt hc'
  obtain ⟨δ, hδ⟩ := exists_isGLB hU hUne
  have hC₀ : C ≠ 0 := by
    obtain ⟨z, hz, ⟨x, hx⟩, hz'⟩ := (hC.and (hne.and h₀)).exists
    rintro rfl
    exact v_ne_zero (hz' x hx) (nonpos_iff_eq_zero.1 (hz x hx).1)
  have hδ₀ : 0 < δ := by
    refine (inv_pos.2 (pos_iff_ne_zero.2 hC₀)).trans_le (hδ.2 fun γ hγ => ?_)
    have hγ' : ∀ᶠ z in genFilter a, ∀ x, x ∈ A z → v (f x) < γ := hγ
    obtain ⟨z, hz, ⟨x, hx⟩, hz', hz''⟩ := (hC.and (hne.and (h₀.and hγ'))).exists
    refine le_trans ?_ (hz'' x hx).le
    rw [inv_le_iff_one_le_mul₀ (pos_iff_ne_zero.2 hC₀), mul_comm]
    exact (hz x hx).2.resolve_left (hz' x hx)
  refine ⟨δ, fun σ hσ => ?_⟩
  have hσ₀ : 0 < σ := zero_lt_one.trans hσ
  -- a bound that is smaller than `σ * δ`
  obtain ⟨γ, hγ, hγσ⟩ : ∃ γ ∈ U, γ < σ * δ := by
    by_contra! hcon
    exact (hδ.2 hcon).not_gt (lt_mul_of_one_lt_left hδ₀ hσ)
  -- the element `δ / σ` is not a bound
  have h₁ : ∀ᶠ z in genFilter a, ∀ x ∈ A z, ¬ v (f x) < δ / σ := by
    refine (h.forall_or_forall_not (p := fun x => v (f x) < δ / σ) (by fun_prop)).resolve_left ?_
    exact fun h₂ => (hδ.1 h₂).not_gt ((div_lt_iff₀ hσ₀).2 (lt_mul_of_one_lt_right hδ₀ hσ))
  filter_upwards [hγ, h₁] with z hz hz' x hx
  refine ⟨((hz x hx).trans hγσ).le, ?_⟩
  have h₂ := not_lt.1 (hz' x hx)
  rwa [div_le_iff₀ hσ₀, mul_comm] at h₂

/-! ### The limit seminorm -/

variable {d m : ℕ} (e : (Fin n → Fin (d + 1)) ≃ Fin m)

/-- The value at `x` of the polynomial with the coefficients `R`, where the monomials are numbered
by `e`. -/
def evl (R : Fin m → K) (x : Fin n → K) : K := pol (fun ν => R (e ν)) x

omit [ValuedField K] [IsAlgClosed K] in
theorem evl_add (R S : Fin m → K) (x : Fin n → K) : evl e (R + S) x = evl e R x + evl e S x :=
  pol_add _ _ x

omit [ValuedField K] [IsAlgClosed K] in
theorem evl_smul (c : K) (R : Fin m → K) (x : Fin n → K) : evl e (c • R) x = c * evl e R x :=
  pol_smul c _ x

omit [IsAlgClosed K] in
@[fun_prop]
theorem def_evl {X : Type*} [PlotSpace valLang K X] {R : X → Fin m → K} {x : X → Fin n → K}
    (hR : Def[K] R) (hx : Def[K] x) : Def[K] fun t => evl e (R t) (x t) := by
  unfold evl
  fun_prop

omit [IsAlgClosed K] in
/-- The values of the polynomials at a point are a seminorm. -/
theorem isSeminorm_evl (x : Fin n → K) : IsSeminorm fun R : Fin m → K => v (evl e R x) :=
  ⟨fun R S => by rw [evl_add]; exact v.map_add _ _, fun c R => by rw [evl_smul, map_mul]⟩

/-- Two elements of the value group are equal if their quotient is close to `1`. -/
theorem le_of_forall_near {γ γ' : Γ K} (h : ∀ σ : Γ K, 1 < σ → γ ≤ σ * (σ * γ')) : γ ≤ γ' := by
  by_contra! hlt
  by_cases hγ' : γ' = 0
  · obtain ⟨σ, hσ⟩ := exists_one_lt (K := K)
    have := h σ hσ
    rw [hγ', mul_zero, mul_zero] at this
    exact (hγ' ▸ hlt).not_ge this
  have hpos := pos_iff_ne_zero.2 hγ'
  obtain ⟨τ, hτ, hτ'⟩ := exists_between_Γ ((one_lt_div₀ hpos).2 hlt)
  obtain ⟨σ, hσ, hσ'⟩ := exists_pow_le hτ 2
  have h₁ := h σ hσ
  rw [← mul_assoc, ← sq] at h₁
  refine h₁.not_gt (lt_of_le_of_lt (by gcongr) ((lt_div_iff₀ hpos).1 hτ'))

/-- **The limit seminorm.** For a homogeneous family, the limits of the values of the polynomials
are a definable seminorm. -/
theorem IsPiece.exists_seminorm {a : Fin r → K} {A : (Fin r → K) → Set (Fin n → K)}
    (h : IsPiece a A) : ∃ ν : (Fin m → K) → Γ K, Def[K] ν ∧ IsSeminorm ν ∧ ∀ R, ∀ σ : Γ K, 1 < σ →
      ∀ᶠ z in genFilter a, ∀ x ∈ A z, NearΓ σ (v (evl e R x)) (ν R) := by
  have hA := h.definable
  have hne : ∀ᶠ z in genFilter a, (A z).Nonempty := h.nonempty
  choose ν hν using fun R : Fin m → K => h.exists_limit (f := evl e R) (by fun_prop)
  -- the limits are unique
  have huniq {R : Fin m → K} {γ : Γ K} (hγ : ∀ σ : Γ K, 1 < σ → ∀ᶠ z in genFilter a, ∀ x,
      x ∈ A z → NearΓ σ (v (evl e R x)) γ) : ν R = γ := by
    refine le_antisymm (le_of_forall_near fun σ hσ => ?_) (le_of_forall_near fun σ hσ => ?_) <;>
      obtain ⟨z, ⟨x, hx⟩, h₁, h₂⟩ := (hne.and ((hν R σ hσ).and (hγ σ hσ))).exists
    · exact (h₁ x hx).2.trans (by gcongr; exact (h₂ x hx).1)
    · exact (h₂ x hx).2.trans (by gcongr; exact (h₁ x hx).1)
  refine ⟨ν, ?_, ⟨fun R S => le_of_forall_near fun σ hσ => ?_, fun c R => huniq fun σ hσ => ?_⟩, hν⟩
  · refine .of_graph_sort ((congrArg Def[K] (funext fun p => propext ?_)).mp
      (?_ : Def[K] fun p : (Fin m → K) × Γ K => ∀ σ : Γ K, 1 < σ →
        {z | ∀ x, x ∈ A z → NearΓ σ (v (evl e p.1 x)) p.2} ∈ genFilter a))
    · constructor
      · exact fun h => huniq h
      · rintro h σ hσ
        rw [← h]
        exact hν p.1 σ hσ
    · unfold NearΓ
      fun_prop
  · obtain ⟨z, ⟨x, hx⟩, h₁, h₂, h₃⟩ := (hne.and ((hν R σ hσ).and
      ((hν S σ hσ).and (hν (R + S) σ hσ)))).exists
    refine (h₃ x hx).2.trans ?_
    gcongr
    rw [evl_add]
    refine (v.map_add _ _).trans (max_le ((h₁ x hx).1.trans ?_) ((h₂ x hx).1.trans ?_)) <;> gcongr
    · exact le_max_left _ _
    · exact le_max_right _ _
  · filter_upwards [hν R σ hσ] with z hz x hx
    rw [evl_smul, map_mul]
    obtain ⟨h₁, h₂⟩ := hz x hx
    constructor
    · calc v c * v (evl e R x) ≤ v c * (σ * ν R) := by gcongr
        _ = σ * (v c * ν R) := by ac_rfl
    · calc v c * ν R ≤ v c * (σ * v (evl e R x)) := by gcongr
        _ = σ * (v c * v (evl e R x)) := by ac_rfl

end Piece

/-! ### Finitely many limit seminorms -/

section LimitForms

variable {r n d m : ℕ} (e : (Fin n → Fin (d + 1)) ≃ Fin m) {M : Type*}

/-- For almost all `z` there is a representative of `w` in `Q z` at which the values of given
polynomials `R i` are close to the numbers `ν (R i)`. -/
def HasLimit (Q : (Fin r → K) → Set (Fin n → K)) (π : (Fin n → K) → M) (I : Type)
    (a : Fin r → K) (w : M) (ν : (Fin m → K) → Γ K) : Prop :=
  ∀ R : I → Fin m → K, ∀ σ : Γ K, 1 < σ →
    {z | ∃ x, (x ∈ Q z ∧ π x = w) ∧ ∀ i, NearΓ σ (v (evl e (R i) x)) (ν (R i))} ∈ genFilter a

omit [IsAlgClosed K] in
theorem HasLimit.comp {Q : (Fin r → K) → Set (Fin n → K)} {π : (Fin n → K) → M} {I J : Type}
    {a : Fin r → K} {w : M} {ν : (Fin m → K) → Γ K} (h : HasLimit e Q π J a w ν) {f : I → J}
    (hf : Function.Injective f) : HasLimit e Q π I a w ν := by
  intro R σ hσ
  filter_upwards [h (Function.extend f R 0) σ hσ] with z ⟨x, hx, hx'⟩
  exact ⟨x, hx, fun i => by simpa [hf.extend_apply] using hx' (f i)⟩

/-- The product of a matrix and a vector. -/
def mat (W : Fin m × Fin m → K) (R : Fin m → K) (i : Fin m) : K := ∑ j, W (i, j) * R j

omit [IsAlgClosed K] in
@[fun_prop]
theorem def_mat {X : Type*} [PlotSpace valLang K X] {W : X → Fin m × Fin m → K} {R : X → Fin m → K}
    (hW : Def[K] W) (hR : Def[K] R) : Def[K] fun x => mat (W x) (R x) :=
  .pi fun i => def_finset_sum _ fun j => by fun_prop

omit [IsAlgClosed K] in
theorem isSeminorm_nrm_mat (W : Fin m × Fin m → K) : IsSeminorm fun R => nrm (mat W R) := by
  refine ⟨fun R S => ?_, fun c R => ?_⟩
  · have h : mat W (R + S) = mat W R + mat W S := by
      ext i
      simp [mat, mul_add, Finset.sum_add_distrib]
    rw [h]
    exact nrm_add_le _ _
  · have h : mat W (c • R) = c • mat W R := by
      ext i
      simp only [mat, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h, nrm_smul]

omit [IsAlgClosed K] in
/-- The maximum of the values of linearly independent linear forms is given by a matrix. -/
theorem exists_nrm_mat_eq {n' : ℕ} (ℓ : (Fin m → K) →ₗ[K] (Fin n' → K))
    (hℓ : Function.Surjective ℓ) : ∃ W : Fin m × Fin m → K, ∀ R, nrm (mat W R) = nrm (ℓ R) := by
  have hn : n' ≤ m := by
    have := ℓ.finrank_range_le
    rw [LinearMap.range_eq_top.2 hℓ] at this
    simpa using this
  refine ⟨fun p => if h : (p.1 : ℕ) < n' then ℓ (Pi.single p.2 1) ⟨p.1, h⟩ else 0, fun R => ?_⟩
  have key (i : Fin m) (hi : (i : ℕ) < n') : mat (fun p => if h : (p.1 : ℕ) < n' then
      ℓ (Pi.single p.2 1) ⟨p.1, h⟩ else 0) R i = ℓ R ⟨i, hi⟩ := by
    have h₁ : R = ∑ j, R j • Pi.single (M := fun _ => K) j (1 : K) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [h₁, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hi, mul_comm]
  refine le_antisymm (nrm_le_iff.2 fun i => ?_) (nrm_le_iff.2 fun i => ?_)
  · by_cases hi : (i : ℕ) < n'
    · rw [key i hi]
      exact v_le_nrm _ _
    · simp [mat, hi]
  · have := v_le_nrm (mat (fun p => if h : (p.1 : ℕ) < n' then ℓ (Pi.single p.2 1) ⟨p.1, h⟩
      else 0) R) (Fin.castLE hn i)
    rwa [key (Fin.castLE hn i) i.2] at this

variable [PlotSpace valLang K M] [IsSort valLang K M] {Q : (Fin r → K) → Set (Fin n → K)}
  {π : (Fin n → K) → M}

/-- For every element of `M` there is a limit seminorm that is given by a matrix. -/
theorem exists_hasLimit_mat (hπ : Def[K] π) (hQ : Def[K] Q) (hQfin : ∀ z, (Q z).Finite)
    (hrep : ∀ w, ∃ α : Fin r → k K, ∀ z : Fin r → K, (∀ i, rs (z i) = α i) → ∃ x ∈ Q z, π x = w)
    (I : Type) [Finite I] (w : M) : ∃ (W : Fin m × Fin m → K) (a : Fin r → K),
      (∀ i, v (a i) ≤ 1) ∧ HasLimit e Q π I a w fun R => nrm (mat W R) := by
  obtain ⟨α, hα⟩ := hrep w
  choose a ha ha' using fun i => exists_rs_eq (α i)
  -- for almost all `z` there is a representative in `Q z`
  have hne : {z | {x | x ∈ Q z ∧ π x = w}.Nonempty} ∈ genFilter a := by
    filter_upwards [polydisc_mem_genFilter a] with z hz
    have hz₁ (i) : v (z i) ≤ 1 := by
      have h : z i = (z i - a i) + a i := by ring
      rw [h]
      exact (v.map_add _ _).trans (max_le (hz i).le (ha i))
    exact hα z fun i => ((rs_eq_rs (hz₁ i) (ha i)).2 (hz i)).trans (ha' i)
  obtain ⟨A, hA, hAF⟩ := exists_isPiece a (F := fun z => {x | x ∈ Q z ∧ π x = w})
    (.ofPred (.and (by fun_prop) (.eq_sort (hπ.comp .snd) (by fun_prop))))
    (fun z => (hQfin z).subset (sep_subset _ _)) hne
  obtain ⟨ν, hν, hsemi, hlim⟩ := hA.exists_seminorm e
  -- the seminorm is given by linear forms
  obtain ⟨𝓛, -, h𝓛, h⟩ := exists_finite_forms (T := Fin 0 → K) (r := 0) (N := 1) (ν := fun _ => ν)
    (hν.comp .snd) (Λ := univ) (.const_prop True) (fun _ _ => hsemi) (Z := fun _ => univ)
    ⟨.const_set (.const_prop True), fun _ _ => mem_iUnion.2 ⟨default, mem_univ _⟩,
      fun _ f _ => ⟨0, 1, by simp, rfl⟩⟩
  obtain ⟨ℓ, hℓ, hℓ'⟩ := h default (mem_univ _)
  obtain ⟨W, hW⟩ := exists_nrm_mat_eq ℓ.2 (h𝓛 ℓ hℓ)
  refine ⟨W, a, ha, fun R σ hσ => ?_⟩
  have hall : ∀ᶠ z in genFilter a, ∀ i, ∀ x ∈ A z, NearΓ σ (v (evl e (R i) x)) (ν (R i)) :=
    Filter.eventually_all.2 fun i => hlim (R i) σ hσ
  filter_upwards [hA.nonempty, hall] with z ⟨x, hx⟩ hz
  refine ⟨x, hAF z hx, fun i => ?_⟩
  rw [hW, ← hℓ']
  exact hz i x hx

/-- **Finitely many limit seminorms.** There is a finite set of families of linearly independent
linear forms such that for every element `w` of `M` one of these families gives a limit seminorm
for `w`. -/
theorem exists_finite_limitForms (hπ : Def[K] π) (hQ : Def[K] Q) (hQfin : ∀ z, (Q z).Finite)
    (hrep : ∀ w, ∃ α : Fin r → k K, ∀ z : Fin r → K, (∀ i, rs (z i) = α i) → ∃ x ∈ Q z, π x = w)
    (I : Type) [Finite I] : ∃ 𝓛 : Set (Σ n', (Fin m → K) →ₗ[K] (Fin n' → K)), 𝓛.Finite ∧
      ∀ w : M, ∃ ℓ ∈ 𝓛, ∃ a, HasLimit e Q π I a w fun R => nrm (ℓ.2 R) := by
  classical
  obtain ⟨N, hN⟩ := exists_infinite_or_encard_le hQ
  replace hN (z) : (Q z).encard ≤ N := (hN z).resolve_left (not_infinite.2 (hQfin z))
  -- we consider also polynomials for the pairs of `N + 1` seminorms
  let J := I ⊕ (Fin (N + 1) × Fin (N + 1))
  let P (α : Fin r → k K) (W : Fin m × Fin m → K) : Prop := ∃ (w : M) (a : Fin r → K),
    (∀ i, v (a i) ≤ 1 ∧ rs (a i) = α i) ∧ HasLimit e Q π J a w fun R => nrm (mat W R)
  have hP : Def[K] fun p : (Fin r → k K) × (Fin m × Fin m → K) => P p.1 p.2 := by
    have := Fintype.ofFinite I
    unfold P HasLimit
    refine .exists_sort (.exists_sort (.and (by fun_prop) (.forall_sort (.forall_sort (.imp
      (by fun_prop) (def_mem_genFilter (.ofPred (.exists_sort (.and (.and (by fun_prop)
        (.eq_sort (hπ.comp .snd) (by fun_prop))) (.forall_finite fun i => ?_))))
          (by fun_prop)))))))
    unfold NearΓ
    fun_prop
  let Λ : Set (Fin m × Fin m → K) := {W | ∃ α, P α W}
  have hΛ : DefSet[K] Λ := .exists_sort (P := fun W α => P α W)
    (hP.comp (g := fun p : (Fin m × Fin m → K) × (Fin r → k K) => (p.2, p.1)) (by fun_prop))
  have hcov : CovNorms (fun W R => nrm (mat W R)) Λ N fun α => {W | P α W} := by
    refine ⟨.ofPred hP, fun W ⟨α, h⟩ => mem_iUnion.2 ⟨α, h⟩, fun α f hf => ?_⟩
    by_contra! hcon
    choose w a ha hlim using fun i => (hf i).1
    -- polynomials that distinguish the seminorms
    have hR (p : Fin (N + 1) × Fin (N + 1)) : ∃ R, p.1 ≠ p.2 →
        nrm (mat (f p.1) R) ≠ nrm (mat (f p.2) R) := by
      by_cases hp : p.1 = p.2
      · exact ⟨0, fun h => (h hp).elim⟩
      · obtain ⟨R, hR⟩ := Function.ne_iff.1 (hcon p.1 p.2 hp)
        exact ⟨R, fun _ => hR⟩
    choose R hR using hR
    have hσ (p : Fin (N + 1) × Fin (N + 1)) : ∃ σ : Γ K, 1 < σ ∧ (p.1 ≠ p.2 → ∀ γ : Γ K,
        ¬ (NearΓ σ γ (nrm (mat (f p.1) (R p))) ∧ NearΓ σ γ (nrm (mat (f p.2) (R p))))) := by
      by_cases hp : p.1 = p.2
      · obtain ⟨σ, hσ⟩ := exists_one_lt (K := K)
        exact ⟨σ, hσ, fun h => (h hp).elim⟩
      · by_contra! h
        refine hR p hp (le_antisymm (le_of_forall_near fun σ hσ => ?_)
          (le_of_forall_near fun σ hσ => ?_)) <;> obtain ⟨-, γ, h₁, h₂⟩ := h σ hσ
        · exact h₁.2.trans (by gcongr; exact h₂.1)
        · exact h₂.2.trans (by gcongr; exact h₁.1)
    choose σ hσ hσ' using hσ
    obtain ⟨σ₀, hσ₀, h₀⟩ := exists_one_lt_forall_le (finite_range σ) (by
      rintro _ ⟨p, rfl⟩
      exact hσ p)
    -- for a suitable `z` the seminorms are realized by different elements of `Q z`
    have hall : ∀ᶠ z in genFilter (a 0), ∀ i, ∃ x, (x ∈ Q z ∧ π x = w i) ∧ ∀ l : J,
        NearΓ σ₀ (v (evl e (Sum.elim 0 R l) x)) (nrm (mat (f i) (Sum.elim 0 R l))) := by
      refine Filter.eventually_all.2 fun i => ?_
      have h₁ : genFilter (a i) = genFilter (a 0) := genFilter_congr fun l =>
        (rs_eq_rs (ha i l).1 (ha 0 l).1).1 ((ha i l).2.trans (ha 0 l).2.symm)
      rw [← h₁]
      exact hlim i (Sum.elim 0 R) σ₀ hσ₀
    obtain ⟨z, hz⟩ := hall.exists
    choose x hx hx' using hz
    have hinj : Function.Injective x := by
      intro i j hij
      by_contra hne
      have h₁ := hx' i (.inr (i, j))
      have h₂ := hx' j (.inr (i, j))
      rw [← hij] at h₂
      have h₃ := h₀ _ (mem_range_self (i, j))
      exact hσ' (i, j) hne _ ⟨GermSort.near_mono (S := Γ K) hσ₀ h₃ h₁,
        GermSort.near_mono (S := Γ K) hσ₀ h₃ h₂⟩
    have h₁ := ((le_encard_iff_exists_fin_injective (Q z) (N + 1)).2
      ⟨x, fun i => (hx i).1, hinj⟩).trans (hN z)
    exact absurd h₁ (by exact_mod_cast Nat.not_succ_le_self N)
  obtain ⟨𝓛, h𝓛, -, h⟩ := exists_finite_forms (T := Fin m × Fin m → K)
    (ν := fun W R => nrm (mat W R)) (by fun_prop) hΛ (fun W _ => isSeminorm_nrm_mat W) hcov
  refine ⟨𝓛, h𝓛, fun w => ?_⟩
  obtain ⟨W, a, ha, hW⟩ := exists_hasLimit_mat e hπ hQ hQfin hrep J w
  obtain ⟨ℓ, hℓ, hℓ'⟩ := h W ⟨fun i => rs (a i), w, a, fun i => ⟨ha i, rfl⟩, hW⟩
  refine ⟨ℓ, hℓ, a, ?_⟩
  simp only [← hℓ']
  exact hW.comp e Sum.inl_injective

end LimitForms

end P0021
