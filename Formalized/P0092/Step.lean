module

public import Formalized.P0092.Finite
public import Formalized.P0092.Split
public import Mathlib.Data.Nat.Size

/-!
# P0092: the parts of one step of the construction

Let `S` be a good stage, and let `σ` and `τ` be terms. In the construction we need a good extension
`S'` of `S` that has all properties in `P0092.Step`. First, all leaves are split by `σ`, for all
choices of leaves for the other variables of `σ` (`P0092.exists_split_all`). Then the set of tuples
is shrunk finitely many times (`P0092.exists_forall_shrink`). Let `x` be a tuple, and consider the
values of `σ` and `τ` at given entries of `x`.

* We decide whether `τ < σ` or `σ ≤ τ` (`P0092.IsLarge.filter_or`).
* If `σ ≤ τ`, we find a term `μ` in the common variables of `σ` and `τ` with `σ ≤ μ ≤ τ`
  (`P0092.IsLarge.exists_interpolant`).
* We make the number of binary digits of the value of `σ`, cut off at `n`, constant
  (`P0092.IsLarge.exists_size`). Then the value is constant up to a factor `2`.

This is done for all choices of leaves for the variables of `σ` and `τ`.

In this file the new stages, sets of tuples and terms are arbitrary. For the model we need that they
are defined by formulas. In `Formalized.P0092.Main.IntStep` we derive this from the results of this
file, and there the parts are put together (`P0092.Main.exists_internal_step`).
-/

@[expose] public section

open Filter Finset

namespace P0092

set_option linter.concreteInstances false

variable [Index]

variable {S S' S'' : Stage} {π π' : ℕ → ℕ} {e : ℕ}

/-! ### Splitting all leaves -/

/-- Two different leaves of `S'` below `e` have the same width as `e`. -/
def TwoWide (S : Stage) (π : ℕ → ℕ) (S' : Stage) (e : ℕ) : Prop :=
  ∃ c ∈ S'.E, ∃ c' ∈ S'.E, c ≠ c' ∧ π c = e ∧ π c' = e ∧ S'.W c = S.W e ∧ S'.W c' = S.W e

/-- The property `P0092.TwoWide` is preserved by further extensions. -/
theorem TwoWide.ext (h : TwoWide S π S' e) (hx : Ext S' π' S'') : TwoWide S (π ∘ π') S'' e := by
  obtain ⟨c, hc, c', hc', hne, hce, hce', hW, hW'⟩ := h
  obtain ⟨d, hd, rfl, hdW⟩ := hx.wide c hc
  obtain ⟨d', hd', rfl, hdW'⟩ := hx.wide c' hc'
  exact ⟨d, hd, d', hd', fun h => hne (h ▸ rfl), hce, hce', hdW.trans hW, hdW'.trans hW'⟩

omit [Index] in
/-- If the leaf `c` below `e` has the width of `e`, and if there are two leaves below `c` with the
same width, then these are two leaves below `e` with the width of `e`. -/
theorem TwoWide.of_leaf {c : ℕ} (h : TwoWide S' π' S'' c) (hce : π c = e) (hW : S'.W c = S.W e) :
    TwoWide S (π ∘ π') S'' e := by
  obtain ⟨d, hd, d', hd', hne, hdc, hdc', hdW, hdW'⟩ := h
  exact ⟨d, hd, d', hd', hne, by rw [Function.comp_apply, hdc, hce],
    by rw [Function.comp_apply, hdc', hce], hdW.trans hW, hdW'.trans hW⟩

/-- A leaf `e` of a good stage can be split by `σ` for all choices of different leaves for the other
variables of `σ`, and into at least two leaves with the same width, without a change of the other
leaves. -/
theorem exists_split_leaf (hS : S.Good) (he : e ∈ S.E) {m : ℕ} (σ : ℕ → ℕ → (Fin m → ℕ) → ℕ) :
    ∃ (π : ℕ → ℕ) (S' : Stage), S'.Good ∧ Ext S π S' ∧ OnlyAt e π S' ∧ TwoWide S π S' e ∧
      ∀ f : Fin m → ℕ, Function.Injective f → (∀ l, f l ∈ S.E ∧ f l ≠ e) →
        Splits S π S' e σ f := by
  classical
  have key : ∀ 𝓕 : Finset (Fin m → ℕ),
      (∀ f ∈ 𝓕, Function.Injective f ∧ ∀ l, f l ∈ S.E ∧ f l ≠ e) →
      ∃ (π : ℕ → ℕ) (S' : Stage), S'.Good ∧ Ext S π S' ∧ OnlyAt e π S' ∧ TwoWide S π S' e ∧
        ∀ f ∈ 𝓕, Splits S π S' e σ f := by
    intro 𝓕
    induction 𝓕 using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨π, S', h₁, h₂, h₃, h₄, -⟩ :=
        exists_split hS he (m := 0) (fun _ _ _ => 0) Fin.elim0 fun l => l.elim0
      exact ⟨π, S', h₁, h₂, h₃, h₄, by simp⟩
    | insert f₀ 𝓕 _ ih =>
      intro h𝓕
      obtain ⟨π, S', hS', hx, hO, h2, hsp⟩ := ih fun f hf => h𝓕 f (mem_insert_of_mem hf)
      obtain ⟨c, hc, hce, hcW⟩ := hx.wide e he
      -- the leaves that belong to the other variables are still leaves
      have hmem : ∀ f ∈ insert f₀ 𝓕, ∀ l, f l ∈ S'.E ∧ π (f l) = f l ∧ f l ≠ c := by
        intro f hf l
        obtain ⟨hl, hle⟩ := (h𝓕 f hf).2 l
        obtain ⟨h₁, h₂, -⟩ := hO.mem hx hl hle
        exact ⟨h₁, h₂, fun h => hle (by rw [← h₂, h, hce])⟩
      obtain ⟨π', S'', hS'', hx', hO', h2', hsp'⟩ := exists_split hS' hc σ f₀ fun l =>
        ⟨(hmem f₀ (mem_insert_self _ _) l).1, (hmem f₀ (mem_insert_self _ _) l).2.2⟩
      refine ⟨π ∘ π', S'', hS'', hx.trans hx', hO.trans hx' hce hO', h2.ext hx', fun f hf => ?_⟩
      obtain rfl | hf𝓕 := mem_insert.1 hf
      · exact hsp'.of_leaf hx hc hce hcW
      · refine (hsp f hf𝓕).ext hx' (fun l => ⟨(hmem f hf l).1, ?_⟩) (h𝓕 f hf).1 fun l => ?_
        · rw [(hmem f hf l).2.1]
          exact ((h𝓕 f hf).2 l).2
        · have := hO'.mem hx' (hmem f hf l).1 (hmem f hf l).2.2
          exact ⟨this.1, this.2.1⟩
  obtain ⟨π, S', h₁, h₂, h₃, h₄, h₅⟩ :=
    key {f ∈ Fintype.piFinset fun _ => S.E.erase e | Function.Injective f} fun f hf => by
      rw [mem_filter, Fintype.mem_piFinset] at hf
      exact ⟨hf.2, fun l => ⟨mem_of_mem_erase (hf.1 l), ne_of_mem_erase (hf.1 l)⟩⟩
  refine ⟨π, S', h₁, h₂, h₃, h₄, fun f hf hfE => h₅ f ?_⟩
  rw [mem_filter, Fintype.mem_piFinset]
  exact ⟨fun l => mem_erase.2 ⟨(hfE l).2, (hfE l).1⟩, hf⟩

/-- All leaves of a good stage can be split by `σ`, for all choices of leaves for the other
variables of `σ` that lie below different leaves, and into at least two leaves with the same
width. -/
theorem exists_split_all (hS : S.Good) {m : ℕ} (σ : ℕ → ℕ → (Fin m → ℕ) → ℕ) :
    ∃ (π : ℕ → ℕ) (S' : Stage), S'.Good ∧ Ext S π S' ∧ ∀ e ∈ S.E, TwoWide S π S' e ∧
      ∀ f : Fin m → ℕ, (∀ l, f l ∈ S'.E ∧ π (f l) ≠ e) → Function.Injective (π ∘ f) →
        Splits S π S' e σ f := by
  classical
  have key : ∀ D ⊆ S.E, ∃ (π : ℕ → ℕ) (S' : Stage), S'.Good ∧ Ext S π S' ∧
      ∀ e ∈ D, TwoWide S π S' e ∧ ∀ f : Fin m → ℕ, (∀ l, f l ∈ S'.E ∧ π (f l) ≠ e) →
        Function.Injective (π ∘ f) → Splits S π S' e σ f := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact fun _ => ⟨id, S, hS, Ext.refl hS, by simp⟩
    | insert e₀ D _ ih =>
      intro hD
      obtain ⟨π, S', hS', hx, h⟩ := ih fun e he => hD (mem_insert_of_mem he)
      obtain ⟨c, hc, hce, hcW⟩ := hx.wide e₀ (hD (mem_insert_self _ _))
      obtain ⟨π', S'', hS'', hx', hO, h2, hsp⟩ := exists_split_leaf hS' hc σ
      refine ⟨π ∘ π', S'', hS'', hx.trans hx', fun e he => ?_⟩
      obtain rfl | heD := mem_insert.1 he
      · refine ⟨h2.of_leaf hce hcW, fun f hf hinj => ?_⟩
        have hf' : ∀ l, π' (f l) = f l := fun l =>
          hO _ (hf l).1 fun h => (hf l).2 (by rw [Function.comp_apply, h, hce])
        refine (hsp f (fun i j hij => hinj ?_) fun l => ⟨?_, fun h => ?_⟩).of_leaf hx hc hce hcW
        · simp only [Function.comp_apply, hij]
        · exact hf' l ▸ hx'.maps _ (hf l).1
        · exact (hf l).2 (by rw [Function.comp_apply, hf', h, hce])
      · refine ⟨(h e heD).1.ext hx', fun f hf hinj => ?_⟩
        exact ((h e heD).2 (π' ∘ f) (fun l => ⟨hx'.maps _ (hf l).1, (hf l).2⟩) hinj).ext hx'
          (fun l => ⟨hx'.maps _ (hf l).1, (hf l).2⟩) (hinj.of_comp (f := π)) fun l =>
            ⟨(hf l).1, rfl⟩
  exact key S.E Subset.rfl

/-! ### Shrinking the set of tuples -/

/-- The set `Γ` of tuples is contained in the product of the intervals of the stage `S`, and it is
thick there. -/
def IsLarge (S : Stage) (Γ : ℕ → Finset (ℕ →₀ ℕ)) : Prop :=
  (∀ᶠ n in 𝒰, Γ n ⊆ S.box n) ∧ Thick fun n => (#(Γ n) : ℝ) / #(S.box n)

/-- Finitely many tasks can be done one after the other by shrinking the set of tuples, if every
single task can be done in this way and stays done under further shrinking. All sets of tuples have
a given property `𝒢`, for example that they are large. -/
theorem exists_forall_shrink {ι : Type*} (s : Finset ι)
    (Q : ι → (ℕ → Finset (ℕ →₀ ℕ)) → Prop)
    (hmono : ∀ i Γ Γ', (∀ᶠ n in 𝒰, Γ' n ⊆ Γ n) → Q i Γ → Q i Γ')
    {𝒢 : (ℕ → Finset (ℕ →₀ ℕ)) → Prop}
    (hex : ∀ i ∈ s, ∀ Γ, 𝒢 Γ → ∃ Γ', 𝒢 Γ' ∧ (∀ᶠ n in 𝒰, Γ' n ⊆ Γ n) ∧ Q i Γ')
    {Γ : ℕ → Finset (ℕ →₀ ℕ)} (hΓ : 𝒢 Γ) :
    ∃ Γ', 𝒢 Γ' ∧ (∀ᶠ n in 𝒰, Γ' n ⊆ Γ n) ∧ ∀ i ∈ s, Q i Γ' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Γ, hΓ, Eventually.of_forall fun _ => Subset.rfl, by simp⟩
  | insert i s _ ih =>
    obtain ⟨Γ₁, h₁, hs₁, hQ₁⟩ := ih fun j hj => hex j (mem_insert_of_mem hj)
    obtain ⟨Γ₂, h₂, hs₂, hQ₂⟩ := hex i (mem_insert_self i s) Γ₁ h₁
    refine ⟨Γ₂, h₂, ?_, fun j hj => ?_⟩
    · filter_upwards [hs₁, hs₂] with n h h' using h'.trans h
    · obtain rfl | hj := mem_insert.1 hj
      · exact hQ₂
      · exact hmono j Γ₁ Γ₂ hs₂ (hQ₁ j hj)

/-- One of two complementary parts of a large set of tuples is large. -/
theorem IsLarge.filter_or {Γ : ℕ → Finset (ℕ →₀ ℕ)} (hΓ : IsLarge S Γ)
    (p : ℕ → (ℕ →₀ ℕ) → Prop) [∀ n, DecidablePred (p n)] :
    IsLarge S (fun n => {x ∈ Γ n | p n x}) ∨ IsLarge S (fun n => {x ∈ Γ n | ¬ p n x}) := by
  have key : ∀ (q : ℕ → (ℕ →₀ ℕ) → Prop) [∀ n, DecidablePred (q n)],
      (∀ᶠ n in 𝒰, #(Γ n) ≤ 2 * #{x ∈ Γ n | q n x}) → IsLarge S (fun n => {x ∈ Γ n | q n x}) := by
    intro q _ hq
    refine ⟨?_, (hΓ.2.div_const two_pos).mono ?_⟩
    · filter_upwards [hΓ.1] with n hn using (filter_subset _ _).trans hn
    · filter_upwards [hq] with n hn
      have : (#(Γ n) : ℝ) ≤ 2 * #{x ∈ Γ n | q n x} := by exact_mod_cast hn
      rw [div_right_comm]
      gcongr
      linarith
  have h : ∀ᶠ n in 𝒰, #(Γ n) ≤ 2 * #{x ∈ Γ n | p n x} ∨ #(Γ n) ≤ 2 * #{x ∈ Γ n | ¬ p n x} := by
    refine Eventually.of_forall fun n => ?_
    have := card_filter_add_card_filter_not (s := Γ n) (p n)
    lia
  exact (Ultrafilter.eventually_or.1 h).imp (key p) (key _)

/-- The restriction of the tuple `x` to the leaves in `A`. -/
noncomputable def restr (A : Finset ℕ) (x : ℕ →₀ ℕ) : ℕ →₀ ℕ := Finsupp.indicator A fun i _ => x i

omit [Index] in
theorem restr_of_mem {A : Finset ℕ} {i : ℕ} (hi : i ∈ A) (x : ℕ →₀ ℕ) : restr A x i = x i :=
  Finsupp.indicator_of_mem hi _

omit [Index] in
theorem restr_of_notMem {A : Finset ℕ} {i : ℕ} (hi : i ∉ A) (x : ℕ →₀ ℕ) : restr A x i = 0 :=
  Finsupp.indicator_of_notMem hi _

omit [Index] in
theorem restr_mem {A : Finset ℕ} (hA : A ⊆ S.E) {n : ℕ} {x : ℕ →₀ ℕ} (hx : x ∈ S.box n) :
    restr A x ∈ A.finsupp fun i => S.X i n := by
  rw [mem_finsupp_iff]
  refine ⟨by exact_mod_cast Finsupp.support_indicator_subset _ _, fun i hi => ?_⟩
  rw [restr_of_mem hi]
  exact (mem_finsupp_iff.1 hx).2 i (hA hi)

/-- **Interpolation.** Suppose that `σ ≤ τ` for all tuples in a large set, where `σ` and `τ` depend
on the leaves `f l` and `g l`. Then there is a large subset for which some term `μ` in the common
leaves of `σ` and `τ` lies between `σ` and `τ`. -/
theorem IsLarge.exists_interpolant {Γ : ℕ → Finset (ℕ →₀ ℕ)} (hΓ : IsLarge S Γ) {σ τ : Term}
    {f : Fin σ.1 → ℕ} {g : Fin τ.1 → ℕ} (hf : ∀ l, f l ∈ S.E) (hg : ∀ l, g l ∈ S.E)
    (h : ∀ᶠ n in 𝒰, ∀ x ∈ Γ n, σ.2 n (fun l => x (f l)) ≤ τ.2 n (fun l => x (g l))) :
    ∃ Γ', IsLarge S Γ' ∧ (∀ᶠ n in 𝒰, Γ' n ⊆ Γ n) ∧ ∃ (μ : Term) (h : Fin μ.1 → ℕ),
      (∀ l, h l ∈ Set.range f ∩ Set.range g) ∧ ∀ᶠ n in 𝒰, ∀ x ∈ Γ' n,
        σ.2 n (fun l => x (f l)) ≤ μ.2 n (fun l => x (h l)) ∧
        μ.2 n (fun l => x (h l)) ≤ τ.2 n (fun l => x (g l)) := by
  classical
  -- the leaves are divided into three parts
  set V : Finset ℕ := univ.image f ∩ univ.image g with hV
  set U : Finset ℕ := univ.image f \ V with hU
  set R : Finset ℕ := S.E \ univ.image f with hR
  have hfE : univ.image f ⊆ S.E := fun i hi => by
    obtain ⟨l, -, rfl⟩ := mem_image.1 hi
    exact hf l
  have hVr : ∀ i ∈ V, i ∈ Set.range f ∩ Set.range g := fun i hi => by
    simpa [hV] using hi
  have hVE : V ⊆ S.E := inter_subset_left.trans hfE
  have hUE : U ⊆ S.E := sdiff_subset.trans hfE
  have hRE : R ⊆ S.E := sdiff_subset
  have hUV : Disjoint U V := sdiff_disjoint
  have hUVf : U ∪ V = univ.image f := sdiff_union_of_subset inter_subset_left
  have hUVR : Disjoint (U ∪ V) R := by rw [hUVf]; exact disjoint_sdiff
  have hE : U ∪ V ∪ R = S.E := by rw [hUVf]; exact union_sdiff_of_subset hfE
  have hbox : ∀ n, #(S.box n) = #(U.finsupp fun i => S.X i n) * #(V.finsupp fun i => S.X i n) *
      #(R.finsupp fun i => S.X i n) := fun n => by
    simp only [Stage.box, card_finsupp]
    rw [← prod_union hUV, ← prod_union hUVR, hE]
  let φ : (ℕ →₀ ℕ) → (ℕ →₀ ℕ) × (ℕ →₀ ℕ) × (ℕ →₀ ℕ) := fun x => (restr U x, restr V x, restr R x)
  -- the values of the two terms are determined by two of the parts
  have hσ : ∀ (x : ℕ →₀ ℕ) l, restr U x (f l) + restr V x (f l) = x (f l) := by
    intro x l
    have hl : f l ∈ U ∪ V := hUVf ▸ mem_image_of_mem f (mem_univ l)
    obtain hl | hl := mem_union.1 hl
    · rw [restr_of_mem hl, restr_of_notMem (disjoint_left.1 hUV hl), add_zero]
    · rw [restr_of_mem hl, restr_of_notMem (disjoint_right.1 hUV hl), zero_add]
  have hτ : ∀ (x : ℕ →₀ ℕ) l, restr V x (g l) + restr R x (g l) = x (g l) := by
    intro x l
    have hl : g l ∈ univ.image g := mem_image_of_mem g (mem_univ l)
    by_cases hlf : g l ∈ univ.image f
    · rw [restr_of_mem (mem_inter.2 ⟨hlf, hl⟩), restr_of_notMem fun h => (mem_sdiff.1 h).2 hlf,
        add_zero]
    · rw [restr_of_mem (mem_sdiff.2 ⟨hg l, hlf⟩), restr_of_notMem fun h => hlf (mem_inter.1 h).1,
        zero_add]
  have hφ : ∀ n, Γ n ⊆ S.box n → Set.InjOn φ (Γ n) := by
    intro n hn x hx y hy hxy
    simp only [φ, Prod.mk.injEq] at hxy
    ext i
    by_cases hi : i ∈ S.E
    · rw [← hE, mem_union, mem_union] at hi
      obtain (hi | hi) | hi := hi
      · rw [← restr_of_mem hi x, hxy.1, restr_of_mem hi]
      · rw [← restr_of_mem hi x, hxy.2.1, restr_of_mem hi]
      · rw [← restr_of_mem hi x, hxy.2.2, restr_of_mem hi]
    · rw [Finsupp.notMem_support_iff.1 fun h => hi ((mem_finsupp_iff.1 (hn hx)).1 h),
        Finsupp.notMem_support_iff.1 fun h => hi ((mem_finsupp_iff.1 (hn hy)).1 h)]
  -- the finite combinatorics for one `n`
  have key : ∀ n, ∃ (μ : (ℕ →₀ ℕ) → ℕ) (G' : Finset (ℕ →₀ ℕ)), Γ n ⊆ S.box n →
      (∀ x ∈ Γ n, σ.2 n (fun l => x (f l)) ≤ τ.2 n (fun l => x (g l))) →
      G' ⊆ Γ n ∧ #(Γ n) ^ 2 ≤ 2 * #(S.box n) * #G' ∧ ∀ x ∈ G',
        σ.2 n (fun l => x (f l)) ≤ μ (restr V x) ∧ μ (restr V x) ≤ τ.2 n (fun l => x (g l)) := by
    intro n
    by_cases hn : Γ n ⊆ S.box n ∧
      ∀ x ∈ Γ n, σ.2 n (fun l => x (f l)) ≤ τ.2 n (fun l => x (g l))
    swap
    · exact ⟨fun _ => 0, ∅, fun h h' => absurd ⟨h, h'⟩ hn⟩
    obtain ⟨hn, hle⟩ := hn
    obtain ⟨μ, G', hG', hcard, hμ⟩ := P0092.exists_interpolant
      (U.finsupp fun i => S.X i n) (V.finsupp fun i => S.X i n) (R.finsupp fun i => S.X i n)
      ((Γ n).image φ) (by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
        simp only [φ, mem_product]
        exact ⟨restr_mem hUE (hn hx), restr_mem hVE (hn hx), restr_mem hRE (hn hx)⟩)
      (fun a b => σ.2 n fun l => a (f l) + b (f l)) (fun b c => τ.2 n fun l => b (g l) + c (g l))
      (by
        intro a b c habc
        obtain ⟨x, hx, hxe⟩ := mem_image.1 habc
        simp only [φ, Prod.mk.injEq] at hxe
        obtain ⟨rfl, rfl, rfl⟩ := hxe
        simpa only [hσ, hτ] using hle x hx)
    refine ⟨μ, {x ∈ Γ n | φ x ∈ G'}, fun _ _ => ⟨filter_subset _ _, ?_, fun x hx => ?_⟩⟩
    · have h₁ : #{x ∈ Γ n | φ x ∈ G'} = #G' := by
        rw [← card_image_of_injOn ((hφ n hn).mono fun x hx => (mem_filter.1 hx).1)]
        congr 1
        ext p
        simp only [mem_image, mem_filter]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact hx.2
        · intro hp
          obtain ⟨x, hx, rfl⟩ := mem_image.1 (hG' hp)
          exact ⟨x, ⟨hx, hp⟩, rfl⟩
      rwa [h₁, hbox n, ← card_image_of_injOn (hφ n hn)]
    · have := hμ _ _ _ (mem_filter.1 hx).2
      simpa only [hσ, hτ] using this
  choose μ Γ' hkey using key
  have hsub : ∀ᶠ n in 𝒰, Γ' n ⊆ Γ n := by
    filter_upwards [hΓ.1, h] with n h₁ h₂ using (hkey n h₁ h₂).1
  refine ⟨Γ', ⟨?_, ?_⟩, hsub, ⟨#V, fun n v => μ n (Finsupp.indicator V fun i hi =>
    v (V.equivFin ⟨i, hi⟩))⟩, fun l => (V.equivFin.symm l : ℕ), fun l => ?_, ?_⟩
  · filter_upwards [hΓ.1, hsub] with n h₁ h₂ using h₂.trans h₁
  · refine ((hΓ.2.pow 2).div_const two_pos).mono ?_
    filter_upwards [hΓ.1, h] with n h₁ h₂
    have h₃ : (#(Γ n) : ℝ) ^ 2 ≤ 2 * #(S.box n) * #(Γ' n) := by exact_mod_cast (hkey n h₁ h₂).2.1
    obtain h₀ | h₀ := (Nat.cast_nonneg (α := ℝ) #(S.box n)).eq_or_lt
    · simp [← h₀]
    · rw [div_pow, div_div, div_le_div_iff₀ (by positivity) h₀]
      nlinarith
  · exact hVr _ (V.equivFin.symm l).2
  · filter_upwards [hΓ.1, h] with n h₁ h₂ x hx
    simp only [Equiv.symm_apply_apply]
    exact (hkey n h₁ h₂).2.2 x hx

/-- A large set of tuples has a large subset on which the value of `σ`, cut off at `n`, always has
the same number of binary digits. -/
theorem IsLarge.exists_size {Γ : ℕ → Finset (ℕ →₀ ℕ)} (hΓ : IsLarge S Γ) (σ : Term)
    (f : Fin σ.1 → ℕ) : ∃ k : ℕ → ℕ,
      IsLarge S fun n => {x ∈ Γ n | Nat.size (min (σ.2 n (fun l => x (f l))) n) = k n} := by
  have key : ∀ n, ∃ k, #(Γ n) ≤
      (Nat.log 2 n + 2) * #{x ∈ Γ n | Nat.size (min (σ.2 n (fun l => x (f l))) n) = k} := by
    intro n
    refine exists_card_le_mul_card_fiber (Γ n) _ _ (by lia) fun x _ => ?_
    have : Nat.size (min (σ.2 n (fun l => x (f l))) n) ≤ Nat.log 2 n + 1 :=
      Nat.size_le.2 ((min_le_right _ _).trans_lt (Nat.lt_pow_succ_log_self one_lt_two n))
    lia
  choose k hk using key
  refine ⟨k, ?_, (thick_log.mul hΓ.2).mono (Eventually.of_forall fun n => ?_)⟩
  · filter_upwards [hΓ.1] with n hn using (filter_subset _ _).trans hn
  · have h₁ : (#(Γ n) : ℝ) ≤ (Nat.log 2 n + 2) *
        #{x ∈ Γ n | Nat.size (min (σ.2 n (fun l => x (f l))) n) = k n} := by exact_mod_cast hk n
    have h₂ : (0 : ℝ) < Nat.log 2 n + 2 := by positivity
    rw [div_mul_div_comm, one_mul, ← div_div]
    gcongr
    rwa [div_le_iff₀' h₂]

omit [Index] in
/-- Two numbers with the same number of binary digits differ at most by a factor `2`. -/
theorem le_two_mul_of_size_eq {a b : ℕ} (h : Nat.size a = Nat.size b) : a ≤ 2 * b := by
  obtain h₀ | h₀ := Nat.eq_zero_or_pos (Nat.size b)
  · have := Nat.size_le.1 (h.trans h₀).le
    lia
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h₀.ne'
    have h₃ := Nat.size_le.1 h.le
    have h₄ : 2 ^ j ≤ b := Nat.lt_size.1 (by lia)
    rw [hj, pow_succ] at h₃
    lia

/-- More terms may be allowed for the interpolation. -/
theorem Step.mono {𝒩 𝕋 : Set Term} (h𝒩 : 𝒩 ⊆ 𝕋) {σ τ : Term} (h : Step 𝒩 S π S' σ τ) :
    Step 𝕋 S π S' σ τ where
  toExt := h.toExt
  two := h.two
  splits := h.splits
  compare f g hf hg :=
    (h.compare f g hf hg).imp_right fun ⟨μ, k, hμ, hk⟩ => ⟨μ, k, h𝒩 hμ, hk⟩
  logConst := h.logConst

end P0092
