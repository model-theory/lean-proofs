module

public import Formalized.Common.Monster.Imaginary
public import Formalized.P0112.ValueOne.SpaceType
import Formalized.Common.Monster.ImaginaryForking
import Formalized.Common.NSOP1.Transfer
import Mathlib.Data.Fintype.Pigeonhole

/-!
# The generic type of the vector space with a marked set does not have algebraic forking

Let `a` be an element of a monster model that is not in the span `⟨Γ⟩` of the marked set `Γ`, and
let `b = a + γ` for some `γ ∈ Γ`. So `a` depends on `b`. Let `e` be an imaginary element in
`acl^eq(a) ∩ acl^eq(b)`. We show that `e ∈ acl^eq(∅)`. Let `Q` be the set of all images of `a` and
of `b` under the automorphisms that fix `e`.

* `P0112.Space.exists_add_mem`: if `y` and `y + γ` belong to `Q`, then there are infinitely many
  `γ' ∈ Γ` such that `y + γ'` belongs to `Q`. The reason is that the transpositions of `γ` with
  other elements of `Γ` extend to automorphisms that fix `y`, and that `e` has only finitely many
  images under them.
* `P0112.Space.exists_sum_mem`: so we can go from `a` to elements `a + γ₁ + … + γₙ` of `Q` for
  every `n`.
* `P0112.Space.mem_aclEq_empty`: by compactness there is an element `x` outside of `⟨a, Γ⟩` such
  that an automorphism over `e` maps `a` to `x`. So `x` is independent from `a`, and
  `e ∈ acl^eq(a) ∩ acl^eq(x) = acl^eq(∅)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Set Submodule
open scoped symmDiff

namespace P0112.Space

open Cardinal

variable {κ : Cardinal.{0}} {𝕄 : Type} [lang.Structure 𝕄] [AddCommGroup 𝕄] [Module (ZMod 2) 𝕄]
  [Compat 𝕄] [BigMonster lang κ 𝕄] [RegularUncountable κ]

/-- The images of `a` and of `b` under the automorphisms that fix the imaginary element `e`. -/
def images (e : Imaginary lang 𝕄) (a b : 𝕄) : Set 𝕄 :=
  {x | ∃ h : 𝕄 ≃[lang] 𝕄, e.map h = e ∧ (h a = x ∨ h b = x)}

omit [AddCommGroup 𝕄] [Module (ZMod 2) 𝕄] [Compat 𝕄] [BigMonster lang κ 𝕄] [RegularUncountable κ] in
theorem apply_mem_images {e : Imaginary lang 𝕄} {a b x : 𝕄} (hx : x ∈ images e a b)
    {σ : 𝕄 ≃[lang] 𝕄} (hσ : e.map σ = e) : σ x ∈ images e a b := by
  obtain ⟨h, he, hx⟩ := hx
  refine ⟨σ.comp h, by rw [← Imaginary.map_map, he, hσ], ?_⟩
  obtain rfl | rfl := hx
  exacts [.inl rfl, .inr rfl]

omit [AddCommGroup 𝕄] [Module (ZMod 2) 𝕄] [Compat 𝕄] [BigMonster lang κ 𝕄] [RegularUncountable κ] in
theorem infinite_marked (ι : Std ↪ₑ[lang] 𝕄) : (marked 𝕄).Infinite := by
  refine infinite_of_injective_forall_mem (f := fun i : ℕ => ι (Finsupp.single (Sum.inl i) 1))
    (fun i j h => ?_) fun i => (map_mem_marked_iff ι).2 (mem_marked_std.2 ⟨i, rfl⟩)
  simpa using Finsupp.single_left_injective one_ne_zero (ι.injective h)

include κ

/-- If `y` and `y + γ` are images of `a` or `b` under automorphisms that fix `e`, then the same is
true for `y + γ'` for infinitely many marked elements `γ'`. -/
theorem exists_add_mem (ι : Std ↪ₑ[lang] 𝕄) {e : Imaginary lang 𝕄} {a b y γ : 𝕄}
    (ha : a ∉ span (ZMod 2) (marked 𝕄)) (hb : b ∉ span (ZMod 2) (marked 𝕄))
    (hea : e ∈ lang.aclEq {a}) (heb : e ∈ lang.aclEq {b}) (hy : y ∈ images e a b)
    (hγ : γ ∈ marked 𝕄) (hyγ : y + γ ∈ images e a b) (Δ : Finset 𝕄) :
    ∃ γ' ∈ marked 𝕄, γ' ∉ Δ ∧ y + γ' ∈ images e a b := by
  classical
  obtain ⟨_, _⟩ := nonempty_and_models ι
  have hy₀ : y ∉ span (ZMod 2) (marked 𝕄) := by
    obtain ⟨h, -, rfl | rfl⟩ := hy
    · exact fun h' => ha ((map_mem_span_marked_iff h.toElementaryEmbedding).1 h')
    · exact fun h' => hb ((map_mem_span_marked_iff h.toElementaryEmbedding).1 h')
  have hey : e ∈ lang.aclEq {y} := by
    obtain ⟨h, he, rfl | rfl⟩ := hy
    · simpa [he] using Imaginary.map_mem_aclEq hea h
    · simpa [he] using Imaginary.map_mem_aclEq heb h
  -- transpositions of `γ` with infinitely many other marked elements
  let g := ((infinite_marked ι).sdiff (insert γ Δ).finite_toSet).natEmbedding
  have hg (i : ℕ) : (g i : 𝕄) ∈ marked 𝕄 ∧ (g i : 𝕄) ≠ γ ∧ (g i : 𝕄) ∉ Δ := by
    have := (g i).2
    simpa [not_or] using this
  have hτ (i : ℕ) : ∃ σ : 𝕄 ≃[lang] 𝕄, σ.Fixes (span (ZMod 2) {y} : Set 𝕄) ∧
      (∀ x ∈ marked 𝕄, x ≠ γ → x ≠ g i → σ x = x) ∧ σ γ = g i ∧ σ (g i) = γ := by
    refine exists_exchange hγ (hg i).1 fun s hs h => ?_
    obtain ⟨c, hc⟩ := mem_span_singleton.1 h
    obtain rfl | rfl := eq_zero_or_eq_one c
    · rw [zero_smul] at hc
      rw [indep_marked 𝕄 s hs hc.symm]
      simp
    · rw [one_smul] at hc
      exact (hy₀ (hc ▸ sum_mem fun x hx => subset_span (hs hx))).elim
  choose τ hτy hτ₀ hτ₁ hτ₂ using hτ
  have hτy' (i : ℕ) : τ i y = y := hτy i y (mem_span_singleton_self y)
  -- two of them have the same effect on `e`
  have := (mem_aclEq_iff.1 hey).to_subtype
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite fun i : ℕ =>
    (⟨e.map (τ i), τ i, by rintro _ rfl; exact hτy' i, rfl⟩ :
      {e' | ∃ σ : 𝕄 ≃[lang] 𝕄, σ.Fixes {y} ∧ e.map σ = e'})
  have hij' : (g i : 𝕄) ≠ g j := fun h => hij (g.injective (Subtype.ext h))
  let σ := (τ j).symm.comp (τ i)
  have hσ : e.map σ = e := by
    rw [← Imaginary.map_map, show e.map (τ i) = e.map (τ j) from congrArg Subtype.val h,
      Imaginary.map_map]
    conv_rhs => rw [← e.map_refl]
    congr 1
    ext x
    simp
  refine ⟨g i, (hg i).1, (hg i).2.2, ?_⟩
  have hσy : σ (y + γ) = y + g i := by
    have h₁ : τ j (y + g i) = y + g i := by
      rw [show τ j (y + g i) = τ j y + τ j (g i) from map_add (τ j).toElementaryEmbedding _ _,
        hτy', hτ₀ j _ (hg i).1 (hg i).2.1 hij']
    have h₂ : τ i (y + γ) = y + g i := by
      rw [show τ i (y + γ) = τ i y + τ i γ from map_add (τ i).toElementaryEmbedding _ _,
        hτy', hτ₁]
    change (τ j).symm (τ i (y + γ)) = _
    rw [h₂]
    conv_lhs => rw [← h₁]
    exact (τ j).symm_apply_apply _
  rw [← hσy]
  exact apply_mem_images hyγ hσ

/-- Let `b = a + γ`. For every `n` there is an image of `a` or of `b` under an automorphism that
fixes `e` that is the sum of `a` and `n` different marked elements. -/
theorem exists_sum_mem (ι : Std ↪ₑ[lang] 𝕄) {e : Imaginary lang 𝕄} {a γ : 𝕄}
    (ha : a ∉ span (ZMod 2) (marked 𝕄)) (hγ : γ ∈ marked 𝕄) (hea : e ∈ lang.aclEq {a})
    (heb : e ∈ lang.aclEq {a + γ}) (n : ℕ) : ∃ (S : Finset 𝕄) (γ' : 𝕄), ↑S ⊆ marked 𝕄 ∧
      S.card = n ∧ γ' ∈ marked 𝕄 ∧ γ' ∉ S ∧ a + ∑ y ∈ S, y ∈ images e a (a + γ) ∧
        a + ∑ y ∈ S, y + γ' ∈ images e a (a + γ) := by
  classical
  have hb : a + γ ∉ span (ZMod 2) (marked 𝕄) := fun h => ha <| by
    have := add_mem h (subset_span hγ)
    rwa [add_assoc, ZModModule.add_self, add_zero] at this
  induction n with
  | zero =>
    refine ⟨∅, γ, by simp, rfl, hγ, by simp, ?_, ?_⟩
    · exact ⟨.refl lang 𝕄, e.map_refl, .inl (by simp)⟩
    · exact ⟨.refl lang 𝕄, e.map_refl, .inr (by simp)⟩
  | succ n ih =>
    obtain ⟨S, γ₁, hS, rfl, hγ₁, hγS, h₁, h₂⟩ := ih
    obtain ⟨γ₂, hγ₂, hγ₂S, h₃⟩ := exists_add_mem ι ha hb hea heb h₂ hγ₁
      (by rwa [add_assoc _ γ₁, ZModModule.add_self, add_zero]) (insert γ₁ S)
    have h₄ : ∑ y ∈ insert γ₁ S, y = ∑ y ∈ S, y + γ₁ := by
      rw [Finset.sum_insert hγS, add_comm]
    refine ⟨insert γ₁ S, γ₂, ?_, Finset.card_insert_of_notMem hγS, hγ₂, hγ₂S, ?_, ?_⟩
    · rw [Finset.coe_insert]
      exact insert_subset hγ₁ hS
    · rwa [h₄, ← add_assoc]
    · rwa [h₄, ← add_assoc a]

/-- For every `N` some automorphism that fixes `e` maps `a` to the sum of `a` and at least `N`
different marked elements. -/
theorem exists_isSum (ι : Std ↪ₑ[lang] 𝕄) {e : Imaginary lang 𝕄} {a γ : 𝕄}
    (ha : a ∉ span (ZMod 2) (marked 𝕄)) (hγ : γ ∈ marked 𝕄) (hea : e ∈ lang.aclEq {a})
    (heb : e ∈ lang.aclEq {a + γ}) (N : ℕ) :
    ∃ h : 𝕄 ≃[lang] 𝕄, e.map h = e ∧ ∃ m ≥ N, IsSum m (h a + a) := by
  classical
  obtain ⟨S, -, hS, hSN, -, -, ⟨h, he, h₁ | h₁⟩, -⟩ := exists_sum_mem ι ha hγ hea heb (N + 1)
  · refine ⟨h, he, N + 1, N.le_succ, isSum_iff.2 ⟨S, hS, hSN, ?_⟩⟩
    rw [h₁, add_right_comm, ZModModule.add_self, zero_add]
  · refine ⟨h, he, _, ?_, isSum_iff.2 ⟨S ∆ {h γ}, ?_, rfl, ?_⟩⟩
    · have h₂ : S ⊆ insert (h γ) (S ∆ {h γ}) := fun x hx => by
        by_cases hx' : x = h γ
        · simp [hx']
        · exact Finset.mem_insert_of_mem (Finset.mem_symmDiff.2 (.inl ⟨hx, by simpa using hx'⟩))
      have := (Finset.card_le_card h₂).trans (Finset.card_insert_le _ _)
      omega
    · intro x hx
      obtain hx | hx := Finset.mem_symmDiff.1 (Finset.mem_coe.1 hx)
      · exact hS hx.1
      · rw [Finset.mem_singleton.1 hx.1]
        exact (map_mem_marked_iff h.toElementaryEmbedding).2 hγ
    · have h₂ : h a + h γ = a + ∑ y ∈ S, y := by
        rw [← h₁]
        exact (map_add h.toElementaryEmbedding _ _).symm
      rw [← sum_add_sum, Finset.sum_singleton]
      have h₃ : h a = a + ∑ y ∈ S, y + h γ := by
        rw [← h₂, add_assoc, ZModModule.add_self, add_zero]
      rw [h₃, add_right_comm, add_right_comm a, ZModModule.add_self, zero_add]

/-- **The common algebraic elements of `a` and `a + γ`.** Let `a` be outside of the span of the
marked set, and let `γ` be a marked element. Then every imaginary element that is algebraic over `a`
and over `a + γ` is algebraic over the empty set. -/
theorem mem_aclEq_empty (ι : Std ↪ₑ[lang] 𝕄) {e : Imaginary lang 𝕄} {a γ : 𝕄}
    (ha : a ∉ span (ZMod 2) (marked 𝕄)) (hγ : γ ∈ marked 𝕄) (hea : e ∈ lang.aclEq {a})
    (heb : e ∈ lang.aclEq {a + γ}) : e ∈ lang.aclEq ∅ := by
  classical
  obtain ⟨_, _⟩ := nonempty_and_models ι
  -- by compactness there is an automorphism `ρ` over `e` such that `ρ(a) + a` is not in the span
  obtain ⟨ρ, hρ, hρa⟩ : ∃ ρ : 𝕄 ≃[lang] 𝕄, e.map ρ = e ∧ ∀ n, ¬ IsSum n (ρ a + a) := by
    let u : Fin 1 ⊕ Fin e.sort.arity → 𝕄 := Sum.elim (fun _ => a) e.rep
    obtain ⟨ε, hε⟩ := empty_definable_iff.1 e.sort.definable
    have hε' (x : Fin 1 ⊕ Fin e.sort.arity → 𝕄) :
        (ε.relabel (Sum.elim (Sum.inr ∘ Sum.inr) (Sum.inl ∘ Sum.inr)) :
          lang.Formula ((Fin 1 ⊕ Fin e.sort.arity) ⊕ (Fin 1 ⊕ Fin e.sort.arity))).Realize
            (Sum.elim x u) ↔ e.sort.rel e.rep (x ∘ Sum.inr) := by
      rw [Formula.realize_relabel, Sum.comp_elim]
      exact iff_of_eq (congrArg (Sum.elim e.rep (x ∘ Sum.inr) ∈ ·) hε.symm)
    have hsum (n : ℕ) : ∃ φ : lang.Formula ((Fin 1 ⊕ Fin e.sort.arity) ⊕
        (Fin 1 ⊕ Fin e.sort.arity)), ∀ x : Fin 1 ⊕ Fin e.sort.arity → 𝕄,
          φ.Realize (Sum.elim x u) ↔ ¬ IsSum n (x (Sum.inl 0) + a) := by
      obtain ⟨φ, hφ⟩ := (uniformlyDefinable_isSum n
        (addTerm (.var (Sum.inl (Sum.inl 0))) (.var (Sum.inr (Sum.inl 0))) :
          lang.Term ((Fin 1 ⊕ Fin e.sort.arity) ⊕ (Fin 1 ⊕ Fin e.sort.arity)))).not
      refine ⟨φ, fun x => (hφ (.of theory 𝕄) _).trans (not_congr (iff_of_eq (congrArg _ ?_)))⟩
      exact realize_addTerm (V := 𝕄) _ _ _
    choose φ hφ using hsum
    obtain ⟨x, hx⟩ := exists_forall_realize_of_finset (κ := κ) (d := u)
      (φ := (Sum.elim (fun θ : {θ : lang.Formula (Fin 1 ⊕ Fin e.sort.arity) // θ.Realize u} =>
        θ.1.relabel Sum.inl) (Sum.elim (fun _ : Unit =>
          ε.relabel (Sum.elim (Sum.inr ∘ Sum.inr) (Sum.inl ∘ Sum.inr))) φ))) (fun s => by
      obtain ⟨h, he, m, hm, hm'⟩ := exists_isSum ι ha hγ hea heb (s.toRight.toRight.sup id + 1)
      refine ⟨h ∘ u, fun i hi => ?_⟩
      match i with
      | .inl θ =>
        refine Formula.realize_relabel.2 ?_
        rw [Sum.elim_comp_inl]
        exact (h.toElementaryEmbedding.map_formula θ.1 u).2 θ.2
      | .inr (.inl _) =>
        refine (hε' _).2 ?_
        rw [← e.of_rep] at he
        exact e.sort.rel.symm (Imaginary.of_eq_of.1 he)
      | .inr (.inr n) =>
        refine (hφ n _).2 fun h' => ?_
        obtain ⟨t, ht, htn, ht'⟩ := isSum_iff.1 h'
        obtain ⟨t', ht₁, htm, ht₁'⟩ := isSum_iff.1 hm'
        have h₁ := (indep_marked 𝕄).sum_injective ht ht₁ (ht'.trans ht₁'.symm)
        have h₂ : n ≤ s.toRight.toRight.sup id :=
          Finset.le_sup (f := id) (Finset.mem_toRight.2 (Finset.mem_toRight.2 hi))
        subst h₁
        omega)
    have hxu : lang.SameType u x := .of_forall_imp fun θ hθ => by
      have := hx (.inl ⟨θ, hθ⟩)
      rw [Sum.elim_inl, Formula.realize_relabel, Sum.elim_comp_inl] at this
      exact this
    obtain ⟨ρ, hρ⟩ := (BigMonster.isMonster (L := lang) (𝕄 := 𝕄)).exists_equiv_of_sameType
      (SmallerThan.lift_mk_lt κ _) hxu
    refine ⟨ρ, ?_, fun n => ?_⟩
    · have h₁ : e.sort.rel e.rep (x ∘ Sum.inr) := (hε' x).1 (hx (.inr (.inl ())))
      rw [← show ρ ∘ e.rep = x ∘ Sum.inr from funext fun i => hρ (.inr i)] at h₁
      conv_lhs => rw [← e.of_rep]
      conv_rhs => rw [← e.of_rep]
      exact Imaginary.of_eq_of.2 (e.sort.rel.symm h₁)
    · rw [show ρ a = x (Sum.inl 0) from hρ (.inl 0)]
      exact (hφ n x).1 (hx (.inr (.inr n)))
  have h₁ : ρ a ∉ span (ZMod 2) (marked 𝕄) := fun h =>
    ha ((map_mem_span_marked_iff ρ.toElementaryEmbedding).1 h)
  have h₂ : ρ a ∉ span (ZMod 2) ({a} ∪ marked 𝕄) := by
    rw [span_union, Submodule.mem_sup]
    rintro ⟨u, hu, m, hm, h⟩
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hu
    obtain rfl | rfl := eq_zero_or_eq_one c
    · rw [zero_smul, zero_add] at h
      exact h₁ (h ▸ hm)
    · obtain ⟨n, hn⟩ := mem_span_marked_iff.1 hm
      refine hρa n ?_
      rw [← h, one_smul, add_right_comm, ZModModule.add_self, zero_add]
      exact hn
  have h₃ : e ∈ lang.aclEq {ρ a} := by
    simpa [hρ] using Imaginary.map_mem_aclEq hea ρ
  exact mem_aclEq_of_forkIndep (forkIndep_of_notMem ι h₂) (by rwa [empty_union])
    (by rwa [empty_union])

omit κ in
/-- The generic type does not have algebraic forking. -/
theorem not_hasAlgebraicForking_genericType : ¬ genericType.HasAlgebraicForking := by
  intro h
  obtain ⟨𝕄, _, ι, κ, _, _, _, _⟩ := exists_elementaryEmbedding_bigMonster.{0, 0, 0, 0}
    (L := lang) Std (∅ : Set Std) (Fin 1)
  obtain ⟨_, _⟩ := nonempty_and_models ι
  obtain ⟨_, _, _⟩ := exists_compat 𝕄
  obtain ⟨g, hg, -⟩ := exists_seq ι
  obtain ⟨γ, hγ⟩ := (infinite_marked ι).nonempty
  refine h 𝕄 ι (fun _ => g 0) {g 0 + γ} ((realizes_genericType_iff ι).2 (hg 0)) ?_ ?_
  · rw [image_empty, empty_union, typeForks_iff ι (hg 0)]
    have := add_mem (subset_span (R := ZMod 2) (s := {g 0 + γ} ∪ marked 𝕄) (.inl rfl))
      (subset_span (.inr hγ))
    rwa [add_assoc, ZModModule.add_self, add_zero] at this
  · rw [image_empty, empty_union, empty_union, range_const]
    exact Subset.antisymm (fun e he => mem_aclEq_empty ι (hg 0) hγ he.1 he.2)
      (subset_inter (aclEq_mono (empty_subset _)) (aclEq_mono (empty_subset _)))

end P0112.Space
