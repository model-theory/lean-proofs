module

public import Formalized.P0027.Definable
public import Formalized.P0027.Step
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# P0027: a family of sets without minimal ultrafilters

The question of P0027 is whether every uncountable model of Peano arithmetic has a minimal cofinal
extension. The paper answers it with a counterexample. For this it uses a theorem of S. Shelah,
which it cites as Fact 2.3: there are models whose standard system is an arithmetically closed
family of sets on which there is no minimal ultrafilter. This file completes a proof of what the
paper needs of this theorem. The question is answered in `Formalized.P0027`.

## The theorem

* `P0027.exists_arithClosed`: every countable family `C` of sets of natural numbers is contained in
  an arithmetically closed family `S` of cardinality at most `ℵ₁` that is different from the family
  of all sets, such that there is no minimal ultrafilter on `S`.
* `P0027.exists_arithClosed_strong`: a stronger form. The family `S` has cardinality exactly `ℵ₁`,
  and there is no Q-point and no rapid ultrafilter on `S` either.
* `P0027.exists_arithClosed_notMem`: moreover, one can keep any given set `r` out of `S`, if `r` is
  not definable in the standard model from finitely many members of `C`.

The notions are defined and explained in `Formalized.P0027.Defs`. The theorem is about families of
sets, whereas Fact 2.3 is about models. It says, for example, that every countable nonstandard model
`K` of Peano arithmetic has an elementary extension of cardinality `ℵ₁` whose standard system is a
family of this kind. This statement about models is not proved here. The paper uses only that there
is an arithmetically closed family `S ≠ 𝒫(ℕ)` of cardinality at most `ℵ₁` that contains the standard
system of `K`, such that there is no minimal ultrafilter on `S`. This is `P0027.exists_arithClosed`
for the standard system of `K`, which is countable.

## The proof

The proof is elementary. It uses only countable families of sets and Fodor's lemma.

The family `S` is the union of a chain of countable arithmetically closed families. For every
countable ordinal `a` there are two of them, `T a ⊆ N a`. The first one, `T 0`, consists of all sets
that are definable from members of `C`. In general, `T a` is the union of `T 0` and of all families
`N c` with `c < a`. We get `N a` from `T a` by adding an infinite set `b a`. We say that a set `A`
is *sparse along* an infinite set `e` if there is a number `j` such that, for any two consecutive
elements `p < q` of `e`, the set `A` has at most `(p + 2) ^ j` elements `v` with `p ≤ v < q`. If `U`
is a Q-point or a rapid ultrafilter on `S`, then for every `a` it contains a set that is sparse
along `b a` (`P0027.IsQPointOn.exists_isSparse`, `P0027.IsRapidOn.exists_isSparse`). The step from
`T a` to `N a` is constructed such that these sets are under control (`P0027.IsStep`):

1. If a set in `N a` is sparse along an infinite set `e ∈ T a` with `0 ∈ e`, then it is contained in
   a set in `T a` that is also sparse along `e`.
2. If a set in `N a` is sparse along `b a`, then it is the value `F(x)` of a function `F` that
   belongs to `T a`, at a point `x` that belongs to `N a`, but not to `T a`. Moreover, the set
   `F(y) ∩ F(z)` is finite for all `y ≠ z`. Here `x`, `y` and `z` are branches of a tree on `ℕ`, and
   `F` is a *name*, see `Formalized.P0027.Names`.

Suppose that `U` is an ultrafilter on `S` that contains, for every `a`, a set that is sparse along
`b a`. By (1) and induction there is such a set `A a ∈ U` that belongs to `N a`
(`P0027.IsTower.exists_isSparse`). By (2), `A a` is the value of a name `F a` that belongs to `T a`,
at a branch `x a`. By Fodor's lemma, `F a` is one and the same name `F` for uncountably many `a`. If
`a < a'` are two such ordinals, then `x a ∈ N a ⊆ T a'`, but `x a' ∉ T a'`. So `x a ≠ x a'`, and `U`
contains the finite set `F(x a) ∩ F(x a')`. This is a contradiction
(`P0027.IsTower.false_of_isSparse`).

The construction of the step is the main part of the proof.

* `Formalized.P0027.Names`: names, their values, and tree maps.
* `Formalized.P0027.Sequence`: the branches that are determined by a sequence of tree maps.
* `Formalized.P0027.OneBranch`: the combinatorial part of the step. The new branch is constructed by
  countably many choices, and each of them carries out one task.
* `Formalized.P0027.Calculus`, `Formalized.P0027.TreeMaps`: rules that show that names and tree maps
  belong to a given arithmetically closed family; the separation lemma, which gives (2).
* `Formalized.P0027.Decide`: the normal form lemma, which is used to show that the new family is
  arithmetically closed.
* `Formalized.P0027.Cover`: the covering lemma, which gives (1).
* `Formalized.P0027.Step`: the step.
* `Formalized.P0027.Definable`: arithmetically closed families in terms of closure properties
  instead of formulas.
* `Formalized.P0027.Examples`: some facts that show that the definitions are the right ones.

## References

* A. Enayat, *A standard model of Peano arithmetic with no conservative elementary extension*, Ann.
  Pure Appl. Logic 156 (2008), 308–318. The theorem answers Question III in this paper.
* S. Shelah, *Models of PA: standard systems without minimal ultrafilters*, Sarajevo J. Math. 14
  (2018), 3–11, arXiv:0901.1499.
* R. Laver, *On the consistency of Borel's conjecture*, Acta Math. 137 (1976), 151–169, and A. W.
  Miller, *There are no Q-points in Laver's model for the Borel conjecture*, Proc. Amer. Math. Soc.
  78 (1980), 103–106. The two facts (1) and (2) on sparse sets have their origin in these papers.
-/

@[expose] public section

open Set Cardinal

namespace P0027

/-! ### Q-points and rapid ultrafilters contain sparse sets -/

section

variable {S U : Set (Set ℕ)} [PrimrecClosed S] {b : Set ℕ}

/-- A Q-point on `S` contains a set that is sparse along any given infinite set `b ∈ S` with
`0 ∈ b`. Indeed, let `h v` be the number of the interval of `b` to which `v` belongs. This function
takes every value only finitely often, and if it is one-to-one on `A`, then `A` has at most one
element in each interval. -/
theorem IsQPointOn.exists_isSparse (hU : IsQPointOn S U) (hb : b ∈ S) (hinf : b.Infinite)
    (h0 : 0 ∈ b) : ∃ A ∈ U, IsSparse b A := by
  obtain ⟨E, hES, hE0, hE, rfl⟩ := exists_enum hb hinf h0
  let h : ℕ → ℕ := fun v => sInf {n | v < E (n + 1)}
  have hh : InF S h := InF.least (C := fun v n => v < E (n + 1)) (by belongs)
  have hlt (v : ℕ) : v < E (h v + 1) := Nat.sInf_mem (s := {n | v < E (n + 1)})
    ⟨v, v.lt_succ_self.trans_le hE.le_apply⟩
  have heq {n v : ℕ} (h1 : E n ≤ v) (h2 : v < E (n + 1)) : h v = n := by
    refine le_antisymm (Nat.sInf_le h2) ?_
    have := hE.lt_iff_lt.1 (h1.trans_lt (hlt v))
    omega
  obtain ⟨A, hA, hinj⟩ := hU.qpoint h (inF_iff_graph_mem.1 hh) fun k =>
    (finite_lt_nat (E (k + 1))).subset fun v (hv : h v = k) => hv ▸ hlt v
  refine ⟨A, hA, 0, (isSparseWith_range hE).2 fun n => ?_⟩
  rw [pow_zero, Nat.cast_one, encard_le_one_iff_subsingleton]
  exact fun v ⟨hvA, h1, h2⟩ w ⟨hwA, h3, h4⟩ => hinj hvA hwA ((heq h1 h2).trans (heq h3 h4).symm)

/-- A rapid ultrafilter on `S` contains a set that is sparse along any given infinite set `b ∈ S`
with `0 ∈ b`: take the function `f` for which `f n` is the element of `b` with the number
`n + 1`. -/
theorem IsRapidOn.exists_isSparse (hU : IsRapidOn S U) (hb : b ∈ S) (hinf : b.Infinite)
    (h0 : 0 ∈ b) : ∃ A ∈ U, IsSparse b A := by
  obtain ⟨E, hES, hE0, hE, rfl⟩ := exists_enum hb hinf h0
  obtain ⟨A, hA, hAn⟩ := hU.rapid (fun n => E (n + 1)) (inF_iff_graph_mem.1 (by belongs))
  refine ⟨A, hA, 1, (isSparseWith_range hE).2 fun n => ?_⟩
  refine (encard_le_encard fun v hv => ?_).trans ((hAn n).trans ?_)
  · exact ⟨hv.1, hv.2.2⟩
  · rw [pow_one]
    exact_mod_cast (hE.le_apply (x := n)).trans (Nat.le_add_right _ 2)

end

/-! ### The chain -/

/-- The union of a chain of arithmetically closed families is arithmetically closed. -/
theorem primrecClosed_sUnion {𝒞 : Set (Set (Set ℕ))} (hne : 𝒞.Nonempty)
    (hcl : ∀ X ∈ 𝒞, PrimrecClosed X) (hch : ∀ X ∈ 𝒞, ∀ Y ∈ 𝒞, X ⊆ Y ∨ Y ⊆ X) :
    PrimrecClosed (⋃₀ 𝒞) where
  prim := fun A hA => by obtain ⟨X, hX⟩ := hne; exact ⟨X, hX, (hcl X hX).prim A hA⟩
  compl := fun A ⟨X, hX, hA⟩ => ⟨X, hX, (hcl X hX).compl A hA⟩
  inter := fun A ⟨X, hX, hA⟩ B ⟨Y, hY, hB⟩ => by
    rcases hch X hX Y hY with h | h
    · exact ⟨Y, hY, (hcl Y hY).inter A (h hA) B hB⟩
    · exact ⟨X, hX, (hcl X hX).inter A hA B (h hB)⟩
  image := fun V hV A ⟨X, hX, hA⟩ => ⟨X, hX, (hcl X hX).image V hV A hA⟩

/-- The chain in the proof of Shelah's theorem. Let `α` be a well-order. For every `a : α` there are
two countable arithmetically closed families: `T a` is the union of the first family `R₀` and of all
families `N c` with `c < a`, and `N a` arises from `T a` by adding the branch `b a`. The set `r`
does not belong to any of these families. -/
structure IsTower {α : Type} [LinearOrder α] (R₀ : Set (Set ℕ)) (r : Set ℕ)
    (T N : α → Set (Set ℕ)) (b : α → Set ℕ) : Prop where
  eq_union : ∀ a, T a = R₀ ∪ ⋃ c, ⋃ _ : c < a, N c
  primrecClosed_left : ∀ a, PrimrecClosed (T a)
  primrecClosed : ∀ a, PrimrecClosed (N a)
  countable : ∀ a, (N a).Countable
  notMem : ∀ a, r ∉ N a
  isStep : ∀ a, IsStep (T a) (b a) (N a)

/-- There is a chain of this kind along every well-order whose initial segments are countable. It is
constructed by recursion, with `P0027.exists_step`. -/
theorem exists_tower {α : Type} [LinearOrder α] [WellFoundedLT α]
    (hα : ∀ a : α, (Iio a).Countable) {R₀ : Set (Set ℕ)} [hR₀ : PrimrecClosed R₀]
    (h₀ : R₀.Countable) {r : Set ℕ} (hr : r ∉ R₀) :
    ∃ (T N : α → Set (Set ℕ)) (b : α → Set ℕ), IsTower R₀ r T N b := by
  classical
  let Good (R : Set (Set ℕ)) : Prop := PrimrecClosed R ∧ R.Countable ∧ r ∉ R
  have hstep : ∀ R, ∃ q : Set ℕ × Set (Set ℕ), Good R → Good q.2 ∧ IsStep R q.1 q.2 := by
    intro R
    by_cases h : Good R
    · obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨b, R', g1, g2, g3, g4⟩ := exists_step h2 h3
      exact ⟨(b, R'), fun _ => ⟨⟨g1, g2, g3⟩, g4⟩⟩
    · exact ⟨(∅, R), fun h' => absurd h' h⟩
  choose next hnext using hstep
  let T : α → Set (Set ℕ) :=
    wellFounded_lt.fix fun a ih => R₀ ∪ ⋃ c, ⋃ h : c < a, (next (ih c h)).2
  have hT (a : α) : T a = R₀ ∪ ⋃ c, ⋃ _ : c < a, (next (T c)).2 := wellFounded_lt.fix_eq _ a
  have hT₀ (a : α) : R₀ ⊆ T a := by rw [hT]; exact subset_union_left
  have hTlt {a c : α} (h : c < a) : (next (T c)).2 ⊆ T a := by
    rw [hT a]
    exact fun A hA => .inr (mem_iUnion₂.2 ⟨c, h, hA⟩)
  have hgood (a : α) : Good (T a) := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
    have hsub (c : α) (hc : c < a) : T c ⊆ (next (T c)).2 := (hnext _ (ih c hc)).2.subset
    refine ⟨?_, ?_, ?_⟩
    · have h𝒞 : T a = ⋃₀ insert R₀ ((fun c => (next (T c)).2) '' Iio a) := by
        rw [hT]; ext A; simp
      rw [h𝒞]
      refine primrecClosed_sUnion ⟨_, mem_insert _ _⟩ ?_ ?_
      · rintro X (rfl | ⟨c, hc, rfl⟩)
        exacts [hR₀, (hnext _ (ih c hc)).1.1]
      · rintro X (rfl | ⟨c, hc, rfl⟩) Y (rfl | ⟨c', hc', rfl⟩)
        · exact .inl subset_rfl
        · exact .inl ((hT₀ c').trans (hsub c' hc'))
        · exact .inr ((hT₀ c).trans (hsub c hc))
        · rcases lt_trichotomy c c' with h | rfl | h
          · exact .inl ((hTlt h).trans (hsub c' hc'))
          · exact .inl subset_rfl
          · exact .inr ((hTlt h).trans (hsub c hc))
    · rw [hT]
      exact h₀.union ((hα a).biUnion fun c hc => (hnext _ (ih c hc)).1.2.1)
    · intro hra
      rw [hT] at hra
      rcases hra with h | h
      · exact hr h
      · obtain ⟨c, hc, h⟩ := mem_iUnion₂.1 h
        exact (hnext _ (ih c hc)).1.2.2 h
  exact ⟨T, fun a => (next (T a)).2, fun a => (next (T a)).1, hT, fun a => (hgood a).1,
    fun a => (hnext _ (hgood a)).1.1, fun a => (hnext _ (hgood a)).1.2.1,
    fun a => (hnext _ (hgood a)).1.2.2, fun a => (hnext _ (hgood a)).2⟩

namespace IsTower

variable {α : Type} [LinearOrder α] {R₀ : Set (Set ℕ)} {r : Set ℕ} {T N : α → Set (Set ℕ)}
  {b : α → Set ℕ}

/-- The first family is contained in all families of the chain. -/
theorem subset_left (H : IsTower R₀ r T N b) (a : α) : R₀ ⊆ T a := by
  rw [H.eq_union]; exact subset_union_left

theorem subset_of_lt (H : IsTower R₀ r T N b) {a c : α} (h : c < a) : N c ⊆ T a := by
  rw [H.eq_union a]
  exact fun A hA => .inr (mem_iUnion₂.2 ⟨c, h, hA⟩)

theorem monotone (H : IsTower R₀ r T N b) : Monotone N := by
  intro a a' h
  rcases h.eq_or_lt with rfl | h
  exacts [subset_rfl, (H.subset_of_lt h).trans (H.isStep a').subset]

theorem mem_cases (H : IsTower R₀ r T N b) {a : α} {A : Set ℕ} (hA : A ∈ T a) :
    A ∈ R₀ ∨ ∃ c < a, A ∈ N c := by
  rw [H.eq_union] at hA
  exact hA.imp id fun h => by simpa using h

/-- The union of the chain is arithmetically closed. -/
theorem primrecClosed_iUnion [Nonempty α] (H : IsTower R₀ r T N b) :
    PrimrecClosed (⋃ a, N a) := by
  rw [← sUnion_range]
  refine primrecClosed_sUnion (range_nonempty N) (by rintro _ ⟨a, rfl⟩; exact H.primrecClosed a) ?_
  rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
  exact (le_total a a').imp (fun h => H.monotone h) fun h => H.monotone h

/-- If `α` has cardinality `ℵ₁`, then so does the union of the chain: the branches `b a` are
different from each other. -/
theorem mk_iUnion (H : IsTower R₀ r T N b) (hα : #α = ℵ₁) : #(⋃ a, N a) = ℵ₁ := by
  refine le_antisymm ?_ ?_
  · refine (mk_iUnion_le _).trans ?_
    rw [hα]
    refine (mul_le_mul_right (ciSup_le' fun a =>
      le_aleph0_iff_set_countable.2 (H.countable a)) _).trans ?_
    rw [aleph_mul_aleph0]
  · have key {a a' : α} (h : a < a') : b a ≠ b a' := fun he =>
      (H.isStep a').notMem (he ▸ H.subset_of_lt h (H.isStep a).mem)
    have hinj : Function.Injective b := by
      intro a a' he
      rcases lt_trichotomy a a' with h | h | h
      exacts [absurd he (key h), h, absurd he.symm (key h)]
    rw [← hα]
    exact mk_le_of_injective
      (f := fun a => (⟨b a, mem_iUnion.2 ⟨a, (H.isStep a).mem⟩⟩ : ⋃ a, N a)) fun a a' h =>
        hinj (congrArg Subtype.val h)

/-! ### There is no Q-point and no rapid ultrafilter on the union -/

variable [WellFoundedLT α] {U : Set (Set ℕ)}

/-- **Step 1.** Let `U` be an ultrafilter on the union of the chain. If it contains a set that is
sparse along `b a`, then it contains such a set that belongs to `N a`. For the proof, take the first
index `c` such that `N c` contains such a set in `U`. If `c > a`, then this set is contained in a
set in `T c` that is also sparse along `b a`, and so `c` was not the first index. -/
theorem exists_isSparse (H : IsTower R₀ r T N b) (hU : IsUltrafilterOn (⋃ a, N a) U) {a : α}
    (h : ∃ A ∈ U, IsSparse (b a) A) : ∃ A ∈ U, A ∈ N a ∧ IsSparse (b a) A := by
  obtain ⟨A, hA, hAs⟩ := h
  obtain ⟨c, hAc⟩ := mem_iUnion.1 (hU.subset hA)
  induction c using WellFoundedLT.induction generalizing A with
  | ind c ih =>
  rcases le_or_gt c a with h | h
  · exact ⟨A, hA, H.monotone h hAc, hAs⟩
  · have hb := (H.isStep a).isBranch
    obtain ⟨B, hB, hBs, hAB⟩ := (H.isStep c).cover A hAc (b a)
      (H.subset_of_lt h (H.isStep a).mem) hb.inf hb.zero hAs
    have hBU : B ∈ U := hU.superset A hA B (mem_iUnion.2 ⟨c, (H.isStep c).subset hB⟩) hAB
    rcases H.mem_cases hB with h' | ⟨d, hd, h'⟩
    · exact ih a h B hBU hBs ((H.isStep a).subset (H.subset_left a h'))
    · exact ih d hd B hBU hBs h'

/-- **Step 2.** Suppose that `α` has the order type `ω₁`. Then there is no ultrafilter on the union
of the chain that contains, for every `a`, a set that is sparse along `b a`. The proof uses Fodor's
lemma. -/
theorem false_of_isSparse [IsRegularCardinalOrder α] (hα : #α = ℵ₁) (H : IsTower R₀ r T N b)
    (hU : IsUltrafilterOn (⋃ a, N a) U) (h : ∀ a, ∃ A ∈ U, IsSparse (b a) A) : False := by
  classical
  have hcof : Order.cof α ≠ ℵ₀ := by
    rw [Order.cof_eq_cardinalMk, hα]; exact aleph0_lt_aleph_one.ne'
  have hne : Nonempty α := by
    rw [← mk_ne_zero_iff, hα]; exact aleph_pos 1 |>.ne'
  have hNoMax : NoMaxOrder α := by
    refine (noTopOrder_iff_noMaxOrder α).1 (Order.one_lt_cof_iff.1 ?_)
    rw [Order.cof_eq_cardinalMk, hα]; exact one_lt_aleph0.trans aleph0_lt_aleph_one
  -- the sets in `U` are values of names at new branches
  choose A hAU hAN hAs using fun a => H.exists_isSparse hU (h a)
  choose F hF x hx hxB hxT hAF hfin using fun a => (H.isStep a).separate (A a) (hAN a) (hAs a)
  -- a name in `T a` is coded by a set in `T a`
  let code (F : ℕ → Set ℕ) : Set ℕ := {n | n.unpair.2 ∈ F n.unpair.1}
  have hcode : Function.Injective code := fun F F' h => funext fun m => Set.ext fun v => by
    simpa [code] using congrArg (Nat.pair m v ∈ ·) h
  have hc (a : α) : code (F a) ∈ T a := by
    have := H.primrecClosed_left a
    exact in_mem.1 (In.comp (hF a).2 (f := Nat.unpair) Primrec.unpair)
  -- so for `a > a₀` it belongs to `N c` for some `c < a`
  obtain ⟨a₀⟩ := hne
  have hreg : ∀ a, ∃ c, a ∈ Ioi a₀ → c < a ∧ code (F a) ∈ N c := fun a => by
    by_cases ha : a ∈ Ioi a₀
    · rcases H.mem_cases (hc a) with h | ⟨c, hca, h⟩
      · exact ⟨a₀, fun _ => ⟨ha, (H.isStep a₀).subset (H.subset_left a₀ h)⟩⟩
      · exact ⟨c, fun _ => ⟨hca, h⟩⟩
    · exact ⟨a, fun h => absurd h ha⟩
  choose f hf using hreg
  have : Nonempty α := ⟨a₀⟩
  have hstat : IsStationary (Ioi a₀) := (isClub_Ioi a₀).isStationary hcof
  obtain ⟨c, hc'⟩ := exists_isStationary_preimage_singleton hcof hstat fun a ha => (hf a ha).1
  -- one name for a stationary set of indices
  have hcov : Ioi a₀ ∩ f ⁻¹' {c} ⊆ ⋃ G : N c, {a | code (F a) = G} := fun a ha =>
    mem_iUnion.2 ⟨⟨code (F a), by
      have := (hf a ha.1).2
      rwa [show f a = c from ha.2] at this⟩, rfl⟩
  have : Countable (N c) := (H.countable c).to_subtype
  obtain ⟨G, hG⟩ := (isStationary_iUnion_iff_of_countable hcof).1 (hc'.mono hcov)
  obtain ⟨a, ha⟩ := hG.nonempty
  obtain ⟨a₁, haa₁⟩ := exists_gt a
  obtain ⟨a', ha', haa'⟩ := hG.isCofinal a₁
  have hlt : a < a' := haa₁.trans_le haa'
  have hFF : F a = F a' := hcode ((show code (F a) = G from ha).trans
    (show code (F a') = G from ha').symm)
  have hne' : x a ≠ x a' := fun h => hxT a' (h ▸ H.subset_of_lt hlt (hx a))
  refine hU.infinite _ (hU.inter _ (hAU a) _ (hAU a')) ?_
  rw [hAF a, hAF a', ← hFF]
  exact hfin a _ _ (hxB a) (hxB a') hne'

end IsTower

/-! ### The theorem -/

/-- The heart of the theorem. Let `R₀` be a countable arithmetically closed family, and let `r` be a
set that does not belong to `R₀`. Then there is an arithmetically closed family `S` of cardinality
`ℵ₁` that contains `R₀`, but not `r`, and that has the following property: for every ultrafilter `U`
on `S` without finite sets there is an infinite set `b ∈ S` with `0 ∈ b` such that no set in `U` is
sparse along `b`. -/
theorem exists_family {R₀ : Set (Set ℕ)} [PrimrecClosed R₀] (h₀ : R₀.Countable) {r : Set ℕ}
    (hr : r ∉ R₀) : ∃ S, R₀ ⊆ S ∧ r ∉ S ∧ PrimrecClosed S ∧ #S = ℵ₁ ∧
      ∀ U, IsUltrafilterOn S U → ∃ b ∈ S, b.Infinite ∧ 0 ∈ b ∧ ∀ A ∈ U, ¬ IsSparse b A := by
  let α : Type := (ℵ₁ : Cardinal.{0}).ord.ToType
  have : IsRegularCardinalOrder α := isRegular_aleph_one.isRegularCardinalOrder_toType
  have hα : #α = ℵ₁ := by simp [α]
  have hne : Nonempty α := by
    rw [← mk_ne_zero_iff, hα]; exact aleph_pos 1 |>.ne'
  have hIio (a : α) : (Iio a).Countable := by
    have h := (mk_Iio_lt a (by simp)).trans_eq hα
    rwa [← le_aleph0_iff_set_countable, ← Order.lt_succ_iff, succ_aleph0]
  obtain ⟨T, N, b, H⟩ := exists_tower hIio h₀ hr
  have a₀ : α := Classical.arbitrary α
  refine ⟨⋃ a, N a, ?_, ?_, H.primrecClosed_iUnion, H.mk_iUnion hα, fun U hU => ?_⟩
  · exact fun A hA => mem_iUnion.2 ⟨a₀, (H.isStep a₀).subset (H.subset_left a₀ hA)⟩
  · intro h
    obtain ⟨a, ha⟩ := mem_iUnion.1 h
    exact H.notMem a ha
  · by_contra! h
    refine H.false_of_isSparse hα hU fun a => ?_
    have hb := (H.isStep a).isBranch
    exact h (b a) (mem_iUnion.2 ⟨a, (H.isStep a).mem⟩) hb.inf hb.zero

/-- **Shelah's theorem** for families of sets, in a stronger form. Let `C` be a countable family of
sets of natural numbers, and let `r` be a set that is not definable in the standard model from
finitely many members of `C`. Then there is an arithmetically closed family `S` of cardinality `ℵ₁`
that contains `C`, but not `r`, such that there is no rapid ultrafilter, no Q-point and no minimal
ultrafilter on `S`. -/
theorem exists_arithClosed_notMem {C : Set (Set ℕ)} (hC : C.Countable) {r : Set ℕ}
    (hr : r ∉ arithClosure C) :
    ∃ S : Set (Set ℕ), C ⊆ S ∧ r ∉ S ∧ ArithClosed S ∧ #S = ℵ₁ ∧ (∀ U, ¬ IsRapidOn S U) ∧
      (∀ U, ¬ IsQPointOn S U) ∧ ∀ U, ¬ IsMinimalOn S U := by
  obtain ⟨S, h1, h2, h3, h4, h5⟩ := exists_family (countable_arithClosure hC) hr
  have hq : ∀ U, ¬ IsQPointOn S U := fun U hU => by
    obtain ⟨b, hb, hinf, h0, h⟩ := h5 U hU.toIsUltrafilterOn
    obtain ⟨A, hA, hAs⟩ := hU.exists_isSparse hb hinf h0
    exact h A hA hAs
  have hrap : ∀ U, ¬ IsRapidOn S U := fun U hU => by
    obtain ⟨b, hb, hinf, h0, h⟩ := h5 U hU.toIsUltrafilterOn
    obtain ⟨A, hA, hAs⟩ := hU.exists_isSparse hb hinf h0
    exact h A hA hAs
  exact ⟨S, (subset_arithClosure C).trans h1, h2, h3.arithClosed, h4, hrap, hq,
    fun U hU => hq U hU.isQPointOn⟩

/-- **Shelah's theorem** for families of sets, in a stronger form. Every countable family of sets of
natural numbers is contained in an arithmetically closed family of cardinality `ℵ₁`, different from
the family of all sets, on which there is no rapid ultrafilter, no Q-point and no minimal
ultrafilter. -/
theorem exists_arithClosed_strong (C : Set (Set ℕ)) (hC : C.Countable) :
    ∃ S : Set (Set ℕ), C ⊆ S ∧ ArithClosed S ∧ #S = ℵ₁ ∧ S ≠ Set.univ ∧ (∀ U, ¬ IsRapidOn S U) ∧
      (∀ U, ¬ IsQPointOn S U) ∧ ∀ U, ¬ IsMinimalOn S U := by
  obtain ⟨r, hr⟩ : ∃ r, r ∉ arithClosure C := by
    by_contra! h
    have h' : (Set.univ : Set (Set ℕ)).Countable :=
      (countable_arithClosure hC).mono fun A _ => h A
    have : Countable (Set ℕ) := countable_univ_iff.1 h'
    obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
    exact Function.cantor_surjective f hf
  obtain ⟨S, h1, h2, h3, h4, h5, h6, h7⟩ := exists_arithClosed_notMem hC hr
  exact ⟨S, h1, h3, h4, fun h => h2 (h ▸ mem_univ r), h5, h6, h7⟩

/-- **Shelah's theorem**, in the form in which it is needed for the question of P0027. Every
countable family of sets of natural numbers is contained in an arithmetically closed family of
cardinality at most `ℵ₁`, different from the family of all sets, on which there is no minimal
ultrafilter. -/
theorem exists_arithClosed (C : Set (Set ℕ)) (hC : C.Countable) :
    ∃ S : Set (Set ℕ), C ⊆ S ∧ ArithClosed S ∧ #S ≤ ℵ₁ ∧ S ≠ Set.univ ∧
      ∀ U, ¬ IsMinimalOn S U := by
  obtain ⟨S, h1, h2, h3, h4, -, -, h6⟩ := exists_arithClosed_strong C hC
  exact ⟨S, h1, h2, h3.le, h4, h6⟩

end P0027
