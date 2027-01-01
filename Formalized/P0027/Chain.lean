module

public import Formalized.P0027.Fill
public import Formalized.P0027.Stationary
public import Formalized.P0027.Table

/-!
# P0027: the chain of models

This file contains the construction of Section 7 of the paper. Let `K₀` be a countable nonstandard
submodel of the large model. Along a well-order of type `ω₁` we construct countable submodels `T a`
and `N a`. The submodel `T a` is the union of `K₀` and of all `N b` with `b < a`. In the paper, this
is the model `K_α`. The submodel `N a` arises from `T a` in one step (`P0027.exists_next`): first we
add an element `c a` that fills the standard cut of `T a`, and then, for limit indices `a`, a table.
The union `M` of all these submodels has the properties of Proposition 3.6 (`P0027.exists_model`).

In the paper, the tables for a given number of positions are added at the indices in a stationary
set, and there are `ℵ₁` disjoint stationary sets. Here the number of positions depends on a function
from the indices to the natural numbers, see `P0027.exists_stationary_fun`.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinal

namespace P0027

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {K N : Submodel V}

/-! ### Submodels -/

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
/-- The union of a directed family of submodels is a submodel. -/
theorem exists_iUnion {𝒞 : Set (Submodel V)} (hne : 𝒞.Nonempty) (hdir : DirectedOn (· ≤ ·) 𝒞) :
    ∃ L : Submodel V, ∀ x, x ∈ L ↔ ∃ K ∈ 𝒞, x ∈ K := by
  have key (n : ℕ) (v : Fin n → V) (hv : ∀ i, ∃ K ∈ 𝒞, v i ∈ K) : ∃ K ∈ 𝒞, ∀ i, v i ∈ K := by
    induction n with
    | zero =>
      obtain ⟨K, hK⟩ := hne
      exact ⟨K, hK, fun i ↦ i.elim0⟩
    | succ n ih =>
      obtain ⟨K₁, hK₁, h₁⟩ := ih (fun i ↦ v i.succ) fun i ↦ hv i.succ
      obtain ⟨K₂, hK₂, h₂⟩ := hv 0
      obtain ⟨K, hK, h₃, h₄⟩ := hdir K₁ hK₁ K₂ hK₂
      refine ⟨K, hK, fun i ↦ ?_⟩
      cases i using Fin.cases with
      | zero => exact h₄ h₂
      | succ i => exact h₃ (h₁ i)
  refine ⟨⟨{x | ∃ K ∈ 𝒞, x ∈ K}, fun {n} f hf v hv ↦ ?_⟩, fun x ↦ Iff.rfl⟩
  obtain ⟨K, hK, h⟩ := key n v hv
  exact ⟨K, hK, K.closed hf h⟩

/-- Lemma 2.1 (ii): if `N` has no new elements below a nonstandard element `c` of `K`, then `N` and
`K` have the same standard system. -/
theorem standardSystem_subset {c : V} (hc : c ∈ K) (hcn : IsNonstandardElement c)
    (h : ∀ y ∈ N, y < c → y ∈ K) (hKN : K ≤ N) : N.standardSystem ⊆ K.standardSystem := by
  rintro _ ⟨B, hB, rfl⟩
  obtain ⟨d, hd, hdn, h₁⟩ := exists_nonstandard_mem (H := K) (P := fun d ↦ pw 2 d < c)
    (by show_over) (fun n ↦ by
      have h₂ : pw (2 : V) n = ((2 ^ n : ℕ) : V) := by rw [← pw_natCast]; push_cast; rfl
      rw [h₂]
      exact hcn _) ⟨c, hc, hcn⟩
  obtain ⟨B', hB', hB''⟩ := PredOver.exists_code (K := N) (P := fun x ↦ x ∈ B) (by show_over)
    (hKN hd)
  have h₂ : B' < c := by
    have h₃ : B' < Exp.exp d := lt_exp_iff.mpr fun x hx ↦ ((hB'' x).mp hx).1
    rw [exp_eq_pw] at h₃
    exact h₃.trans (h₁ d le_rfl)
  exact ⟨B', h B' hB' h₂, Set.ext fun n ↦
    ⟨fun h ↦ (hB'' n).mpr ⟨hdn n, h⟩, fun h ↦ ((hB'' n).mp h).2⟩⟩

/-! ### One step -/

/-- The properties of one step of the construction, from the countable submodel `T` to the countable
submodel `N`. The new element `c` fills the standard cut of `T`, and the set `A` is coded in `N`.
The submodels in `𝓗` are protected in `N`. If the condition `lim` is true, then `T` is also
protected in `N`, and `N` contains a table that shows `r` over `T(c)` at the positions below
`d`. -/
structure IsNext (S : Set (Set ℕ)) (r A : Set ℕ) (d : V) (𝓗 : Set (Submodel V)) (lim : Prop)
    (T N : Submodel V) (c : V) : Prop where
  le : T ≤ N
  countable : (N : Set V).Countable
  mem : c ∈ N
  nonstandard : IsNonstandardElement c
  below : IsBelow T c
  coded : A ∈ N.standardSystem
  subset : N.standardSystem ⊆ S
  cofinal : ∀ y ∈ N, ∃ x ∈ T, y < x
  protect : ∀ H ∈ 𝓗, IsProtected H N
  protect_self : lim → IsProtected T N
  shows : lim → ∃ e ∈ N, Shows r T c d e

/-- One step of the construction. -/
theorem exists_next (hV : CountablySaturated V) {S : Set (Set ℕ)} (hS : ArithClosed S)
    {r A : Set ℕ} (hA : A ∈ S) {T : Submodel V} (hT : (T : Set V).Countable)
    (hn : ∃ t ∈ T, IsNonstandardElement t) (hTS : T.standardSystem ⊆ S) {d : V} (hd : d ∈ T)
    {𝓗 : Set (Submodel V)} (h𝓗 : 𝓗.Countable) (hle : ∀ H ∈ 𝓗, H ≤ T)
    (hns : ∀ H ∈ 𝓗, ∃ t ∈ H, IsNonstandardElement t) (hp : ∀ H ∈ 𝓗, IsProtected H T)
    (hb : ∀ H ∈ 𝓗, ∃ t ∈ T, IsNonstandardElement t ∧ IsBelow H t) {lim : Prop}
    (hlim : lim → IsShort T) : ∃ N c, IsNext S r A d 𝓗 lim T N c := by
  obtain ⟨c, hc, hcT, hAc, hcS⟩ := exists_fill hV hT hn hS hTS hA
  obtain ⟨t, ht, htn⟩ := hn
  have hct : c < t := hcT t ht htn
  have hL : (T.hull c : Set V).Countable := Submodel.countable_hull hT c
  have hcof : ∀ y ∈ T.hull c, ∃ x ∈ T, y < x := fun y hy ↦
    Submodel.exists_lt_of_mem_hull ht hct hy
  -- the given submodels are protected in `T(c)`
  have hpL : ∀ H ∈ 𝓗, IsProtected H (T.hull c) := fun H hH ↦ by
    obtain ⟨u, hu, hun, huH⟩ := hb H hH
    exact (hp H hH).hull_of_lt hu huH (hcT u hu hun)
  by_cases h : lim
  · -- we add a table
    have hpT : IsProtected T (T.hull c) := (hlim h).isProtected hcT
    have hcb : ∀ H ∈ insert T 𝓗, IsBelow H c := by
      rintro H (rfl | hH)
      exacts [hcT, hcT.mono (hle H hH)]
    obtain ⟨e, ⟨b, hbL, heb⟩, hnew, hprot, hshow⟩ := exists_table hV hL (h𝓗.insert T)
      (Set.insert_nonempty _ _) (by
        rintro H (rfl | hH)
        exacts [Submodel.le_hull _ _, (hle H hH).trans (Submodel.le_hull _ _)]) (by
        rintro H (rfl | hH)
        exacts [⟨t, ht, htn⟩, hns H hH]) (by
        rintro H (rfl | hH)
        exacts [hpT, hpL H hH]) (T.self_mem_hull c) hc hcb (T.le_hull c hd) r
    have hle' : T.hull c ≤ (T.hull c).hull e := Submodel.le_hull _ _
    refine ⟨(T.hull c).hull e, c, ?_⟩
    exact
      { le := (T.le_hull c).trans hle'
        countable := Submodel.countable_hull hL e
        mem := hle' (T.self_mem_hull c)
        nonstandard := hc
        below := hcT
        coded := Submodel.standardSystem_mono hle' hAc
        subset := (standardSystem_subset (T.self_mem_hull c) hc hnew hle').trans hcS
        cofinal := fun y hy ↦ by
          obtain ⟨z, hz, hyz⟩ := Submodel.exists_lt_of_mem_hull hbL heb hy
          obtain ⟨x, hx, hzx⟩ := hcof z hz
          exact ⟨x, hx, hyz.trans hzx⟩
        protect := fun H hH ↦ hprot H (Set.mem_insert_of_mem _ hH)
        protect_self := fun _ ↦ hprot T (Set.mem_insert _ _)
        shows := fun _ ↦ ⟨e, Submodel.self_mem_hull _ _, fun n ↦ by
          obtain ⟨G, hG, η, hη, C, hC, hCb, h⟩ := hshow n
          exact ⟨G, hG, η, hη, C, hC, hCb T (Set.mem_insert _ _), h⟩⟩ }
  · exact ⟨T.hull c, c,
      { le := T.le_hull c
        countable := hL
        mem := T.self_mem_hull c
        nonstandard := hc
        below := hcT
        coded := hAc
        subset := hcS
        cofinal := hcof
        protect := hpL
        protect_self := fun h' ↦ absurd h' h
        shows := fun h' ↦ absurd h' h }⟩

/-! ### The chain -/

section

variable {α : Type} [LinearOrder α]

/-- The index `a` is a limit, and it is not the first index. -/
def IsLim (a : α) : Prop := (∃ b, b < a) ∧ ∀ b < a, ∃ b', b < b' ∧ b' < a

/-- The conditions on the submodels `T a` and `N a` and on the element `c a` in the chain. They are
the components of `x`, and `f` gives the submodels and elements with earlier indices. -/
def IsStage (K₀ : Submodel V) (S : Set (Set ℕ)) (r : Set ℕ) (A : α → Set ℕ) (d : α → V) (a : α)
    (f : α → Submodel V × Submodel V × V) (x : Submodel V × Submodel V × V) : Prop :=
  (∀ y, y ∈ x.1 ↔ y ∈ K₀ ∨ ∃ b < a, y ∈ (f b).2.1) ∧
    IsNext S r (A a) (d a) {H | ∃ b < a, IsLim b ∧ H = (f b).1} (IsLim a) x.1 x.2.1 x.2.2

variable {K₀ : Submodel V} {S : Set (Set ℕ)} {r : Set ℕ} {A : α → Set ℕ} {d : α → V}
  {f : α → Submodel V × Submodel V × V} {I : Set α}

theorem IsStage.congr {a : α} {f' : α → Submodel V × Submodel V × V}
    {x : Submodel V × Submodel V × V} (hf : ∀ b < a, f b = f' b) (h : IsStage K₀ S r A d a f x) :
    IsStage K₀ S r A d a f' x := by
  have e₁ (y : V) : (∃ b < a, y ∈ (f b).2.1) ↔ ∃ b < a, y ∈ (f' b).2.1 :=
    exists_congr fun b ↦ and_congr_right fun hb ↦ by rw [hf b hb]
  have e₂ : {H | ∃ b < a, IsLim b ∧ H = (f b).1} = {H | ∃ b < a, IsLim b ∧ H = (f' b).1} :=
    Set.ext fun H ↦ exists_congr fun b ↦ and_congr_right fun hb ↦ by rw [hf b hb]
  refine ⟨fun y ↦ (h.1 y).trans (or_congr_right (e₁ y)), ?_⟩
  rw [← e₂]
  exact h.2

/-- The submodels with smaller indices are smaller. -/
theorem stage_le_of_lt (h : ∀ b ∈ I, IsStage K₀ S r A d b f (f b)) {b b' : α} (hb' : b' ∈ I)
    (hbb' : b < b') : (f b).2.1 ≤ (f b').1 := fun y hy ↦ ((h b' hb').1 y).mpr (.inr ⟨b, hbb', hy⟩)

/-- The union of the submodels with the indices in a beginning `I` of the well-order. -/
theorem exists_union (hI : ∀ b ∈ I, ∀ b' < b, b' ∈ I)
    (h : ∀ b ∈ I, IsStage K₀ S r A d b f (f b)) [WellFoundedLT α] (hKS : K₀.standardSystem ⊆ S)
    (hK₀ : (K₀ : Set V).Countable) :
    ∃ L : Submodel V, (∀ y, y ∈ L ↔ y ∈ K₀ ∨ ∃ b ∈ I, y ∈ (f b).2.1) ∧
      (∀ b ∈ I, IsLim b → IsProtected (f b).1 L) ∧ L.standardSystem ⊆ S ∧
      (∀ y ∈ L, ∃ x ∈ K₀, y < x) ∧ (I.Countable → (L : Set V).Countable) := by
  have hK₀N (b : α) (hb : b ∈ I) : K₀ ≤ (f b).2.1 := fun y hy ↦
    (h b hb).2.le (((h b hb).1 y).mpr (.inl hy))
  have hmono {b b' : α} (hb' : b' ∈ I) (hbb' : b ≤ b') : (f b).2.1 ≤ (f b').2.1 := by
    rcases hbb'.eq_or_lt with rfl | hlt
    exacts [le_rfl, (stage_le_of_lt h hb' hlt).trans (h b' hb').2.le]
  obtain ⟨L, hL⟩ := exists_iUnion (𝒞 := insert K₀ ((fun b ↦ (f b).2.1) '' I))
    (Set.insert_nonempty _ _) (by
      rintro X (rfl | ⟨b, hb, rfl⟩) Y (rfl | ⟨b', hb', rfl⟩)
      · exact ⟨_, .inl rfl, le_rfl, le_rfl⟩
      · exact ⟨_, .inr ⟨b', hb', rfl⟩, hK₀N b' hb', le_rfl⟩
      · exact ⟨_, .inr ⟨b, hb, rfl⟩, le_rfl, hK₀N b hb⟩
      · rcases le_total b b' with hbb' | hbb'
        · exact ⟨_, .inr ⟨b', hb', rfl⟩, hmono hb' hbb', le_rfl⟩
        · exact ⟨_, .inr ⟨b, hb, rfl⟩, le_rfl, hmono hb hbb'⟩)
  have hL' (y : V) : y ∈ L ↔ y ∈ K₀ ∨ ∃ b ∈ I, y ∈ (f b).2.1 := by rw [hL]; simp
  refine ⟨L, hL', fun b hb hlim ↦ ?_, ?_, ?_, fun hIc ↦ ?_⟩
  · -- the submodel with the index `b` is protected in all later ones
    have hcov {y : V} (hy : y ∈ L) : ∃ b₁ ∈ I, b ≤ b₁ ∧ y ∈ (f b₁).2.1 := by
      rcases (hL' y).mp hy with hy | ⟨b', hb', hy⟩
      · exact ⟨b, hb, le_rfl, hK₀N b hb hy⟩
      · rcases le_total b b' with hbb' | hbb'
        · exact ⟨b', hb', hbb', hy⟩
        · exact ⟨b, hb, le_rfl, hmono hb hbb' hy⟩
    refine IsProtected.of_forall fun Y hY ℓ hℓ ↦ ?_
    obtain ⟨b₁, hb₁, hbb₁, hY'⟩ := hcov hY
    obtain ⟨b₂, hb₂, hbb₂, hℓ'⟩ := hcov hℓ
    obtain ⟨b₃, hb₃, hbb₃, hY₃, hℓ₃⟩ : ∃ b₃ ∈ I, b ≤ b₃ ∧ Y ∈ (f b₃).2.1 ∧ ℓ ∈ (f b₃).2.1 := by
      rcases le_total b₁ b₂ with hle | hle
      · exact ⟨b₂, hb₂, hbb₂, hmono hb₂ hle hY', hℓ'⟩
      · exact ⟨b₁, hb₁, hbb₁, hY', hmono hb₁ hle hℓ'⟩
    refine ⟨(f b₃).2.1, fun y hy ↦ (hL' y).mpr (.inr ⟨b₃, hb₃, hy⟩), hY₃, hℓ₃, ?_⟩
    rcases hbb₃.eq_or_lt with rfl | hlt
    · exact (h b hb).2.protect_self hlim
    · exact (h b₃ hb₃).2.protect _ ⟨b, hlt, hlim, rfl⟩
  · rintro _ ⟨B, hB, rfl⟩
    rcases (hL' B).mp hB with hB | ⟨b, hb, hB⟩
    exacts [hKS ⟨B, hB, rfl⟩, (h b hb).2.subset ⟨B, hB, rfl⟩]
  · have key (b : α) (hb : b ∈ I) : ∀ y ∈ (f b).2.1, ∃ x ∈ K₀, y < x := by
      induction b using WellFoundedLT.induction with
      | ind b ih =>
        intro y hy
        obtain ⟨x, hx, hyx⟩ := (h b hb).2.cofinal y hy
        rcases ((h b hb).1 x).mp hx with hx | ⟨b', hbb', hx⟩
        · exact ⟨x, hx, hyx⟩
        · obtain ⟨z, hz, hxz⟩ := ih b' hbb' (hI b hb b' hbb') x hx
          exact ⟨z, hz, hyx.trans hxz⟩
    intro y hy
    rcases (hL' y).mp hy with hy | ⟨b, hb, hy⟩
    · exact ⟨y + 1, FunOver.mem (f := fun x ↦ x + 1) (by show_over) hy, by simp⟩
    · exact key b hb y hy
  · have h₁ : (L : Set V) = (K₀ : Set V) ∪ ⋃ b ∈ I, ((f b).2.1 : Set V) := Set.ext fun y ↦ by
      simpa using hL' y
    rw [h₁]
    exact hK₀.union (hIc.biUnion fun b hb ↦ (h b hb).2.countable)

/-- The chain exists. -/
theorem exists_stages [WellFoundedLT α] (hV : CountablySaturated V)
    (hα : ∀ a : α, (Set.Iio a).Countable) (hK₀ : (K₀ : Set V).Countable)
    (hn : ∃ t ∈ K₀, IsNonstandardElement t) (hS : ArithClosed S) (hKS : K₀.standardSystem ⊆ S)
    (hA : ∀ a, A a ∈ S) (hd : ∀ a, d a ∈ K₀) :
    ∃ f : α → Submodel V × Submodel V × V, ∀ a, IsStage K₀ S r A d a f (f a) := by
  have : Nonempty (Submodel V × Submodel V × V) := ⟨K₀, K₀, 0⟩
  refine exists_recursion (R := IsStage K₀ S r A d) (fun a f f' x hf h ↦ h.congr hf)
    fun a f hf ↦ ?_
  obtain ⟨T, hT, hTp, hTS, -, hTc⟩ := exists_union (I := Set.Iio a)
    (fun b hb b' hb' ↦ hb'.trans hb) hf hKS hK₀
  have hK₀T : K₀ ≤ T := fun y hy ↦ (hT y).mpr (.inl hy)
  have hNT {b : α} (hb : b < a) : (f b).2.1 ≤ T := fun y hy ↦ (hT y).mpr (.inr ⟨b, hb, hy⟩)
  have hK₀b {b : α} (hb : b < a) : K₀ ≤ (f b).1 := fun y hy ↦ ((hf b hb).1 y).mpr (.inl hy)
  obtain ⟨t, ht, htn⟩ := hn
  obtain ⟨N, c, hN⟩ := exists_next hV hS (r := r) (hA a) (hTc (hα a)) ⟨t, hK₀T ht, htn⟩ hTS
    (hK₀T (hd a)) (𝓗 := {H | ∃ b < a, IsLim b ∧ H = (f b).1})
      (((hα a).image fun b ↦ (f b).1).mono (by rintro _ ⟨b, hb, -, rfl⟩; exact ⟨b, hb, rfl⟩))
      (by rintro _ ⟨b, hb, -, rfl⟩; exact (hf b hb).2.le.trans (hNT hb))
      (by rintro _ ⟨b, hb, -, rfl⟩; exact ⟨t, hK₀b hb ht, htn⟩)
      (by rintro _ ⟨b, hb, hlim, rfl⟩; exact hTp b hb hlim)
      (by
        rintro _ ⟨b, hb, -, rfl⟩
        exact ⟨_, hNT hb (hf b hb).2.mem, (hf b hb).2.nonstandard, (hf b hb).2.below⟩)
      (lim := IsLim a) (by
        rintro ⟨⟨b₀, hb₀⟩, hlim⟩ p hp
        -- the element `p` belongs to the submodel with some index `b < a`
        obtain ⟨b, hb, hpb⟩ : ∃ b < a, p ∈ (f b).1 := by
          rcases (hT p).mp hp with hp | ⟨b, hb, hp⟩
          · exact ⟨b₀, hb₀, hK₀b hb₀ hp⟩
          · obtain ⟨b', hbb', hb'⟩ := hlim b hb
            exact ⟨b', hb', stage_le_of_lt (I := Set.Iio a) hf hb' hbb' hp⟩
        exact ⟨_, hNT hb (hf b hb).2.mem, (hf b hb).2.nonstandard, fun g hg hgp ↦
          (hf b hb).2.below _ (Submodel.closed₁ _ hg hpb) hgp⟩)
  exact ⟨(T, N, c), hT, hN⟩

end

/-! ### The union -/

theorem Shows.mono {r : Set ℕ} {H : Submodel V} {c a a' e : V} (h : Shows r H c a e)
    (ha : a' ≤ a) : Shows r H c a' e := fun n ↦ by
  obtain ⟨G, hG, η, hη, C, hC, hCb, h₁, h₂, h₃⟩ := h n
  exact ⟨G, hG, η, hη, C, hC, hCb, fun x hx ↦ h₁ x (hx.trans_le ha),
    fun x hx ↦ h₂ x (hx.trans_le ha), fun x hx ↦ h₃ x (hx.trans_le ha)⟩

/-- **Proposition 3.6.** Let `K₀` be a countable nonstandard submodel, let `S` be an arithmetically
closed family of cardinality at most `ℵ₁` that contains the standard system of `K₀`, and let `r` be
a set of natural numbers. Then there is a submodel `M` of cardinality `ℵ₁` with the standard system
`S` in which `K₀` is cofinal and that has the property `P0027.Reflects r M`. -/
theorem exists_model {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (hV : CountablySaturated V)
    {K₀ : Submodel V} (hK : (K₀ : Set V).Countable) (hn : ∃ t ∈ K₀, IsNonstandardElement t)
    {S : Set (Set ℕ)} (hS : ArithClosed S) (hKS : K₀.standardSystem ⊆ S) (hcard : #S ≤ ℵ₁)
    (r : Set ℕ) :
    ∃ M : Submodel V, K₀ ≤ M ∧ (∀ y ∈ M, ∃ x ∈ K₀, y < x) ∧ #M = ℵ₁ ∧ M.standardSystem = S ∧
      Reflects r M := by
  classical
  -- the well-order
  let α : Type := (ℵ₁ : Cardinal.{0}).ord.ToType
  have : IsRegularCardinalOrder α := Cardinal.isRegular_aleph_one.isRegularCardinalOrder_toType
  have hα : #α = ℵ₁ := by simp [α]
  have hne : Nonempty α := by
    rw [← Cardinal.mk_ne_zero_iff, hα]; exact Cardinal.aleph_pos 1 |>.ne'
  have hIio (a : α) : (Set.Iio a).Countable := by
    have h := (Cardinal.mk_Iio_lt a (by simp)).trans_eq hα
    rwa [← Cardinal.le_aleph0_iff_set_countable, ← Order.lt_succ_iff, Cardinal.succ_aleph0]
  -- a list of all sets in `S`
  obtain ⟨A, hA, hA'⟩ : ∃ A : α → Set ℕ, (∀ a, A a ∈ S) ∧ ∀ B ∈ S, ∃ a, A a = B := by
    have : Nonempty S := ⟨⟨_, hKS ⟨0, K₀.zero_mem, rfl⟩⟩⟩
    obtain ⟨g⟩ : Nonempty (S ↪ α) := by rwa [← hα] at hcard
    refine ⟨fun a ↦ (Function.invFun g a : S).1, fun a ↦ (Function.invFun g a : S).2,
      fun B hB ↦ ?_⟩
    obtain ⟨a, ha⟩ := Function.invFun_surjective g.injective ⟨B, hB⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  -- a cofinal sequence in `K₀`
  obtain ⟨D, hD, hD'⟩ : ∃ D : ℕ → V, (∀ i, D i ∈ K₀) ∧ ∀ x ∈ K₀, ∃ i, ∀ i' ≥ i, x ≤ D i' := by
    obtain ⟨g, hg⟩ := hK.exists_eq_range ⟨0, K₀.zero_mem⟩
    have hgK (i : ℕ) : g i ∈ K₀ := (hg ▸ ⟨i, rfl⟩ : g i ∈ (K₀ : Set V))
    let D (i : ℕ) : V := i.rec (g 0) fun i y ↦ y + g (i + 1)
    have hDs (i : ℕ) : D (i + 1) = D i + g (i + 1) := rfl
    have hDm : Monotone D := monotone_nat_of_le_succ fun i ↦ by rw [hDs]; simp
    refine ⟨D, fun i ↦ ?_, fun x hx ↦ ?_⟩
    · induction i with
      | zero => exact hgK 0
      | succ i ih => exact K₀.closed₂ (f := fun x y ↦ x + y) (by show_definable) ih (hgK _)
    · obtain ⟨i, rfl⟩ : x ∈ Set.range g := hg ▸ hx
      refine ⟨i, fun i' hi' ↦ le_trans ?_ (hDm hi')⟩
      cases i with
      | zero => exact le_rfl
      | succ i => rw [hDs]; simp
  obtain ⟨f₀, hf₀⟩ := exists_stationary_fun hα hIio
  -- the chain and its union
  obtain ⟨f, hf⟩ := exists_stages (r := r) hV hIio hK hn hS hKS hA fun a ↦ hD (f₀ a)
  obtain ⟨M, hM, hMp, hMS, hMcof, -⟩ := exists_union (I := Set.univ) (fun _ _ _ _ ↦ trivial)
    (fun b _ ↦ hf b) hKS hK
  have hNM (a : α) : (f a).2.1 ≤ M := fun y hy ↦ (hM y).mpr (.inr ⟨a, trivial, hy⟩)
  have hTN (a : α) : (f a).1 ≤ (f a).2.1 := (hf a).2.le
  have hNT {a b : α} (h : b < a) : (f b).2.1 ≤ (f a).1 := fun y hy ↦
    ((hf a).1 y).mpr (.inr ⟨b, h, hy⟩)
  have hKN (a : α) : K₀ ≤ (f a).2.1 := fun y hy ↦ hTN a (((hf a).1 y).mpr (.inl hy))
  have hrank {x : V} (hx : x ∈ M) : ∃ a, x ∈ (f a).2.1 := by
    rcases (hM x).mp hx with hx | ⟨a, -, hx⟩
    exacts [⟨Classical.arbitrary α, hKN _ hx⟩, ⟨a, hx⟩]
  refine ⟨M, fun y hy ↦ (hM y).mpr (.inl hy), hMcof, le_antisymm ?_ ?_, hMS.antisymm ?_, ?_⟩
  · have h₁ : (M : Set V) = ⋃ a, ((f a).2.1 : Set V) := Set.ext fun y ↦
      ⟨fun hy ↦ Set.mem_iUnion.mpr (hrank hy), fun hy ↦
        let ⟨a, ha⟩ := Set.mem_iUnion.mp hy; hNM a ha⟩
    change #(M : Set V) ≤ ℵ₁
    rw [h₁]
    refine (Cardinal.mk_iUnion_le _).trans ?_
    rw [hα]
    refine (mul_le_mul_right (ciSup_le' fun a ↦
      Cardinal.le_aleph0_iff_set_countable.mpr (hf a).2.countable) _).trans ?_
    rw [Cardinal.aleph_mul_aleph0]
  · -- the new elements are different
    have h₁ {a b : α} (h : b < a) : (f a).2.2 < (f b).2.2 :=
      (hf a).2.below _ (hNT h (hf b).2.mem) (hf b).2.nonstandard
    rw [← hα]
    refine Cardinal.mk_le_of_injective (f := fun a ↦ (⟨(f a).2.2, hNM a (hf a).2.mem⟩ : M))
      fun a b hab ↦ ?_
    have hab' : (f a).2.2 = (f b).2.2 := congrArg Subtype.val hab
    rcases lt_trichotomy a b with h | h | h
    exacts [absurd hab'.symm (h₁ h).ne, h, absurd hab' (h₁ h).ne]
  · intro B hB
    obtain ⟨a, rfl⟩ := hA' B hB
    exact Submodel.standardSystem_mono (hNM a) (hf a).2.coded
  · intro h hh a₀ ha₀
    have := noMaxOrder_of_mk_eq hα
    -- closing off under the functions `h i`
    choose! rank hrank' using fun x (hx : x ∈ M) ↦ hrank hx
    have hF (b : α) : ∃ a, b < a ∧ ∀ i, ∀ x ∈ (f b).2.1, rank (h i x) < a := by
      obtain ⟨a, ha⟩ := exists_forall_lt hα
        (s := insert b (⋃ i, (fun x ↦ rank (h i x)) '' ((f b).2.1 : Set V)))
        ((Set.countable_iUnion fun i ↦ (hf b).2.countable.image _).insert b)
      exact ⟨a, ha b (Set.mem_insert _ _), fun i x hx ↦
        ha _ (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩))⟩
    choose F hbF hF using hF
    obtain ⟨a₁, ha₁⟩ := hrank ha₀
    obtain ⟨x₀, hx₀, hax₀⟩ := hMcof a₀ ha₀
    obtain ⟨i₀, hi₀⟩ := hD' x₀ hx₀
    obtain ⟨a, ⟨haF, haa₁⟩, hai⟩ := hf₀ i₀ _
      ((isClub_closed hα F).inter (cof_ne_aleph0 hα) (isClub_Ioi a₁))
    have hlim : IsLim a := ⟨⟨a₁, haa₁⟩, fun b hb ↦ ⟨F b, hbF b, haF b hb⟩⟩
    obtain ⟨e, he, hshow⟩ := (hf a).2.shows hlim
    refine ⟨(f a).1, (hTN a).trans (hNM a), (hf a).2.countable.mono (hTN a), hNT haa₁ ha₁,
      fun i x hx ↦ ?_, hMp a trivial hlim, (f a).2.2, hNM a (hf a).2.mem, (hf a).2.nonstandard,
        (hf a).2.below, e, hNM a he, hshow.mono (hax₀.le.trans (hi₀ _ hai))⟩
    obtain ⟨b, hb, hxb⟩ : ∃ b < a, x ∈ (f b).2.1 := by
      rcases ((hf a).1 x).mp hx with hx | ⟨b, hb, hx⟩
      exacts [⟨a₁, haa₁, hKN a₁ hx⟩, ⟨b, hb, hx⟩]
    exact hNT ((hF b i x hxb).trans (haF b hb)) (hrank' _ (hh i x (hNM b hxb)))

end P0027
