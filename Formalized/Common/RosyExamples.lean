module

public import Formalized.Common.Forking
public import Formalized.Common.Rosy
public import Formalized.Common.RosyChain
import Formalized.Common.FiniteTrees

/-!
# Simple theories are rosy, and some theories are not

Two tests of the definition of rosy theories in `Formalized.Common.Rosy`.

* `FirstOrder.Language.Theory.IsSimple.isRosy`: every simple theory is rosy. If a local thorn rank
  is not bounded, then the way down in the rank gives trees of any finite height for one formula
  `φ(x; y)`, and by compactness this formula has the tree property.
* `FirstOrder.Language.exists_isComplete_not_isRosy`: a complete theory that is not rosy. Its
  standard model is the set of all functions `ℕ → ℕ`, with the relation "`x` and `y` agree on all
  numbers below `p 0`" between `p`, `x` and `y`. For every `p` this is an equivalence relation. Its
  classes are imaginary elements, and every class of one of these relations contains infinitely many
  classes of the next one.
-/

@[expose] public noncomputable section

universe u v w u₁ u₂ u₃

namespace FirstOrder.Language

/-! ### Simple theories are rosy -/

section Simple

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂} {γ : Type u₃}

namespace ThornRankGE

variable {M : Type w} [L.Structure M] {E : L.Formula (β ⊕ β)} {Φ : Finset (L.Formula (α ⊕ β))}
  {Ψ : Finset (L.Formula (γ ⊕ β))} {k : ℕ}

/-- If the rank with respect to `Φ` is at least the sum of numbers `n φ` for `φ ∈ Φ`, then for some
`φ ∈ Φ` the rank with respect to `φ` alone is at least `n φ`. -/
theorem exists_singleton (hΦ : Φ.Nonempty) (n : L.Formula (α ⊕ β) → ℕ) {X : Set (α → M)}
    (h : ThornRankGE E Φ Ψ k (∑ φ ∈ Φ, n φ) X) : ∃ φ ∈ Φ, ThornRankGE E {φ} Ψ k (n φ) X := by
  classical
  induction hN : ∑ φ ∈ Φ, n φ generalizing n X with
  | zero =>
    obtain ⟨φ, hφ⟩ := hΦ
    refine ⟨φ, hφ, ?_⟩
    rw [Finset.sum_eq_zero_iff.1 hN φ hφ]
    exact h.nonempty
  | succ N ih =>
    have hX := h.nonempty
    rw [hN] at h
    obtain ⟨φ, hφ, ψ, hψ, c, hinf, hk⟩ := h
    rcases Nat.eq_zero_or_eq_succ_pred (n φ) with h₀ | hm
    · exact ⟨φ, hφ, by rw [h₀]; exact hX⟩
    generalize (n φ).pred = m at hm
    -- after the first step the number that belongs to `φ` is smaller
    let n' := Function.update n φ m
    have hn' : ∑ φ' ∈ Φ, n' φ' = N := by
      have h₁ := Finset.add_sum_erase Φ n hφ
      have h₂ := Finset.add_sum_erase Φ n' hφ
      have h₃ : ∑ φ' ∈ Φ.erase φ, n' φ' = ∑ φ' ∈ Φ.erase φ, n φ' :=
        Finset.sum_congr rfl fun φ' h => Function.update_of_ne (Finset.ne_of_mem_erase h) _ _
      have h₄ : n' φ = m := Function.update_self _ _ _
      omega
    by_cases hother : ∃ q, ∃ φ' ∈ Φ, φ' ≠ φ ∧
        ThornRankGE E {φ'} Ψ k (n' φ') {a ∈ X | φ.RealizeAt a (q : E.ImaginarySort M)}
    · obtain ⟨q, φ', hφ', hne, h⟩ := hother
      refine ⟨φ', hφ', ?_⟩
      rw [show n' φ' = n φ' from Function.update_of_ne hne _ _] at h
      exact h.mono fun a ha => ha.1
    · refine ⟨φ, hφ, ?_⟩
      rw [hm]
      refine ⟨φ, Finset.mem_singleton_self φ, ψ, hψ, c, Set.Infinite.mono ?_ hinf, hk⟩
      rintro q ⟨hq, hq'⟩
      obtain ⟨φ', hφ', h⟩ := ih n' (hn'.symm ▸ hq') hn'
      obtain rfl : φ' = φ := by_contra fun hne => hother ⟨q, φ', hφ', hne, h⟩
      rw [show n' φ' = m from Function.update_self _ _ _] at h
      exact ⟨hq, h⟩

/-- If the rank with respect to one formula `φ` is at least `r`, then there is a tree of height `r`
for this formula, made invariant under `E`: the children of every node are `k`-inconsistent, and
every path is satisfied by an element of `X`. -/
theorem exists_tree [Finite β] [Nonempty M]
    (hE : Equivalence fun b b' : β → M => E.Realize (Sum.elim b b')) {φ : L.Formula (α ⊕ β)}
    {r : ℕ} {X : Set (α → M)} (h : ThornRankGE E {φ} Ψ k r X) :
    ∃ b : List ℕ → β → M, (∀ s : List ℕ, s.length < r → ∀ I : Finset ℕ, I.card = k →
        ¬∃ a : α → M, ∀ i ∈ I, (φ.saturate E).Realize (Sum.elim a (b (s ++ [i])))) ∧
      ∀ s : List ℕ, s.length ≤ r → ∃ a ∈ X, ∀ t, t <+: s → t ≠ [] →
        (φ.saturate E).Realize (Sum.elim a (b t)) := by
  classical
  induction r generalizing X with
  | zero =>
    obtain ⟨a, ha⟩ := h
    refine ⟨fun _ => Classical.arbitrary _, fun s hs => absurd hs (Nat.not_lt_zero _),
      fun s hs => ⟨a, ha, fun t ht hne => ?_⟩⟩
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hs)] at ht
    exact absurd (List.prefix_nil.1 ht) hne
  | succ r ih =>
    obtain ⟨φ', hφ', ψ, -, c, hinf, hk⟩ := h
    obtain rfl := Finset.mem_singleton.1 hφ'
    -- infinitely many classes, and a tree of height `r` for each of them
    let q := hinf.natEmbedding
    choose b hb hb' using fun i => ih (q i).2.2
    have hmk (i : ℕ) (a : α → M) : φ'.RealizeAt a (q i).1 ↔
        (φ'.saturate E).Realize (Sum.elim a (q i).1.out) := by
      conv_lhs => rw [← Quot.out_eq (q i).1]
      exact Formula.realizeAt_mk hE
    refine ⟨fun s => match s with
      | [] => Classical.arbitrary _
      | [i] => (q i).1.out
      | i :: j :: s => b i (j :: s), ?_, ?_⟩
    · rintro (_ | ⟨i, s⟩) hs I hI
      · rintro ⟨a, ha⟩
        refine hk (I.image fun i => (q i).1) ?_ ?_ ⟨a, ?_⟩
        · exact (Finset.card_image_of_injective I (Subtype.val_injective.comp q.injective)).trans hI
        · exact Finset.forall_mem_image.2 fun i _ => (q i).2.1
        · exact Finset.forall_mem_image.2 fun i hi => (hmk i a).2 (ha i hi)
      · have := hb i s (Nat.lt_of_succ_lt_succ hs) I hI
        rcases s with _ | ⟨j, s⟩
        exacts [this, this]
    · rintro (_ | ⟨i, s⟩) hs
      · obtain ⟨a, ha, -⟩ := hb' 0 [] (Nat.zero_le _)
        exact ⟨a, ha.1, fun t ht hne => absurd (List.prefix_nil.1 ht) hne⟩
      · obtain ⟨a, ha, ha'⟩ := hb' i s (Nat.le_of_succ_le_succ hs)
        refine ⟨a, ha.1, fun t ht hne => ?_⟩
        rcases t with _ | ⟨i', _ | ⟨j, t⟩⟩
        · exact absurd rfl hne
        · obtain rfl : i' = i := (List.cons_prefix_cons.1 ht).1
          exact (hmk _ a).1 ha.2
        · obtain ⟨rfl, ht'⟩ := List.cons_prefix_cons.1 ht
          exact ha' _ ht' (List.cons_ne_nil _ _)

end ThornRankGE

/-- **Every simple theory is rosy.** -/
theorem Theory.IsSimple.isRosy {T : L.Theory} (hT : T.IsSimple) : T.IsRosy := by
  intro l m n k E Φ Ψ hE
  by_contra hr
  have hr (r : ℕ) : ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
      ThornRankGE E Φ Ψ k r (Set.univ : Set (Fin m → M)) := by
    by_contra hr'
    exact hr ⟨r, fun M _ _ _ h => hr' ⟨M, _, ‹_›, ‹_›, h⟩⟩
  -- one of the formulas in `Φ` is enough
  obtain ⟨φ, hφ⟩ : ∃ φ : L.Formula (Fin m ⊕ Fin n), ∀ r : ℕ, ∃ (M : Type (max u v))
      (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
        ThornRankGE E {φ} Ψ k r (Set.univ : Set (Fin m → M)) := by
    by_contra! hno
    choose r hr' using hno
    obtain ⟨M, _, _, _, h⟩ := hr (∑ φ ∈ Φ, r φ + 1)
    have hΦ : Φ.Nonempty := by
      obtain ⟨φ, hφ, -⟩ := h
      exact ⟨φ, hφ⟩
    obtain ⟨φ, -, h⟩ := h.of_succ.exists_singleton hΦ
    exact hr' φ M _ ‹_› ‹_› h
  refine hT m n (φ.saturate E) (Theory.hasTreeProperty_of_forall k fun r => ?_)
  obtain ⟨M, _, _, _, h⟩ := hφ r
  obtain ⟨b, hb, hb'⟩ := h.exists_tree (hE M)
  exact ⟨M, _, ‹_›, ‹_›, b, hb, fun s hs => (hb' s hs).imp fun a ha => ha.2⟩

end Simple

/-! ### A theory that is not rosy -/

section Agree

/-- The relation symbols of the language `agreeLang`: one symbol with three places. -/
inductive AgreeRel : ℕ → Type
  /-- The relation "`x` and `y` agree on all numbers below `p 0`" between `p`, `x` and `y`. -/
  | agree : AgreeRel 3

/-- The language with one relation symbol, which has three places. -/
def agreeLang : Language.{0, 0} := ⟨fun _ => Empty, AgreeRel⟩

/-- The set of all functions `ℕ → ℕ`, with the relation "`x` and `y` agree on all numbers below
`p 0`" between `p`, `x` and `y`. -/
instance : agreeLang.Structure (ℕ → ℕ) where
  funMap f := nomatch f
  RelMap := fun | .agree, v => ∀ i < v 0 0, v 1 i = v 2 i

/-- The relation symbol of the language `agreeLang`. -/
def agreeSymb : agreeLang.Relations 3 := AgreeRel.agree

/-- The formula which says that `x` and `y` are in the same class with respect to `p`. -/
def agree {α : Type u₁} (p x y : α) : agreeLang.Formula α :=
  agreeSymb.formula ![.var p, .var x, .var y]

theorem realize_agree {α : Type u₁} {p x y : α} {M : Type w} [agreeLang.Structure M] {v : α → M} :
    (agree p x y).Realize v ↔ Structure.RelMap agreeSymb ![v p, v x, v y] := by
  rw [agree, Formula.realize_rel]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

theorem relMap_agree {p x y : ℕ → ℕ} :
    Structure.RelMap agreeSymb ![p, x, y] ↔ ∀ i < p 0, x i = y i := Iff.rfl

/-- The equivalence relation on pairs `(p, x)` which says that the class of `x` with respect to `p`
is the same set as the class of `x'` with respect to `p'`. -/
def sameClass : agreeLang.Formula (Fin 2 ⊕ Fin 2) :=
  Formula.iAlls (Fin 1) ((agree (.inl (.inl 0)) (.inl (.inl 1)) (.inr 0)).iff
    (agree (.inl (.inr 0)) (.inl (.inr 1)) (.inr 0)))

theorem realize_sameClass {M : Type w} [agreeLang.Structure M] {b b' : Fin 2 → M} :
    sameClass.Realize (Sum.elim b b') ↔ ∀ u : M, Structure.RelMap agreeSymb ![b 0, b 1, u] ↔
      Structure.RelMap agreeSymb ![b' 0, b' 1, u] := by
  simp only [sameClass, Formula.realize_iAlls, Formula.realize_iff, realize_agree]
  exact ⟨fun h u => h fun _ => u, fun h u => h (u 0)⟩

theorem equivalence_sameClass (M : Type w) [agreeLang.Structure M] :
    Equivalence fun b b' : Fin 2 → M => sameClass.Realize (Sum.elim b b') := by
  simp only [realize_sameClass]
  exact ⟨fun _ _ => Iff.rfl, fun h u => (h u).symm, fun h h' u => (h u).trans (h' u)⟩

/-- The formula `φ(x; p, y)` which says that `x` lies in the class of `y` with respect to `p`. -/
def inClass : agreeLang.Formula (Fin 1 ⊕ Fin 2) :=
  agree (.inr 0) (.inr 1) (.inl 0)

/-- The formula `ψ(z; p, y)` which says that the class of `y` with respect to `p` is one of the
classes that belong to `z`. -/
def isClassOf : agreeLang.Formula (Fin 1 ⊕ Fin 2) :=
  Term.equal (.var (.inl 0)) (.var (.inr 0))

theorem realize_inClass {a : Fin 1 → ℕ → ℕ} {b : Fin 2 → ℕ → ℕ} :
    inClass.Realize (Sum.elim a b) ↔ ∀ i < b 0 0, b 1 i = a 0 i :=
  realize_agree.trans relMap_agree

theorem realize_isClassOf {c : Fin 1 → ℕ → ℕ} {b : Fin 2 → ℕ → ℕ} :
    isClassOf.Realize (Sum.elim c b) ↔ c 0 = b 0 := by
  rw [isClassOf, Formula.realize_equal]
  exact Iff.rfl

/-- With respect to the formulas `inClass` and `isClassOf` and the number `2`, the local thorn rank
of the set of all functions that agree with `f` below `n` is at least `r`, for every `r`. -/
theorem thornRankGE_agree (r n : ℕ) (f : ℕ → ℕ) : ThornRankGE sameClass {inClass} {isClassOf} 2 r
    {a : Fin 1 → ℕ → ℕ | ∀ i < n, a 0 i = f i} := by
  classical
  induction r generalizing n f with
  | zero => exact ⟨fun _ => f, fun _ _ => rfl⟩
  | succ r ih =>
    refine ⟨_, Finset.mem_singleton_self _, _, Finset.mem_singleton_self _, fun _ _ => n + 1,
      Set.infinite_of_injective_forall_mem
        (f := fun j => Quot.mk _ ![fun _ => n + 1, Function.update f n j]) ?_ fun j => ⟨?_, ?_⟩, ?_⟩
    · intro j j' h
      have := realize_sameClass.1 (((equivalence_sameClass (ℕ → ℕ)).quot_mk_eq_iff _ _).1 h)
        (Function.update f n j)
      have := this.1 (fun _ _ => rfl) n (Nat.lt_succ_self n)
      simpa using this.symm
    · exact ⟨_, rfl, realize_isClassOf.2 rfl⟩
    · refine (ih (n + 1) (Function.update f n j)).mono fun a ha => ⟨fun i hi => ?_, _, rfl,
        realize_inClass.2 fun i hi => (ha i hi).symm⟩
      rw [ha i (Nat.lt_succ_of_lt hi), Function.update_of_ne hi.ne]
    · rintro s hs hψ ⟨a, ha⟩
      obtain ⟨q, q', hne, rfl⟩ := Finset.card_eq_two.1 hs
      -- a class that contains `a` is the class of `a`
      have key (q₀) (hq : q₀ ∈ ({q, q'} : Finset (sameClass.ImaginarySort (ℕ → ℕ)))) :
          q₀ = Quot.mk _ ![fun _ => n + 1, a 0] := by
        obtain ⟨b, rfl, hb⟩ := hψ q₀ hq
        obtain ⟨b', hb', hab⟩ := ha _ hq
        have h := realize_sameClass.1 (((equivalence_sameClass (ℕ → ℕ)).quot_mk_eq_iff _ _).1 hb')
        have hb₀ : b 0 = fun _ => n + 1 := (realize_isClassOf.1 hb).symm
        have hab := relMap_agree.1 ((h (a 0)).1 (relMap_agree.2 (realize_inClass.1 hab)))
        refine Quot.sound (realize_sameClass.2 fun u => ?_)
        change (∀ i < b 0 0, b 1 i = u i) ↔ ∀ i < n + 1, a 0 i = u i
        rw [hb₀] at hab ⊢
        exact forall₂_congr fun i hi => by rw [hab i hi]
      exact hne ((key q (by simp)).trans (key q' (by simp)).symm)

end Agree

/-- **A theory that is not rosy**: the complete theory of the set of all functions `ℕ → ℕ` with the
relation "`x` and `y` agree on all numbers below `p 0`". -/
theorem not_isRosy_agree : ¬(agreeLang.completeTheory (ℕ → ℕ)).IsRosy := by
  intro h
  obtain ⟨r, hr⟩ := h 1 1 2 2 sameClass {inClass} {isClassOf} fun M _ _ _ => equivalence_sameClass M
  exact hr (ℕ → ℕ) ((thornRankGE_agree r 0 0).mono (Set.subset_univ _))

/-- Not every complete theory is rosy. -/
theorem exists_isComplete_not_isRosy : ∃ (L : Language.{0, 0}) (T : L.Theory),
    T.IsComplete ∧ ¬T.IsRosy :=
  ⟨agreeLang, _, completeTheory.isComplete _ _, not_isRosy_agree⟩

end FirstOrder.Language
