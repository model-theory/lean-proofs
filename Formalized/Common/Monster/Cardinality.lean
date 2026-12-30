module

public import Formalized.Common.Monster
public import Formalized.Common.Monster.Construction
import Mathlib.Data.W.Cardinal
import all Formalized.Common.Monster.Construction

/-!
# Monster models of bounded cardinality

`FirstOrder.Language.exists_isMonster_mk_le`: let `lam` be an infinite cardinal that is at least the
cardinality of the language `L`, and let `κ` be a cardinal with `2 ≤ κ` and `κ ^ lam ≤ κ`. Then
every nonempty `L`-structure with at most `κ` elements has an elementary extension with at most `κ`
elements that is a monster model for the successor cardinal of `lam`: it is `lam⁺`-saturated and
strongly `lam⁺`-homogeneous.

For example, `κ` can be `2 ^ lam`. So every nonempty structure with at most `lam` elements has such
an extension with at most `2 ^ lam` elements
(`FirstOrder.Language.exists_isMonster_mk_le_two_power`).

*The proof.* The elements of the monster model that is constructed in
`Formalized.Common.Monster.Construction` are the values of names. A name is a well-founded tree in
which every vertex has at most `lam` successors, and so there are at most `κ` names if the families
of parameters are indexed by a set with `lam` elements.
-/

public section

universe u v w

open Cardinal

namespace FirstOrder.Language

namespace MonsterConstruction

variable (L : Language.{u, v}) (M : Type w) (K : Type max u v w)

/-- The kinds of names: names of elements of the structure, names of solutions, names of images
under automorphisms. -/
private abbrev Kind : Type max u v w :=
  ULift.{max u v} M ⊕ Set (L.Formula (K ⊕ Unit)) ⊕ ULift.{max u v w} Bool

/-- The index set of the names from which a name of a given kind is built. -/
private abbrev Arity : Kind L M K → Type max u v w :=
  Sum.elim (fun _ => PEmpty.{max u v w + 1})
    (Sum.elim (fun _ => K) fun _ => (K ⊕ K) ⊕ PUnit.{max u v w + 1})

/-- The name that belongs to a tree. -/
private def ofTree : WType (Arity L M K) → Name L M K :=
  WType.elim _ fun p => match p with
    | ⟨.inl m, _⟩ => .base m.down
    | ⟨.inr (.inl Φ), t⟩ => .witness t Φ
    | ⟨.inr (.inr s), t⟩ => .move s.down (fun k => t (.inl (.inl k))) (fun k => t (.inl (.inr k)))
        (t (.inr ⟨⟩))

private theorem ofTree_surjective : Function.Surjective (ofTree L M K) := by
  intro e
  induction e with
  | base m => exact ⟨⟨.inl ⟨m⟩, PEmpty.elim⟩, rfl⟩
  | witness t Φ ih =>
    choose t' ht' using ih
    refine ⟨⟨.inr (.inl Φ), t'⟩, ?_⟩
    exact congrArg (fun t => Name.witness t Φ) (funext ht')
  | move s a b c iha ihb ihc =>
    choose a' ha' using iha
    choose b' hb' using ihb
    obtain ⟨c', rfl⟩ := ihc
    refine ⟨⟨.inr (.inr ⟨s⟩), Sum.elim (Sum.elim a' b') fun _ => c'⟩, ?_⟩
    exact congrArg₂ (fun a b => Name.move s a b (ofTree L M K c')) (funext ha') (funext hb')

variable {L M K}

/-- The number of names. -/
theorem mk_name_le {lam κ : Cardinal.{max u v w}} (hlam : ℵ₀ ≤ lam)
    (hL : lift.{w} L.card ≤ lam) (hκ : κ ^ lam ≤ κ) (hκ₂ : 2 ≤ κ)
    (hM : lift.{max u v} #M ≤ κ) (hK : #K = lam) : #(Name L M K) ≤ κ := by
  have h2 : 2 ^ lam ≤ κ := (power_le_power_right hκ₂).trans hκ
  have hlamκ : lam ≤ κ := (cantor lam).le.trans h2
  have hκ₀ : ℵ₀ ≤ κ := hlam.trans hlamκ
  -- the number of formulas
  have hF : #(L.Formula (K ⊕ Unit)) ≤ lam := by
    have hinj : Function.Injective fun φ : L.Formula (K ⊕ Unit) =>
        (⟨0, φ⟩ : Σ n, L.BoundedFormula (K ⊕ Unit) n) := fun φ ψ h => by simpa using h
    refine (mk_le_of_injective hinj).trans (BoundedFormula.card_le.trans (max_le hlam ?_))
    refine add_le_of_le hlam ?_ ?_
    · rw [lift_id'.{max u v, w}, show #(K ⊕ Unit) = #K + 1 by simp, hK]
      exact (add_one_eq hlam).le
    · rw [lift_umax.{max u v, w}]
      exact hL
  -- the number of kinds
  have hA : #(Kind L M K) ≤ κ := by
    rw [mk_sum, mk_sum, lift_id, lift_id, lift_id, lift_id]
    refine add_le_of_le hκ₀ ?_ (add_le_of_le hκ₀ ?_ ?_)
    · simpa using hM
    · rw [mk_set]
      exact (power_le_power_left two_ne_zero hF).trans h2
    · exact (mk_lt_aleph0 _).le.trans hκ₀
  refine (mk_le_of_surjective (ofTree_surjective L M K)).trans (WType.cardinalMk_le_of_le ?_)
  -- every vertex has at most `lam` successors
  have hβ (a : Kind L M K) : κ ^ #(Arity L M K a) ≤ κ := by
    have hκ₁ : κ ≠ 0 := (aleph0_pos.trans_le hκ₀).ne'
    rcases a with m | Φ | s
    · refine le_of_eq_of_le (b := 1) ?_ (one_le_aleph0.trans hκ₀)
      exact (congrArg (κ ^ ·) (mk_pempty)).trans (power_zero κ)
    · exact (congrArg (κ ^ ·) hK).trans_le hκ
    · refine (power_le_power_left hκ₁ ?_).trans hκ
      have h₁ : #((K ⊕ K) ⊕ PUnit.{max u v w + 1}) = lam + lam + 1 := by simp [hK]
      refine h₁.trans_le (le_of_eq ?_)
      rw [add_eq_self hlam, add_one_eq hlam]
  refine (sum_le_sum _ _ hβ).trans ?_
  rw [sum_const']
  exact (mul_le_mul' hA le_rfl).trans (mul_eq_self hκ₀).le

end MonsterConstruction

open MonsterConstruction in
/-- **Monster models of bounded cardinality.** Let `lam` be an infinite cardinal that is at least
the cardinality of the language, and let `κ` be a cardinal with `2 ≤ κ` and `κ ^ lam ≤ κ`. Then
every nonempty structure `M` with at most `κ` elements has an elementary extension with at most `κ`
elements that is a `lam⁺`-monster model. -/
theorem exists_isMonster_mk_le {L : Language.{u, v}} (M : Type w) [L.Structure M] [Nonempty M]
    {lam κ : Cardinal.{max u v w}} (hlam : ℵ₀ ≤ lam) (hL : lift.{w} L.card ≤ lam)
    (hκ : κ ^ lam ≤ κ) (hκ₂ : 2 ≤ κ) (hM : lift.{max u v} #M ≤ κ) :
    ∃ (𝕄 : Type max u v w) (_ : L.Structure 𝕄), Nonempty (M ↪ₑ[L] 𝕄) ∧
      L.IsMonster (Order.succ lam) 𝕄 ∧ #𝕄 ≤ κ := by
  let K : Type max u v w := lam.out
  have hK : #K = lam := mk_out _
  have : Infinite K := infinite_iff.2 (hK ▸ hlam)
  have hj {ι : Type max u v w} (hι : #ι < Order.succ lam) : Nonempty (ι ↪ K) :=
    le_def _ _ |>.1 (hK ▸ Order.lt_succ_iff.1 hι)
  obtain ⟨N, v, hv⟩ := exists_good_univ.{u, v, w, max u v w} L M K
  -- the elementary substructure whose elements are the values of all names
  let S : L.ElementarySubstructure N := hv.meetsDefinable.toElementarySubstructure
  have hS : (S : Set N) = Set.range v := hv.meetsDefinable.closure_eq_self
  have hvS (c : Name L M K) : v c ∈ S := by
    have : v c ∈ (S : Set N) := hS ▸ ⟨c, rfl⟩
    exact this
  let f₀ : M → S := fun m => ⟨v (Name.base m), hvS _⟩
  have hf₀ : L.SameType id f₀ := hv.base_type.trans (S.subtype.sameType f₀).symm
  let f : M ↪ₑ[L] S := ⟨f₀, fun n φ x => (hf₀.comp x φ).symm⟩
  have : Nonempty S := ⟨f (Classical.arbitrary M)⟩
  refine ⟨S, inferInstance, ⟨f⟩, ⟨IsSaturated.of_forall_exists_realize fun {ι} a hι Φ hΦ => ?_,
    fun a b hι hab => ?_⟩, ?_⟩
  · obtain ⟨j⟩ := hj hι
    have key (φ : L.Formula (ι ⊕ Unit)) (x : S) :
        φ.Realize (Sum.elim (fun i => (a i : N)) fun _ => (x : N)) ↔
          φ.Realize (Sum.elim a fun _ => x) := by
      have := S.subtype.sameType (Sum.elim a fun _ => x) φ
      rw [Sum.comp_elim] at this
      exact this.symm
    obtain ⟨c, hc⟩ := hv.exists_realize j (a := fun i => (a i : N)) (Φ := Φ)
      (fun i => hS ▸ SetLike.mem_coe.2 (a i).2) fun s hs => by
        obtain ⟨x, hx⟩ := hΦ s hs
        exact ⟨x, fun φ hφ => (key φ x).2 (hx φ hφ)⟩
    exact ⟨⟨v c, hvS c⟩, fun φ hφ => (key φ _).1 (hc φ hφ)⟩
  · obtain ⟨j⟩ := hj hι
    exact hv.exists_equiv S hS j hab
  · -- the cardinality
    have h₁ : #S = #(Set.range v) := congrArg (fun X : Set N => #X) hS
    exact h₁.trans_le (mk_range_le.trans (mk_name_le hlam hL hκ hκ₂ hM hK))

/-- Every nonempty structure `M` has, for every infinite cardinal `lam` that is at least the
cardinality of the language and of `M`, an elementary extension with at most `2 ^ lam` elements that
is a `lam⁺`-monster model. -/
theorem exists_isMonster_mk_le_two_power {L : Language.{u, v}} (M : Type w) [L.Structure M]
    [Nonempty M] {lam : Cardinal.{max u v w}} (hlam : ℵ₀ ≤ lam) (hL : lift.{w} L.card ≤ lam)
    (hM : lift.{max u v} #M ≤ lam) :
    ∃ (𝕄 : Type max u v w) (_ : L.Structure 𝕄), Nonempty (M ↪ₑ[L] 𝕄) ∧
      L.IsMonster (Order.succ lam) 𝕄 ∧ #𝕄 ≤ 2 ^ lam := by
  refine exists_isMonster_mk_le M hlam hL ?_ ?_ (hM.trans (cantor lam).le)
  · rw [← power_mul, mul_eq_self hlam]
  · exact (ofNat_le_aleph0.trans hlam).trans (cantor lam).le

end FirstOrder.Language
