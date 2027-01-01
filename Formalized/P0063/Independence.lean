module

public import Formalized.P0063.Defs
public import Formalized.Common.NSOP1.Independence
import Formalized.Common.NSOP1.Coheir
import Formalized.Common.NSOP1.ForkingCalculus
import Formalized.Common.NSOP1.KimSets

/-!
# Independence in the sense of Kim-forking

The sets `A` and `B` are independent over `C` in this sense if no formula in the type of `A` over
`C ∪ B` Kim-forks over `C`. The library has a general theory of such relations
(`Formalized.Common.NSOP1.Independence`). By definition the formulas that Kim-fork over `C` form an
ideal, and so types have extensions that do not Kim-fork. This is true in every theory.

* `P0063.kimForkSmall`: the relation, as a notion of smallness for formulas.
* `P0063.indepOf_kimForkSmall_iff`, `P0063.isKimMorleySequenceOver_iff`: for tuples and sequences it
  agrees with `FirstOrder.Language.TypeKimForksOver` and
  `FirstOrder.Language.IsKimMorleySequenceOver`.
* `P0063.kimForkSmall_isInvariant`, `P0063.kimForkSmall_isIdealAt`: it is invariant under
  automorphisms, and the small formulas form an ideal.

Two lemmas show how the definition is related to forking and that it is not empty.

* `P0063.forks_of_kimForksOver`: a formula that Kim-forks over a small set also forks over it. So
  the theorem of this folder is trivial for theories that satisfy the existence axiom for forking.
* `P0063.kimDividesOver_equal`: the formula `x = b` Kim-divides over each small model that does not
  contain `b`.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Set FirstOrder FirstOrder.Language

namespace P0063

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {B C : Set 𝕄} {γ : Type u₁}

variable (L 𝕄) in
/-- A formula with parameters is small in this sense over `C` if it Kim-forks over `C`. -/
def kimForkSmall : SmallnessNotion L 𝕄 := fun C _ _ φ b => φ.KimForksOver b C

/-- If `φ(x; b)` Kim-divides, then it also Kim-divides with more variables. -/
theorem kimDividesOver_relabel_left {α : Type u₁} {α' : Type u₂} {β : Type u₃}
    {φ : L.Formula (α ⊕ β)} {b : β → 𝕄} (h : φ.KimDividesOver b C) (f : α → α') :
    (φ.relabel (Sum.map f id)).KimDividesOver b C := by
  obtain ⟨c, hc, hc₀, hno⟩ := h
  refine ⟨c, hc, hc₀, fun ⟨a, ha⟩ => hno ⟨a ∘ f, fun i => ?_⟩⟩
  have := ha i
  rwa [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id] at this

/-- For tuples, independence in this sense says that a type does not Kim-fork. -/
theorem indepOf_kimForkSmall_iff {a : γ → 𝕄} :
    IndepOf (kimForkSmall L 𝕄) C (range a) B ↔ ¬ L.TypeKimForksOver a (C ∪ B) C := by
  constructor
  · rintro h ⟨n, φ, b, hb, ha, r, K, ψ, d, hd, hφ⟩
    -- all formulas that occur depend only on one finite subtuple of the variables
    obtain ⟨k, f, φ', ψ', hf, hφ', hψ'⟩ := Formula.exists_fin_left'.{u, v, w} φ ψ
    have hext (x : Fin k → 𝕄) : Function.extend f x a ∘ f = x := funext (hf.extend_apply x _)
    refine h φ' (a ∘ f) b (fun i => ⟨f i, rfl⟩) hb ((hφ' 𝕄 a b).1 ha)
      ⟨r, K, ψ', d, fun l => ?_, fun x hx => ?_⟩
    · obtain ⟨c, hc, hc₀, hno⟩ := hd l
      refine ⟨c, hc, hc₀, fun ⟨x, hx⟩ => hno ⟨Function.extend f x a, fun i => ?_⟩⟩
      rw [hψ' l 𝕄, hext]
      exact hx i
    · obtain ⟨l, hl⟩ := hφ (Function.extend f x a) ((hφ' 𝕄 _ _).2 (by rwa [hext]))
      exact ⟨l, by simpa only [hext] using (hψ' l 𝕄 _ _).1 hl⟩
  · rintro h n m φ a' b ha' hb hφ ⟨r, K, ψ, d, hd, himp⟩
    choose f hf using ha'
    obtain rfl : a ∘ f = a' := funext hf
    have key {k : ℕ} (χ : L.Formula (Fin n ⊕ Fin k)) (x : γ → 𝕄) (y : Fin k → 𝕄) :
        (χ.relabel (Sum.map f id)).Realize (Sum.elim x y) ↔ χ.Realize (Sum.elim (x ∘ f) y) := by
      rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]
    exact h ⟨m, φ.relabel (Sum.map f id), b, hb, (key φ a b).2 hφ, r, K,
      fun l => (ψ l).relabel (Sum.map f id), d, fun l => kimDividesOver_relabel_left (hd l) f,
      fun x hx => (himp _ ((key φ x b).1 hx)).imp fun l hl => (key (ψ l) x (d l)).2 hl⟩

/-- A Morley sequence over `C` in the sense of Kim-forking is a sequence that is indiscernible over
`C` such that each member is independent over `C` from the members before it, in the sense of
Kim-forking. -/
theorem isKimMorleySequenceOver_iff {c : ℕ → γ → 𝕄} : L.IsKimMorleySequenceOver C c ↔
    L.IsIndiscernibleSeq C c ∧
      ∀ i, IndepOf (kimForkSmall L 𝕄) C (range (c i)) (entries c (Iio i)) := by
  have (i : ℕ) : {x | ∃ j < i, ∃ k, x = c j k} = entries c (Iio i) := by
    ext x
    simp [mem_entries, eq_comm]
  simp only [IsKimMorleySequenceOver, indepOf_kimForkSmall_iff, this]

theorem kimForkSmall_isInvariant : (kimForkSmall L 𝕄).IsInvariant := by
  rintro σ C n m φ b ⟨r, K, ψ, d, hd, himp⟩
  refine ⟨r, K, ψ, fun l => σ ∘ d l, fun l => kimSmallSet_isInvariant σ C _ _ (hd l),
    fun a ha => ?_⟩
  obtain ⟨l, hl⟩ := himp (σ.symm ∘ a) ((Equiv.realize_sumElim_symm _ _ _).2 ha)
  exact ⟨l, (Equiv.realize_sumElim_symm _ _ _).1 hl⟩

/-- The formulas that Kim-fork over `C` form an ideal. -/
theorem kimForkSmall_isIdealAt (C : Set 𝕄) : (kimForkSmall L 𝕄).IsIdealAt C := by
  intro n m φ b r N K ψ f d hd h
  choose r' K' ψ' d' hd' h' using hd
  let e := (Fintype.equivFin (Σ l, Fin (r' l))).symm
  refine ⟨_, fun i => K' (e i).1 (e i).2,
    fun i => (ψ' (e i).1 (e i).2).relabel (Sum.map (f (e i).1) id), fun i => d' (e i).1 (e i).2,
    fun i => kimDividesOver_relabel_left (hd' _ _) _, fun a ha => ?_⟩
  obtain ⟨l, hl⟩ := h a ha
  obtain ⟨j, hj⟩ := h' l _ hl
  have key (p : Σ l, Fin (r' l)) (hp : (ψ' p.1 p.2).Realize (Sum.elim (a ∘ f p.1) (d' p.1 p.2))) :
      ((ψ' p.1 p.2).relabel (Sum.map (f p.1) id)).Realize (Sum.elim a (d' p.1 p.2)) := by
    rwa [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]
  obtain ⟨i, hi⟩ := e.surjective ⟨l, j⟩
  exact ⟨i, key (e i) (hi ▸ hj)⟩

/-! ### Comparison with forking, and an example -/

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ C]

include κ

/-- A formula that Kim-forks over a small set also forks over this set. -/
theorem forks_of_kimForksOver {n m : ℕ} {φ : L.Formula (Fin n ⊕ Fin m)} {b : Fin m → 𝕄}
    (h : φ.KimForksOver b C) : φ.Forks b C := by
  obtain ⟨r, K, ψ, d, hd, himp⟩ := h
  refine forks_iff_exists_divides.2 ⟨r, K, ψ, d, fun l => ?_, himp⟩
  obtain ⟨c, hc, hc₀, hno⟩ := hd l
  exact divides_iff_exists_isIndiscernibleSeq.2 ⟨c, hc.1, hc₀, hno⟩

/-- If the element `b` does not belong to the small model `C`, then the formula `x = b` Kim-divides
over `C`. -/
theorem kimDividesOver_equal [IsModelSet L C] {b : 𝕄} (hb : b ∉ C) :
    ((Term.var (Sum.inl 0)).equal (Term.var (Sum.inr 0)) : L.Formula (Fin 1 ⊕ Fin 1)).KimDividesOver
      (fun _ => b) C := by
  obtain ⟨c, hc, hc₀⟩ := FirstOrder.Language.exists_isCoheirSeq L C fun _ : Fin 1 => b
  refine ⟨c, isMorleySequenceOver_iff.2 ⟨hc.isIndiscernibleSeq, fun i =>
    (hc.coheirIndep i).forkIndep⟩, hc₀, fun ⟨a, ha⟩ => hb ?_⟩
  simp only [Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr] at ha
  -- all members of the sequence are equal to `b`, and so `b` belongs to `C`
  have h₁ : c 1 0 = c 0 0 := (ha 1).symm.trans (ha 0)
  obtain ⟨a', ha', h⟩ := (hc.coheirIndep 1).exists_realize
    ((Term.var (Sum.inl 0)).equal (Term.var (Sum.inr 0)) : L.Formula (Fin 1 ⊕ Fin 1))
    (a := c 1) (b := c 0) (fun i => mem_range_self i)
    (fun i => .inr (apply_mem_entries (show 0 ∈ Iio 1 from Nat.zero_lt_one) i))
    (by simpa [Formula.realize_equal] using h₁)
  have h₂ : a' 0 = c 0 0 := by simpa [Formula.realize_equal] using h
  have h₃ : a' 0 = b := h₂.trans (congr_fun hc₀ 0)
  exact h₃ ▸ ha' 0

end P0063
