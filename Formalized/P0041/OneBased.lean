module

public import Formalized.P0041.Constant
public import Formalized.P0041.Free
public import Formalized.P0041.NotEliminable
import Formalized.Common.Coherence

/-!
# The theory is 1-based

We keep the assumptions of `Formalized.P0041.Basic`. Let `A` and `B` be small sets of
hyperimaginaries, and let `S` and `Q` be supports of `A` and of `B` as in `P0041.exists_support`.

* `P0041.fixesAll_bdd_inter_bdd_iff`: the automorphisms that fix all members of `bdd A ∩ bdd B` are
  those that fix `S ∩ Q` and preserve the positions.
* `P0041.exists_coherent`: every indiscernible sequence of copies of `B` is given by a coherent
  sequence of automorphisms.
* `P0041.isOneBased`: `A` and `B` are independent over `bdd A ∩ bdd B`. First some automorphism over
  `B` moves `S` to a set `S'` whose intersection with the support of a given set `B' ⊇ B` is
  `S ∩ Q`. Then `P0041.exists_constant` shows that the type of the new copy of `A` over `B'` does
  not divide over `bdd A ∩ bdd B`.
* `P0041.exists_not_independent_self`: some sets are not independent.
-/

@[expose] public noncomputable section

namespace P0041

open Cardinal FirstOrder Language Rounded

variable {P : Type} [NormedAddCommGroup P] {G : ℕ → Type} [∀ k, AddCommGroup (G k)]
  {R : Rounding P G} {𝕄 : Type 1} [R.lang.Structure 𝕄] {F : R.Frame 𝕄}
  {A B : Set (Hyperimaginary.{0, 0, 1, 0} R.lang 𝕄)}

/-! ### The common part of two bounded closures -/

/-- The positions lie in the bounded closure of every set. -/
theorem posClass_mem_bdd (hF : IsBig F) (A : Set (Hyperimaginary.{0, 0, 1, 0} R.lang 𝕄)) (x : 𝕄) :
    posClass hF x ∈ bdd A := by
  choose f hf using fun p : Set.range F.pos => p.2
  refine small_subset.{0} (s := Set.range fun p => posClass hF (f p)) ?_
  rintro _ ⟨τ, -, rfl⟩
  exact ⟨⟨F.pos (τ x), _, rfl⟩, (posClass_eq_iff hF).2 (hf ⟨F.pos (τ x), _, rfl⟩)⟩

/-- Elements with finitely many conjugates over `A` lie in the bounded closure of `A`. -/
theorem ofElem_mem_bdd {x : 𝕄}
    (h : {y | ∃ τ : 𝕄 ≃[R.lang] 𝕄, FixesAll τ A ∧ τ x = y}.Finite) :
    (Hyperimaginary.ofElem x : Hyperimaginary.{0, 0, 1, 0} R.lang 𝕄) ∈ bdd A := by
  have := (h.image (Hyperimaginary.ofElem (L := R.lang) (M := 𝕄))).to_subtype
  refine small_subset.{0} (s := Hyperimaginary.ofElem (L := R.lang) (M := 𝕄) ''
    {y | ∃ τ : 𝕄 ≃[R.lang] 𝕄, FixesAll τ A ∧ τ x = y}) ?_
  rintro _ ⟨τ, hτ, rfl⟩
  exact ⟨τ x, ⟨τ, hτ, rfl⟩, rfl⟩

variable [ProperSpace P] [Nonempty 𝕄] [𝕄 ⊨ R.theory]

/-- **The common part of two bounded closures.** Let `S` be a small closed set such that `Fix F S`
fixes `A` and the elements of `S` have only finitely many conjugates over `A`; let `Q` be such a set
for `B`. An automorphism fixes the hyperimaginaries that lie in both bounded closures if and only if
it fixes the elements of `S ∩ Q` and preserves the positions. -/
theorem fixesAll_bdd_inter_bdd_iff (hF : IsBig F) {S Q : Set 𝕄} [Small.{0} S] [Small.{0} Q]
    (hS : F.Closed S) (hQ : F.Closed Q) (hSA : ∀ σ ∈ Fix F S, FixesAll σ A)
    (hQB : ∀ σ ∈ Fix F Q, FixesAll σ B)
    (hS' : ∀ x ∈ S, {y | ∃ τ : 𝕄 ≃[R.lang] 𝕄, FixesAll τ A ∧ τ x = y}.Finite)
    (hQ' : ∀ x ∈ Q, {y | ∃ τ : 𝕄 ≃[R.lang] 𝕄, FixesAll τ B ∧ τ x = y}.Finite)
    (σ : 𝕄 ≃[R.lang] 𝕄) : FixesAll σ (bdd A ∩ bdd B) ↔ σ ∈ Fix F (S ∩ Q) := by
  constructor
  · intro h
    refine ⟨fun x hx => Hyperimaginary.ofElem_inj.1
      (h _ ⟨ofElem_mem_bdd (hS' x hx.1), ofElem_mem_bdd (hQ' x hx.2)⟩), ?_⟩
    exact hF.pos_eq ((map_posClass_eq_iff hF).1
      (h _ ⟨posClass_mem_bdd hF A (Classical.arbitrary 𝕄), posClass_mem_bdd hF B _⟩))
  · rintro hσ e ⟨heA, heB⟩
    refine map_eq_of_inter hF hS hQ (map_eq_of_small hF hS ?_) (map_eq_of_small hF hQ ?_) σ hσ
    · have : Small.{0} {e' | ∃ τ : 𝕄 ≃[R.lang] 𝕄, FixesAll τ A ∧ e.map τ = e'} := heA
      exact small_subset.{0} (s := {e' | ∃ τ : 𝕄 ≃[R.lang] 𝕄, FixesAll τ A ∧ e.map τ = e'})
        fun e' ⟨τ, hτ, h⟩ => ⟨τ, hSA τ hτ, h⟩
    · have : Small.{0} {e' | ∃ τ : 𝕄 ≃[R.lang] 𝕄, FixesAll τ B ∧ e.map τ = e'} := heB
      exact small_subset.{0} (s := {e' | ∃ τ : 𝕄 ≃[R.lang] 𝕄, FixesAll τ B ∧ e.map τ = e'})
        fun e' ⟨τ, hτ, h⟩ => ⟨τ, hQB τ hτ, h⟩

/-! ### Indiscernible sequences -/

section TypeDefinable

variable {L : Language.{0, 0}} {M : Type 1} [L.Structure M] {J : Type*} {C : Set M}

/-- Conditions that are type-definable for every `i` are together type-definable. -/
theorem typeDefinable_forall {γ : Sort*} {p : γ → (J → M) → Prop}
    (h : ∀ i, C.TypeDefinable L {x | p i x}) : C.TypeDefinable L {x | ∀ i, p i x} :=
  Set.typeDefinable_iff_forall_mem.2 fun x hx i =>
    Set.typeDefinable_iff_forall_mem.1 (h i) x fun Y hY hXY => hx Y hY fun _ hy => hXY (hy i)

/-- If two conditions are type-definable, then so is their conjunction. -/
theorem typeDefinable_and {p q : (J → M) → Prop} (hp : C.TypeDefinable L {x | p x})
    (hq : C.TypeDefinable L {x | q x}) : C.TypeDefinable L {x | p x ∧ q x} :=
  hp.inter hq

/-- "The members `i` and `j` of a tuple are different" is definable without parameters. -/
theorem definable_apply_ne (i j : J) : C.Definable L {x : J → M | x i ≠ x j} := by
  have : (∅ : Set M).Definable L {x : J → M | x i = x j} := by
    rw [Set.empty_definable_iff]
    refine ⟨(Term.var i).equal (Term.var j), ?_⟩
    ext x
    refine Iff.trans ?_ (Formula.realize_equal ..).symm
    exact Iff.rfl
  exact this.compl.mono (Set.empty_subset C)

end TypeDefinable

omit [ProperSpace P] [Nonempty 𝕄] [𝕄 ⊨ R.theory] in
/-- **Coherent sequences of automorphisms.** Let `A` be a set of hyperimaginaries whose
automorphisms are those in `Fix F D`, and let `Q ⊇ D` be a small set that contains representatives
of the members of `B`. Every sequence of copies of `B` that is indiscernible over `A` is given by a
sequence `ρ` of automorphisms in `Fix F D` that is coherent on `Q`: if `ρ m x = ρ n y` for `m ≠ n`
and `x, y ∈ Q`, then `x = y`. -/
theorem exists_coherent (hF : IsBig F) {D Q : Set 𝕄} [Small.{0} Q] (hDQ : D ⊆ Q) {o : 𝕄}
    (ho : o ∈ Q) (hA : ∀ σ, FixesAll σ A ↔ σ ∈ Fix F D) (hB : ∀ e ∈ B, ∀ i, e.rep i ∈ Q)
    {b : ℕ → B → Hyperimaginary.{0, 0, 1, 0} R.lang 𝕄} (hb₀ : ∀ e, b 0 e = e)
    (hb : IndiscernibleOver A b) :
    ∃ ρ : ℕ → 𝕄 ≃[R.lang] 𝕄, (∀ n, ρ n ∈ Fix F D) ∧ (∀ n (e : B), e.1.map (ρ n) = b n e) ∧
      ∀ m n, m ≠ n → ∀ x ∈ Q, ∀ y ∈ Q, ρ m x = ρ n y → x = y := by
  classical
  have : Small.{0} D := small_subset hDQ
  -- automorphisms that map the first member of the sequence to the others
  have h₀ (n : ℕ) : ∃ ρ ∈ Fix F D, ∀ e : B, e.1.map ρ = b n e := by
    obtain ⟨ρ, hρ, h⟩ := hb 1 (Fin.valOrderEmb 1)
      (OrderEmbedding.ofStrictMono (fun _ : Fin 1 => n) (Subsingleton.strictMono _))
    exact ⟨ρ, (hA ρ).1 hρ, fun e => (congrArg _ (hb₀ e)).symm.trans (h 0 e)⟩
  choose ρ₀ hρ₀ hρb using h₀
  let C : Set 𝕄 := Q ∪ ⋃ n, ρ₀ n '' Q
  -- the conditions on the values `x (n, q) = ρ n q`
  let X : ℕ × Finset (Q × Q) → Set (ℕ × Q → 𝕄) := fun N => {x | ∀ n, n < N.1 →
    R.lang.SameTypeOver D (fun q : Q => (q : 𝕄)) (fun q => x (n, q)) ∧
    (posSort hF).rel (fun _ => o) (fun _ => x (n, ⟨o, ho⟩)) ∧
    (∀ e : B, e.1.sort.rel (ρ₀ n ∘ e.1.rep) fun i => x (n, ⟨e.1.rep i, hB e e.2 i⟩)) ∧
    ∀ m, m < N.1 → m ≠ n → ∀ p ∈ N.2, x (m, p.1) = x (n, p.2) → p.1 = p.2}
  have hX (N) : C.TypeDefinable R.lang (X N) := by
    refine typeDefinable_forall fun n => typeDefinable_forall fun _ => typeDefinable_and ?_ <|
      typeDefinable_and ?_ <| typeDefinable_and (typeDefinable_forall fun e => ?_) <|
        typeDefinable_forall fun m => typeDefinable_forall fun _ => typeDefinable_forall fun _ =>
          typeDefinable_forall fun p => typeDefinable_forall fun _ => ?_
    · exact ((Set.typeDefinable_setOf_sameTypeOver _).preimage_comp fun q : Q => (n, q)).mono
        (hDQ.trans Set.subset_union_left)
    · refine (((posSort hF).typeDefinable_rel_left fun _ => o).preimage_comp
        fun _ => (n, (⟨o, ho⟩ : Q))).mono ?_
      rintro _ ⟨-, rfl⟩
      exact .inl ho
    · refine ((e.1.sort.typeDefinable_rel_left (ρ₀ n ∘ e.1.rep)).preimage_comp
        fun i => (n, (⟨e.1.rep i, hB e e.2 i⟩ : Q))).mono ?_
      rintro _ ⟨i, rfl⟩
      exact .inr (Set.mem_iUnion.2 ⟨n, _, hB e e.2 i, rfl⟩)
    · by_cases h : p.1 = p.2
      · simp only [h, implies_true]
        exact Set.definable_univ.typeDefinable
      · simp only [h, imp_false]
        exact (definable_apply_ne _ _).typeDefinable
  have hfin (N) : (X N).Nonempty := by
    obtain ⟨N, Φ⟩ := N
    obtain ⟨u, hu⟩ := exists_orderEmbedding_coherent (fun n (q : Q) => ρ₀ n q)
      (fun n => (ρ₀ n).injective.comp Subtype.val_injective) Φ N
    obtain ⟨σ, hσ, hσb⟩ := hb N u (Fin.valOrderEmb N)
    let x : ℕ × Q → 𝕄 := fun z => if h : z.1 < N then σ (ρ₀ (u ⟨z.1, h⟩) z.2) else z.2
    have hx (n) (hn : n < N) (q : Q) : x (n, q) = σ (ρ₀ (u ⟨n, hn⟩) q) := dite_eq_left hn
    refine ⟨x, fun n hn => ?_⟩
    have hτ : σ.comp (ρ₀ (u ⟨n, hn⟩)) ∈ Fix F D := comp_mem_fix ((hA σ).1 hσ) (hρ₀ _)
    simp only [hx n hn]
    refine ⟨Language.Equiv.sameTypeOver _ hτ.1 _, (hτ.2 o).symm, fun e => ?_,
      fun m hm hmn p hp h => ?_⟩
    · refine Hyperimaginary.of_eq_of.1 ((Hyperimaginary.map_eq_of _ _).symm.trans ?_)
      refine Eq.trans ?_ (Hyperimaginary.map_eq_of (σ.comp (ρ₀ (u ⟨n, hn⟩))) e.1)
      rw [← Hyperimaginary.map_map, hρb, hρb, hσb]
      rfl
    · rw [hx m hm] at h
      exact hu ⟨m, hm⟩ ⟨n, hn⟩ (fun h' => hmn (congrArg Fin.val h')) p hp (σ.injective h)
  have hκ : ℵ₀ ≤ univ.{0, 1} := aleph0_lt_univ.le
  obtain ⟨x, hx⟩ := hF.isMonster.isSaturated.iInter_nonempty_of_typeDefinable hκ (mk_lt_univ C)
    (lift_mk_lt_lift_univ (ℕ × Q)) hX fun s => by
      refine (hfin (s.sup Prod.fst, s.sup Prod.snd)).mono fun x hx => Set.mem_iInter₂.2 ?_
      intro N hN n hn
      have h₁ : N.1 ≤ s.sup Prod.fst := Finset.le_sup (f := Prod.fst) hN
      have h₂ : N.2 ≤ s.sup Prod.snd := Finset.le_sup (f := Prod.snd) hN
      have h := hx n (hn.trans_le h₁)
      exact ⟨h.1, h.2.1, h.2.2.1, fun m hm hmn p hp => h.2.2.2 m (hm.trans_le h₁) hmn p (h₂ hp)⟩
  replace hx (N) : x ∈ X N := Set.mem_iInter.1 hx N
  have h₁ (n : ℕ) : ∃ ρ ∈ Fix F D, ∀ q : Q, ρ q = x (n, q) := by
    have h := hx (n + 1, ∅) n n.lt_succ_self
    obtain ⟨ρ, hρ, hρ'⟩ := (hF.isMonster.sameTypeOver_iff hκ (mk_lt_univ D)
      (lift_mk_lt_lift_univ Q)).1 h.1
    exact ⟨ρ, ⟨hρ, hF.pos_eq (x₀ := o) ((congrArg F.pos (hρ' ⟨o, ho⟩)).trans h.2.1.symm)⟩, hρ'⟩
  choose ρ hρ hρ' using h₁
  refine ⟨ρ, hρ, fun n e => ?_, fun m n hmn q hq q' hq' h => ?_⟩
  · have h := (hx (n + 1, ∅) n n.lt_succ_self).2.2.1 e
    rw [← hρb, Hyperimaginary.map_eq_of (ρ₀ n), Hyperimaginary.of_eq_of.2 h,
      Hyperimaginary.map_eq_of]
    exact congrArg _ (funext fun i => hρ' n ⟨e.1.rep i, hB e e.2 i⟩)
  · have h' := (hx (max m n + 1, {(⟨q, hq⟩, ⟨q', hq'⟩)}) n (by dsimp only; omega)).2.2.2 m
      (by dsimp only; omega) hmn _ (Finset.mem_singleton_self _)
    exact congrArg Subtype.val (h' (by rw [← hρ', ← hρ']; exact h))

/-! ### Independence -/

/-- **The monster models of the theory are 1-based.** -/
theorem isOneBased (hF : IsBig F) : IsOneBased.{0, 0, 1, 0} R.lang 𝕄 := by
  intro A B _ _ B' _ hBB'
  obtain ⟨S, _, hS, hSA, hS'⟩ := exists_support hF A
  obtain ⟨Q₀, _, hQ₀, hQB, hQ'⟩ := exists_support hF B
  have hbase := fixesAll_bdd_inter_bdd_iff hF hS hQ₀ hSA hQB hS' hQ'
  -- a support of `B'` that contains the one of `B`
  let o : 𝕄 := Classical.arbitrary 𝕄
  let Q : Set 𝕄 := Q₀ ∪ F.gen (insert o (⋃ e : B', Set.range e.1.rep))
  have hQ : F.Closed Q := hQ₀.union (F.closed_gen _)
  have ho : o ∈ Q := .inr (F.subset_gen _ (Set.mem_insert _ _))
  have hB'Q (e) (he : e ∈ B') (i) : e.rep i ∈ Q := .inr (F.subset_gen _
    (Set.mem_insert_of_mem _ (Set.mem_iUnion.2 ⟨⟨e, he⟩, Set.mem_range_self i⟩)))
  -- `σ` moves the support of `A` away from the one of `B'`
  obtain ⟨σ, hσ, hσ₀, hσ'⟩ := exists_free hF hQ₀ (hS.union hQ)
    (Set.subset_union_left.trans Set.subset_union_right) ⟨o, .inr ho⟩ 0 fun _ => rfl
  replace hσ : σ ∈ Fix F Q₀ := ⟨hσ, fun x => by rw [hσ₀, add_zero]⟩
  have hSQ : σ '' S ∩ Q = S ∩ Q₀ := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      by_cases hx' : x ∈ Q₀
      · rw [hσ.1 x hx']
        exact ⟨hx, hx'⟩
      · exact ((hσ' x (.inl hx) hx').1 (.inr hy)).elim
    · rintro ⟨hy, hy'⟩
      exact ⟨⟨y, hy, hσ.1 y hy'⟩, .inl hy'⟩
  refine ⟨σ, fixesAll_union.2 ⟨(hbase σ).2 (fix_anti Set.inter_subset_right hσ), hQB σ hσ⟩,
    fun b hb₀ hb => ?_⟩
  obtain ⟨ρ, hρ, hρb, hcoh⟩ := exists_coherent hF
    (Set.inter_subset_right.trans Set.subset_union_left) ho hbase hB'Q hb₀ hb
  obtain ⟨τ, hτρ, hτ⟩ := exists_constant hF (hS.image (hF.fits.embeds_equiv σ)) hQ ρ
    (fun n => hSQ ▸ hρ n) hcoh
  have hτ₀ (n : ℕ) : ∀ x, F.pos (τ n x) = F.pos x :=
    hF.pos_eq (x₀ := o) (by rw [hτρ n o ho, (hρ n).2])
  refine ⟨τ, fun n => ⟨(hbase _).2 ⟨fun x hx => ?_, hτ₀ n⟩, fun e => ?_, ?_⟩⟩
  · rw [hτρ n x (.inl hx.2), (hρ n).1 x hx]
  · rw [← hρb]
    exact Hyperimaginary.map_congr fun i => hτρ n _ (hB'Q e e.2 i)
  · rintro _ ⟨e, he, rfl⟩
    rw [Hyperimaginary.map_map, Hyperimaginary.map_map]
    refine map_eq_map_of_eqOn (fun g hg => hSA g hg e he) (fun x => ?_) (fun x => ?_) fun x hx => ?_
    · rw [Language.Equiv.comp_apply, hτ₀, hσ.2]
    · rw [Language.Equiv.comp_apply, hτ₀, hσ.2]
    · rw [Language.Equiv.comp_apply, Language.Equiv.comp_apply, hτ n _ ⟨x, hx, rfl⟩]

/-- Independence is not a trivial relation: some element of the monster model is not independent of
itself over the empty set. -/
theorem exists_not_independent_self (hF : IsBig F) :
    ∃ e : Hyperimaginary.{0, 0, 1, 0} R.lang 𝕄, ¬Independent {e} ∅ {e} := by
  -- a sequence of different elements that all have the same position and no arrows
  obtain ⟨j, hj, -⟩ := Rounding.Frame.exists_embeds hF.isMonster.isSaturated aleph0_lt_univ.le
    hF.fits (R.trivialFrame ℕ) (lift_mk_lt_lift_univ.{0} ℕ) (lift_mk_lt_lift_univ.{0} Empty)
    (f := Empty.elim) (a := Empty.elim) ⟨nofun, nofun, nofun, nofun⟩
  refine ⟨.ofElem (j 0), fun h => ?_⟩
  obtain ⟨σ, hσ, h⟩ := h {.ofElem (j 0)} inferInstance subset_rfl
  -- the sequence is indiscernible
  obtain ⟨τ, hτ⟩ := h (fun n _ => .ofElem (j n)) (fun e => e.2.symm) fun n i i' => by
    have hi (i : Fin n ↪o ℕ) : (R.trivialFrame (Fin n)).Embeds F (j ∘ i) :=
      hj.trans ⟨i.injective, fun _ _ => rfl, fun _ _ => Iff.rfl, fun _ _ _ _ => rfl⟩
    obtain ⟨ρ, hρ⟩ := ((hi i).alike (hi i')).exists_equiv hF.isMonster hF.fits
      (lift_mk_lt_lift_univ.{0} (Fin n))
    exact ⟨ρ, nofun, fun m _ => congrArg Hyperimaginary.ofElem (hρ m)⟩
  -- so its members `j 0` and `j 1` are equal
  have he := (hτ 1).2.2 _ ⟨_, rfl, hσ _ (.inr rfl)⟩
  rw [(hτ 1).2.1 ⟨_, rfl⟩, (hτ 0).2.1 ⟨_, rfl⟩, Hyperimaginary.ofElem_inj] at he
  exact one_ne_zero (hj.injective he)

end P0041
