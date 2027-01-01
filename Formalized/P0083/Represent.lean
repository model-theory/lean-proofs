module

public import Formalized.P0083.Data

/-!
# P0083: every small model comes from data

Every structure in the class of cardinality at most `|Λ|` is isomorphic to `𝒟.El` for some data `𝒟`
(`P0083.exists_data`), and every strong extension of `𝒟.El` of cardinality at most `|Λ|` comes from
an extension of the data (`P0083.exists_ext`).

The definition of the class prescribes a value for every reading in a set `R`, and says that at
every column all but finitely many rows have their prescribed value. If there are at most `|Λ|`
rows, then `R` can be chosen such that all prescribed values are `0`. This is the definition of the
models in the paper on P0083: every mark has a *finitary* family of readings
(`P0083.exists_finitary`, `P0083.mem_iff_exists_finitary`).
-/

@[expose] public section

universe u

namespace P0083

open FirstOrder FirstOrder.Language Cardinal
open scoped symmDiff

variable {Λ : Type u} [HasKinds Λ] [DecidableEq Λ]

/-! ### Finitary families and constant readings -/

section Readings

variable {P : Type u} [(Lang Λ).Structure P]

/-- In a structure of the class of cardinality at most `|Λ|`, every mark `a` has a *finitary*
family: readings `e x` with mark `a`, one for every row `x`, such that at every column all but
finitely many of them have the value `0`. -/
theorem exists_finitary (hP : #P ≤ #Λ) (h : Mem Λ P) {a : P} {ν : Kind Λ} (ha : Is Λ (.mark ν) a) :
    ∃ e : P → P, (∀ x, Is Λ .row x → IsRd Λ (e x) x a) ∧
      ∀ i u, IsCol Λ i a u → {x | Is Λ .row x ∧ Val Λ (e x) i}.Finite := by
  classical
  obtain ⟨hF, R, Q, hRQ⟩ := h
  obtain ⟨ζ⟩ : Nonempty (P ↪ Λ) := hP
  have h1 : ∀ x : P, ∃ r, Is Λ .row x → r ∈ R ∧ IsRd Λ r x a := by
    intro x
    by_cases hx : Is Λ .row x
    · obtain ⟨r, hr⟩ := hRQ.exists_rd x trivial hx a trivial ν ha
      exact ⟨r, fun _ => hr⟩
    · exact ⟨x, fun h => (hx h).elim⟩
  choose r hr using h1
  refine ⟨fun x => if r x ∈ Q then act {ζ x} (r x) else r x, fun x hx => ?_, fun i u hi => ?_⟩
  · dsimp only
    split
    · exact hF.act_rd _ trivial _ _ (hr x hx).2 _
    · exact (hr x hx).2
  · refine ((hRQ.finite i trivial a u hi).union
      (Set.Subsingleton.finite (s := {x | ζ x = u}) ?_)).subset ?_
    · intro x hx y hy
      exact ζ.injective (hx.trans hy.symm)
    · rintro x ⟨hx, hv⟩
      by_cases h2 : Val Λ (r x) i ↔ r x ∈ Q
      · right
        by_cases h3 : r x ∈ Q
        · simp only [h3, ite_true] at hv
          rw [hF.val_act _ trivial _ trivial _ _ _ (hr x hx).2 hi, gam_singleton] at hv
          have : ζ x = u := by grind
          exact this
        · simp only [h3, ite_false] at hv
          exact (h3 (h2.1 hv)).elim
      · left
        exact ⟨r x, (hr x hx).1, (hr x hx).2, h2⟩

/-- For structures of cardinality at most `|Λ|`, the definition of the class agrees with the one in
the paper on P0083: every mark has a finitary family. -/
theorem mem_iff_exists_finitary (hP : #P ≤ #Λ) :
    Mem Λ P ↔ FrameOn (⊤ : (Lang Λ).Substructure P) ∧ ∀ a ν, Is Λ (.mark ν) a →
      ∃ e : P → P, (∀ x, Is Λ .row x → IsRd Λ (e x) x a) ∧
        ∀ i u, IsCol Λ i a u → {x | Is Λ .row x ∧ Val Λ (e x) i}.Finite := by
  refine ⟨fun h => ⟨h.1, fun a ν ha => exists_finitary hP h ha⟩, fun ⟨hF, h⟩ => ?_⟩
  choose e he he' using h
  refine ⟨hF, {y | ∃ x a ν ha, Is Λ .row x ∧ y = e a ν ha x}, ∅, fun _ _ => trivial, ?_, ?_, ?_⟩
  · intro x _ hx a _ ν ha
    exact ⟨_, ⟨x, a, ν, ha, hx, rfl⟩, he a ν ha x hx⟩
  · intro i _ a u hi
    obtain ⟨ν, ha⟩ := hF.exists_kind_of_isCol trivial hi
    refine (he' a ν ha i u hi).subset ?_
    rintro x ⟨_, ⟨x', a', ν', ha', hx', rfl⟩, h1, h2⟩
    have h3 := he a' ν' ha' x' hx'
    obtain rfl : x' = x := h3.2.1.symm.trans h1.2.1
    obtain rfl : a' = a := h3.2.2.symm.trans h1.2.2
    obtain rfl : ν' = ν := by simpa using hF.sort_unique trivial ha' ha
    exact ⟨hx', by simpa using h2⟩
  · intro a _ a' _ ν _ _ _
    simp

/-- A new row `x` has, at every mark `a` of a strong substructure `M`, a reading that is constant on
the columns of `M`. Its value is `1` if and only if `x` selects `a`. -/
theorem Strong.exists_const [Infinite Λ] {M : (Lang Λ).Substructure P} (hM : Strong M) {x a : P}
    (hx : x ∉ M) (hxr : Is Λ .row x) (ha : a ∈ M) {ν : Kind Λ} (hν : Is Λ (.mark ν) a) :
    ∃ e, IsRd Λ e x a ∧ ∀ i ∈ M, ∀ u, IsCol Λ i a u → (Val Λ e i ↔ Sel M x a) := by
  obtain ⟨e, -, he, b, hb⟩ := hM.const x trivial hx hxr a ha ν hν
  refine ⟨e, he, fun i hi u hu => (hb i hi u hu).trans ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact ⟨e, trivial, he, fun i hi u hu => (hb i hi u hu).2 h⟩
  · obtain ⟨e', -, he', h'⟩ := h
    exact (hM.mem.1.const_unique hM.frame le_top ha hν trivial trivial he he' hb
      (b' := True) (fun i hi u hu => iff_true_intro (h' i hi u hu))).1.2 trivial

end Readings

/-! ### Isomorphisms from data -/

namespace Data

variable {𝒟 : Data Λ} {P : Type u} [(Lang Λ).Structure P]

/-- Let `P` be a frame whose marks, rows and columns are enumerated by `mA`, `mX` and `mI`, and
suppose that there are readings `bas x a` with row `mX x` and mark `mA a` that have the values
`𝒟.base x i`. Then `P` is isomorphic to the structure given by `𝒟`. -/
theorem exists_equiv (hP : FrameOn (⊤ : (Lang Λ).Substructure P)) (mA : 𝒟.A → P) (mX : 𝒟.X → P)
    (mI : 𝒟.I → P) (bas : 𝒟.X → 𝒟.A → P) (hA : Function.Injective mA) (hX : Function.Injective mX)
    (hI : Function.Injective mI) (hA' : ∀ p ν, Is Λ (.mark ν) p → p ∈ Set.range mA)
    (hX' : ∀ p, Is Λ .row p → p ∈ Set.range mX) (hI' : ∀ p u, Is Λ (.col u) p → p ∈ Set.range mI)
    (kA : ∀ a, Is Λ (.mark (𝒟.kind a)) (mA a)) (kX : ∀ x, Is Λ .row (mX x))
    (kI : ∀ i, IsCol Λ (mI i) (mA (𝒟.mark i)) (𝒟.idx i))
    (kR : ∀ x a, IsRd Λ (bas x a) (mX x) (mA a))
    (kV : ∀ x i, Val Λ (bas x (𝒟.mark i)) (mI i) ↔ 𝒟.base x i) :
    ∃ φ : 𝒟.El ≃[Lang Λ] P, (∀ a, φ (.mark a) = mA a) ∧ (∀ x, φ (.row x) = mX x) ∧
      (∀ i, φ (.col i) = mI i) ∧ ∀ x a g, φ (.rd x a g) = act g (bas x a) := by
  let f : 𝒟.El → P
    | .mark a => mA a
    | .row x => mX x
    | .col i => mI i
    | .rd x a g => act g (bas x a)
  have kR' : ∀ x a g, IsRd Λ (act g (bas x a)) (mX x) (mA a) := fun x a g =>
    hP.act_rd _ trivial _ _ (kR x a) g
  have huniq : ∀ {p s s'}, Is Λ s p → Is Λ s' p → s = s' := fun h h' =>
    hP.sort_unique (trivial : _ ∈ (⊤ : (Lang Λ).Substructure P)) h h'
  -- the sorts
  have hs : ∀ s y, Is Λ s (f y) ↔ Is Λ s y := by
    rintro s (a | x | i | ⟨x, a, g⟩)
    · rw [El.is_mark]
      exact ⟨fun h => huniq h (kA a), fun h => h ▸ kA a⟩
    · rw [El.is_row]
      exact ⟨fun h => huniq h (kX x), fun h => h ▸ kX x⟩
    · rw [El.is_col]
      exact ⟨fun h => huniq h (kI i).1, fun h => h ▸ (kI i).1⟩
    · rw [El.is_rd]
      exact ⟨fun h => huniq h (kR' x a g).1, fun h => h ▸ (kR' x a g).1⟩
  have hempty : ∀ e, Is Λ .rd e → act ∅ e = e := fun e he => (hP.act_free e trivial he ∅).2 rfl
  -- the map is injective: readings with the same row and mark differ by a group element
  have hrd : ∀ x a (g g' : Finset Λ), act g (bas x a) = act g' (bas x a) → g = g' := by
    intro x a g g' h
    have h1 : act (g' ∆ g) (bas x a) = bas x a := by
      rw [← hP.act_act _ trivial, h, hP.act_act _ trivial, symmDiff_self]
      exact hempty _ (kR x a).1
    exact (symmDiff_eq_bot.1 ((hP.act_free _ trivial (kR x a).1 _).1 h1)).symm
  have hf : Function.Injective f := by
    intro y y' h
    have h1 : ∀ s, Is Λ s y ↔ Is Λ s y' := fun s => by rw [← hs, h, hs]
    rcases y with a | x | i | ⟨x, a, g⟩ <;> rcases y' with a' | x' | i' | ⟨x', a', g'⟩ <;>
      simp at h1
    · exact congrArg _ (hA h)
    · exact congrArg _ (hX h)
    · exact congrArg _ (hI h)
    · have h2 : act g (bas x a) = act g' (bas x' a') := h
      obtain rfl : x = x' := hX (by rw [← (kR' x a g).2.1, h2, (kR' x' a' g').2.1])
      obtain rfl : a = a' := hA (by rw [← (kR' x a g).2.2, h2, (kR' x a' g').2.2])
      rw [hrd x a g g' h2]
  have hf' : Function.Surjective f := by
    intro p
    obtain ⟨s, hp, -⟩ := hP.sort p trivial
    rcases s with ν | _ | u | _
    · obtain ⟨a, rfl⟩ := hA' p ν hp
      exact ⟨.mark a, rfl⟩
    · obtain ⟨x, rfl⟩ := hX' p hp
      exact ⟨.row x, rfl⟩
    · obtain ⟨i, rfl⟩ := hI' p u hp
      exact ⟨.col i, rfl⟩
    · obtain ⟨x, hx⟩ := hX' _ (hP.rowOf_rd p trivial hp)
      obtain ⟨ν, hν⟩ := hP.markOf_rd p trivial hp
      obtain ⟨a, ha⟩ := hA' _ ν hν
      obtain ⟨g, hg⟩ := hP.act_trans _ _ _ trivial p trivial (kR x a) ⟨hp, hx.symm, ha.symm⟩
      exact ⟨.rd x a g, hg⟩
  have hnot : ∀ {p s}, Is Λ s p → s ≠ .rd → ¬ Is Λ .rd p := fun h hne h' => hne (huniq h h')
  let φ : 𝒟.El ↪[Lang Λ] P := mkEmb ⟨f, hf⟩
    (by
      rintro (a | x | i | ⟨x, a, g⟩)
      · exact (hP.markOf_mark _ trivial _ (kA a)).symm
      · exact (hP.markOf_row _ trivial (kX x)).symm
      · exact (kI i).2.symm
      · exact (kR' x a g).2.2.symm)
    (by
      rintro (a | x | i | ⟨x, a, g⟩)
      · exact (hP.rowOf_eq _ trivial (hnot (kA a) (by simp))).symm
      · exact (hP.rowOf_eq _ trivial (hnot (kX x) (by simp))).symm
      · exact (hP.rowOf_eq _ trivial (hnot (kI i).1 (by simp))).symm
      · exact (kR' x a g).2.1.symm)
    (by
      rintro D (a | x | i | ⟨x, a, g⟩)
      · exact (hP.act_eq _ trivial (hnot (kA a) (by simp)) D).symm
      · exact (hP.act_eq _ trivial (hnot (kX x) (by simp)) D).symm
      · exact (hP.act_eq _ trivial (hnot (kI i).1 (by simp)) D).symm
      · exact (hP.act_act _ trivial D g).symm)
    hs
    (by
      intro e y
      constructor
      · intro h
        obtain ⟨p, q, u, h1, h2⟩ := hP.val_dom _ trivial _ trivial h
        obtain ⟨x, a, g, rfl⟩ := El.is_rd_iff.1 ((hs _ _).1 h1.1)
        obtain ⟨i, rfl, -⟩ := El.is_col_iff.1 ((hs _ _).1 h2.1)
        have ha : 𝒟.mark i = a :=
          hA ((kI i).2.symm.trans (h2.2.trans (h1.2.2.symm.trans (kR' x a g).2.2)))
        subst ha
        refine ⟨rfl, ?_⟩
        rw [← kV]
        exact (hP.val_act _ trivial _ trivial _ _ _ (kR x _) (kI i) g).1 h
      · intro h
        rcases e with a | x | i | ⟨x, a, g⟩
        · exact (El.val_mark _ _ h).elim
        · exact (El.val_row _ _ h).elim
        · exact (El.val_col _ _ h).elim
        · rcases y with a' | x' | i | ⟨x', a', g'⟩
          · exact (El.val_rd_mark _ _ _ _ h).elim
          · exact (El.val_rd_row _ _ _ _ h).elim
          · obtain ⟨rfl, h'⟩ := (El.val_rd_col _ _ _ _).1 h
            rw [← kV] at h'
            exact (hP.val_act _ trivial _ trivial _ _ _ (kR x _) (kI i) g).2 h'
          · exact (El.val_rd_rd _ _ _ _ _ _ h).elim)
  exact ⟨{ toEquiv := Equiv.ofBijective f ⟨hf, hf'⟩
           map_fun' := φ.map_fun'
           map_rel' := φ.map_rel' }, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- An embedding given by three bijections is an isomorphism. -/
theorem Hom.surjective_toEmb {𝒟 ℰ : Data Λ} (h : Hom 𝒟 ℰ)
    (hA : Function.Surjective h.fA) (hX : Function.Surjective h.fX)
    (hI : Function.Surjective h.fI) : Function.Surjective h.toEmb := by
  rintro (a | x | i | ⟨x, a, k⟩)
  · obtain ⟨a, rfl⟩ := hA a
    exact ⟨.mark a, Hom.toEmb_mark _ _⟩
  · obtain ⟨x, rfl⟩ := hX x
    exact ⟨.row x, Hom.toEmb_row _ _⟩
  · obtain ⟨i, rfl⟩ := hI i
    exact ⟨.col i, Hom.toEmb_col _ _⟩
  · obtain ⟨a, rfl⟩ := hA a
    obtain ⟨x, rfl⟩ := hX x
    exact ⟨.rd x a (k ∆ h.g x a), by simp⟩

end Data

/-! ### Representation of models and of strong extensions -/

open Data

/-- Every strong extension of `𝒟.El` of cardinality at most `|Λ|` comes from an extension of the
data. -/
theorem exists_ext [Infinite Λ] {𝒟 : Data Λ} {P : Type u} [(Lang Λ).Structure P] (hP : #P ≤ #Λ)
    (j : 𝒟.El ↪[Lang Λ] P) (hj : Strong j.toHom.range) :
    ∃ (E : 𝒟.Ext) (φ : E.toData.El ≃[Lang Λ] P), ∀ y, φ (E.inl.toEmb y) = j y := by
  classical
  have hF : FrameOn (⊤ : (Lang Λ).Substructure P) := hj.mem.1
  have hjM : ∀ y, j y ∈ j.toHom.range := fun y => ⟨y, rfl⟩
  -- the new marks, rows and columns
  let A : Type u := {a : P // (∃ ν, Is Λ (.mark ν) a) ∧ a ∉ j.toHom.range}
  let X : Type u := {x : P // Is Λ .row x ∧ x ∉ j.toHom.range}
  let I : Type u := {i : P // (∃ u, Is Λ (.col u) i) ∧ i ∉ j.toHom.range}
  let mA : 𝒟.A ⊕ A → P := Sum.elim (fun a => j (.mark a)) Subtype.val
  let mX : 𝒟.X ⊕ X → P := Sum.elim (fun x => j (.row x)) Subtype.val
  let mI : 𝒟.I ⊕ I → P := Sum.elim (fun i => j (.col i)) Subtype.val
  have hA : Function.Injective mA := by
    refine Function.Injective.sumElim (fun a a' h => ?_) Subtype.val_injective (fun a a' h => ?_)
    · simpa using j.injective h
    · exact a'.2.2 (h ▸ hjM _)
  have hX : Function.Injective mX := by
    refine Function.Injective.sumElim (fun a a' h => ?_) Subtype.val_injective (fun a a' h => ?_)
    · simpa using j.injective h
    · exact a'.2.2 (h ▸ hjM _)
  have hI : Function.Injective mI := by
    refine Function.Injective.sumElim (fun a a' h => ?_) Subtype.val_injective (fun a a' h => ?_)
    · simpa using j.injective h
    · exact a'.2.2 (h ▸ hjM _)
  have hA' : ∀ p ν, Is Λ (.mark ν) p → p ∈ Set.range mA := by
    intro p ν hp
    by_cases hpM : p ∈ j.toHom.range
    · obtain ⟨y, rfl⟩ := hpM
      obtain ⟨a, rfl, -⟩ := El.is_mark_iff.1 ((is_map_iff j).1 hp)
      exact ⟨.inl a, rfl⟩
    · exact ⟨.inr ⟨p, ⟨ν, hp⟩, hpM⟩, rfl⟩
  have hX' : ∀ p, Is Λ .row p → p ∈ Set.range mX := by
    intro p hp
    by_cases hpM : p ∈ j.toHom.range
    · obtain ⟨y, rfl⟩ := hpM
      obtain ⟨x, rfl⟩ := El.is_row_iff.1 ((is_map_iff j).1 hp)
      exact ⟨.inl x, rfl⟩
    · exact ⟨.inr ⟨p, hp, hpM⟩, rfl⟩
  have hI' : ∀ p u, Is Λ (.col u) p → p ∈ Set.range mI := by
    intro p u hp
    by_cases hpM : p ∈ j.toHom.range
    · obtain ⟨y, rfl⟩ := hpM
      obtain ⟨i, rfl, -⟩ := El.is_col_iff.1 ((is_map_iff j).1 hp)
      exact ⟨.inl i, rfl⟩
    · exact ⟨.inr ⟨p, ⟨u, hp⟩, hpM⟩, rfl⟩
  -- their kinds, indices and marks
  choose kind hkind using fun a : A => a.2.1
  choose idx hidx using fun i : I => i.2.1
  have hmark : ∀ i : I, ∃ b, mA b = markOf Λ (i : P) := fun i => by
    obtain ⟨ν, hν⟩ := hF.markOf_col _ trivial _ (hidx i)
    exact hA' _ ν hν
  choose mark hmark using hmark
  -- the marks that a new row selects
  let S : X → Set 𝒟.A := fun x => {a | Sel j.toHom.range x.1 (j (.mark a))}
  have hS : ∀ x, Set.InjOn 𝒟.kind (S x) := by
    intro x a ha a' ha' h
    have := hj.sel x trivial x.2.2 x.2.1 (𝒟.kind a) _ (hjM (.mark a)) _ (hjM (.mark a'))
      (by simp) (by simp [h]) ha ha'
    simpa using j.injective this
  -- a reading for every row and every mark
  choose cst hcst hcst' using fun (x : X) (a : 𝒟.A) =>
    hj.exists_const x.2.2 x.2.1 (hjM (.mark a)) (ν := 𝒟.kind a) (by simp)
  choose fin hfin hfin' using fun a : A => exists_finitary hP hj.mem (hkind a)
  let bas : 𝒟.X ⊕ X → 𝒟.A ⊕ A → P := fun x a => match x, a with
    | .inl x, .inl a => j (.rd x a ∅)
    | .inr x, .inl a => cst x a
    | x, .inr a => fin a (mX x)
  have kX : ∀ x, Is Λ .row (mX x) := by
    rintro (x | x)
    · simp [mX]
    · exact x.2.1
  have kR : ∀ x a, IsRd Λ (bas x a) (mX x) (mA a) := by
    rintro (x | x) (a | a)
    · exact (isRd_map_iff j).2 (by simp)
    · exact hfin a _ (kX (.inl x))
    · exact hcst x a
    · exact hfin a _ (kX (.inr x))
  -- the values of the readings at the old columns
  have hold : ∀ (x : 𝒟.X) (i : 𝒟.I),
      Val Λ (bas (.inl x) (.inl (𝒟.mark i))) (j (.col i)) ↔ 𝒟.base x i := by
    intro x i
    refine (val_map_iff j).trans ?_
    rw [El.val_rd_col]
    grind [not_gam_empty]
  have hnew : ∀ (x : X) (i : 𝒟.I),
      Val Λ (bas (.inr x) (.inl (𝒟.mark i))) (j (.col i)) ↔ 𝒟.mark i ∈ S x := fun x i =>
    hcst' x _ _ (hjM _) (𝒟.idx i) ((isCol_map_iff j).2 (by simp))
  -- the supports of the new columns
  let S' : 𝒟.X ⊕ X → Set (𝒟.A ⊕ A) :=
    Sum.elim (fun x => Sum.inl '' 𝒟.S x) (fun x => Sum.inl '' S x)
  have hD : ∀ i : I, {x | Xor (mark i ∈ S' x) (Val Λ (bas x (mark i)) i)}.Finite := by
    intro i
    have hi : IsCol Λ (i : P) (mA (mark i)) (idx i) := ⟨hidx i, (hmark i).symm⟩
    generalize mark i = b at hi
    rcases b with a | a
    · obtain ⟨t, rfl, ht⟩ := 𝒟.exists_col a (idx i)
      have h1 : IsCol Λ (j (.col t)) (mA (.inl (𝒟.mark t))) (idx i) :=
        (isCol_map_iff j).2 (by simp [ht])
      refine (((finite_dif hj.mem hi h1).preimage hX.injOn).union
        ((𝒟.D t).finite_toSet.image .inl)).subset ?_
      intro x hx
      by_cases h3 : Val Λ (bas x (.inl (𝒟.mark t))) i ↔ Val Λ (bas x (.inl (𝒟.mark t))) (j (.col t))
      · rw [Set.mem_ofPred_eq, h3] at hx
        rcases x with x | x
        · right
          refine ⟨x, ?_, rfl⟩
          rw [hold, base] at hx
          simp only [S', Sum.elim_inl, Sum.inl_injective.mem_set_image] at hx
          have : x ∈ 𝒟.D t := by grind
          exact this
        · rw [hnew] at hx
          simp only [S', Sum.elim_inr, Sum.inl_injective.mem_set_image] at hx
          grind
      · left
        exact ⟨_, hi.2 ▸ kR x _, h3⟩
    · refine ((hfin' a i (idx i) hi).preimage hX.injOn).subset ?_
      intro x hx
      have h1 : Sum.inr a ∉ S' x := by rcases x with x | x <;> simp [S']
      have h2 : Val Λ (bas x (.inr a)) i := by
        rw [Set.mem_ofPred_eq] at hx
        grind
      refine ⟨kX x, ?_⟩
      rcases x with x | x <;> exact h2
  -- the extension
  let E : 𝒟.Ext :=
    { A := A, kind := kind, X := X, S := S, injOn := hS, I := I, mark := mark, idx := idx
      D := fun i => (hD i).toFinset
      exists_col := by
        intro a u
        obtain ⟨i, -, hi⟩ := hF.exists_col a trivial _ (hkind a) u
        have hiM : i ∉ j.toHom.range := fun h => a.2.2 (hi.2 ▸ markOf_mem h)
        refine ⟨⟨i, ⟨u, hi.1⟩, hiM⟩, hA ((hmark _).trans hi.2), ?_⟩
        simpa using hF.sort_unique trivial (hidx ⟨i, ⟨u, hi.1⟩, hiM⟩) hi.1 }
  have kV : ∀ (x : E.toData.X) (i : E.toData.I),
      Val Λ (bas x (E.toData.mark i)) (mI i) ↔ E.toData.base x i := by
    rintro x (i | i)
    · rcases x with x | x
      · refine (hold x i).trans ((E.inl.base_eq x i).trans ?_)
        have := not_gam_empty (𝒟.idx i)
        change Xor (E.toData.base (.inl x) (.inl i)) (gam ∅ (𝒟.idx i)) ↔ _
        grind
      · refine (hnew x i).trans ?_
        have h1 : E.toData.mark (.inl i) ∈ E.toData.S (.inr x) ↔ 𝒟.mark i ∈ S x :=
          Sum.inl_injective.mem_set_image
        have h2 : (.inr x : E.toData.X) ∉ E.toData.D (.inl i) := by simp
        rw [base, h1]
        exact ⟨fun h => .inl ⟨h, h2⟩, fun h => h.elim (·.1) (fun h => (h2 h.1).elim)⟩
    · have h1 : x ∈ E.toData.D (.inr i) ↔ Xor (mark i ∈ S' x) (Val Λ (bas x (mark i)) i) := by
        simp [E]
      rw [base, h1]
      change Val Λ (bas x (mark i)) i ↔ Xor (mark i ∈ S' x) _
      grind
  obtain ⟨φ, h1, h2, h3, h4⟩ := exists_equiv (𝒟 := E.toData) hF mA mX mI bas hA hX hI hA' hX' hI'
    (by
      rintro (a | a)
      · simp [mA]
      · exact hkind a)
    kX
    (by
      rintro (i | i)
      · exact (isCol_map_iff j).2 (by simp)
      · exact ⟨hidx i, (hmark i).symm⟩)
    kR kV
  refine ⟨E, φ, ?_⟩
  rintro (a | x | i | ⟨x, a, g⟩)
  · exact h1 _
  · exact h2 _
  · exact h3 _
  · rw [E.inl_isPlain.toEmb_rd]
    refine (h4 _ _ _).trans ?_
    change act g (j (.rd x a ∅)) = _
    rw [← map_act, El.act_rd, ← Finset.bot_eq_empty, symmDiff_bot]

omit [DecidableEq Λ] in
/-- The empty data: no marks, no rows, no columns. -/
abbrev Data.empty (Λ : Type u) [HasKinds Λ] : Data Λ where
  A := PEmpty
  kind := PEmpty.elim
  X := PEmpty
  S := PEmpty.elim
  injOn := fun x => x.elim
  I := PEmpty
  mark := PEmpty.elim
  idx := PEmpty.elim
  D := PEmpty.elim
  exists_col := fun a => a.elim

omit [DecidableEq Λ] in
instance : IsEmpty (Data.empty Λ).El :=
  ⟨by rintro (a | x | i | ⟨x, a, g⟩) <;> exact PEmpty.elim ‹_›⟩

/-- The embedding of the empty structure. -/
def Data.emptyEmb (Λ : Type u) [HasKinds Λ] [DecidableEq Λ] (P : Type u) [(Lang Λ).Structure P] :
    (Data.empty Λ).El ↪[Lang Λ] P :=
  mkEmb ⟨isEmptyElim, isEmptyElim⟩ isEmptyElim isEmptyElim (fun _ => isEmptyElim)
    (fun _ => isEmptyElim) isEmptyElim

/-- The empty structure is a strong substructure of every structure in the class. -/
theorem Data.strong_emptyEmb {P : Type u} [(Lang Λ).Structure P] (h : Mem Λ P) :
    Strong (Data.emptyEmb Λ P).toHom.range := by
  have h0 : ∀ y : P, y ∉ (Data.emptyEmb Λ P).toHom.range := by
    rintro y ⟨z, -⟩
    exact isEmptyElim z
  exact
    { le := le_top
      mem := h
      frame := by constructor <;> intros <;> exact (h0 _ ‹_›).elim
      const := fun _ _ _ _ a ha => (h0 a ha).elim
      sel := fun _ _ _ _ _ a ha => (h0 a ha).elim }

/-- Every structure in the class of cardinality at most `|Λ|` is given by data. The data can be
chosen such that no row selects a mark. -/
theorem exists_data [Infinite Λ] {P : Type u} [(Lang Λ).Structure P] (hP : #P ≤ #Λ) (h : Mem Λ P) :
    ∃ 𝒟 : Data Λ, (∀ x, 𝒟.S x = ∅) ∧ Nonempty (𝒟.El ≃[Lang Λ] P) := by
  obtain ⟨E, φ, -⟩ := exists_ext hP (Data.emptyEmb Λ P) (Data.strong_emptyEmb h)
  refine ⟨E.toData, ?_, ⟨φ⟩⟩
  rintro (x | x)
  · exact x.elim
  · refine Set.eq_empty_of_forall_notMem ?_
    rintro _ ⟨a, -, -⟩
    exact a.elim

end P0083
