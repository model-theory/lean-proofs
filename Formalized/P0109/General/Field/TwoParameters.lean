module

public import Formalized.P0109.General.Field.Boxes
import Formalized.P0109.General.Field.ImplicitFunction

/-!
# Families of functions in which two members can cross

Let `Φ w` be a definable family of functions of one variable, where the parameter `w` runs through a
box in `M ^ n`. The family is coherent if two of these functions that have the same value at a point
are equal to the right of this point (`IsCoherent`). We consider families that are not coherent on
any smaller box (`IsNowhereCoherent`).

* `IsNowhereCoherent.exists_strictMonoOn`: one can compare the functions of the family with one
  another and obtains a family of strictly increasing functions that is not coherent on any smaller
  box, either.
* `exists_isTwoParameterFamily`: one can fix all parameters but two such that a family `G s t`
  remains with the following property. If `s < s'`, and `G s t` and `G s' t'` have the same value at
  a point, then they are different to the right of this point, and always the same one is larger.

For the second result we regard `Φ` as one function `f` on a box in `M ^ (n + 1)`. Let `k` be a
parameter on which the family depends strictly monotonically. Change another parameter `l`, and
change `k` such that the value at a given point stays the same. Then the new function is larger than
the old one to the right of this point, or smaller, or equal to it, and on a small box the answer is
always the same (`exists_box_compareAt`). If the two functions are equal for all `l`, then the
family is coherent (`exists_box_eventually_eq`).

In the file `OfGroup` such a family comes from a curve in a definable group, and the result is a
nice family of functions (`IsNiceFamily`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology

universe u v w

namespace P0109.General

section Strict

variable {M : Type w} [LinearOrder M] {n : ℕ}

/-- The function `f` is strictly increasing in the `k`-th variable on the set `B`, or it is strictly
decreasing in this variable. -/
def IsStrictIn (f : (Fin n → M) → M) (B : Set (Fin n → M)) (k : Fin n) : Prop :=
  (∀ x ∈ B, ∀ t, Function.update x k t ∈ B → x k < t → f x < f (Function.update x k t)) ∨
    ∀ x ∈ B, ∀ t, Function.update x k t ∈ B → x k < t → f (Function.update x k t) < f x

/-- The type of monotonicity does not depend on the values of the other variables. -/
theorem IsStrictIn.strictMonoOn_or {f : (Fin n → M) → M} {a b : Fin n → M} {k : Fin n}
    (h : IsStrictIn f (box a b) k) :
    (∀ z ∈ box a b, StrictMonoOn (fun c => f (Function.update z k c)) (Ioo (a k) (b k))) ∨
      ∀ z ∈ box a b, StrictAntiOn (fun c => f (Function.update z k c)) (Ioo (a k) (b k)) := by
  refine h.imp (fun h z hz c hc c' hc' hlt => ?_) fun h z hz c hc c' hc' hlt => ?_
  · have h₁ := h _ ((update_mem_box_iff hz).2 hc) c'
    rw [Function.update_idem, Function.update_self] at h₁
    exact h₁ ((update_mem_box_iff hz).2 hc') hlt
  · have h₁ := h _ ((update_mem_box_iff hz).2 hc) c'
    rw [Function.update_idem, Function.update_self] at h₁
    exact h₁ ((update_mem_box_iff hz).2 hc') hlt

/-- If the other variables are fixed, then `f` is injective in the `k`-th variable. -/
theorem IsStrictIn.injOn {f : (Fin n → M) → M} {a b : Fin n → M} {k : Fin n}
    (h : IsStrictIn f (box a b) k) {z : Fin n → M} (hz : z ∈ box a b) :
    InjOn (fun c => f (Function.update z k c)) (Ioo (a k) (b k)) :=
  h.strictMonoOn_or.elim (fun h => (h z hz).injOn) fun h => (h z hz).injOn

end Strict

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]
  [TopologicalSpace M] [OrderTopology M] {n : ℕ}

/-- Let `f` be continuous on a box, and strictly monotone in the `k`-th variable. If `z` and `z'`
are close to `z₀`, then one can change the `k`-th coordinate of `z` a little such that `f` takes the
value `f z'`. -/
theorem IsStrictIn.exists_mem_nhds {f : (Fin n → M) → M} (hf : L.DefinableOver (univ : Set M) f)
    {a b : Fin n → M} (hcont : ContinuousOn f (box a b)) {k : Fin n}
    (hk : IsStrictIn f (box a b) k) {z₀ : Fin n → M} (hz₀ : z₀ ∈ box a b) {c₁ c₂ : M}
    (hc₁ : a k < c₁) (h₁ : c₁ < z₀ k) (h₂ : z₀ k < c₂) (hc₂ : c₂ < b k) :
    ∃ N ∈ 𝓝 z₀, ∀ z ∈ N, ∀ z' ∈ N, ∃ c ∈ Ioo c₁ c₂, f (Function.update z k c) = f z' := by
  have hI₁ : c₁ ∈ Ioo (a k) (b k) := ⟨hc₁, (h₁.trans h₂).trans hc₂⟩
  have hI₂ : c₂ ∈ Ioo (a k) (b k) := ⟨hc₁.trans (h₁.trans h₂), hc₂⟩
  have hI : ∀ c ∈ Icc c₁ c₂, c ∈ Ioo (a k) (b k) := fun c hc =>
    ⟨hc₁.trans_le hc.1, hc.2.trans_lt hc₂⟩
  have hB : box a b ∈ 𝓝 z₀ := (isOpen_box a b).mem_nhds hz₀
  have hc : ∀ c ∈ Ioo (a k) (b k), ContinuousAt (fun z => f (Function.update z k c)) z₀ :=
    fun c hc => ContinuousAt.comp (f := fun z : Fin n → M => Function.update z k c)
      (hcont.continuousAt ((isOpen_box a b).mem_nhds ((update_mem_box_iff hz₀).2 hc)))
        (by fun_prop)
  have hc₀ : ContinuousAt f z₀ := hcont.continuousAt hB
  -- the intermediate value theorem for a point `z` that is close to `z₀`
  have hivt : ∀ z ∈ box a b, ∀ y,
      (f (Function.update z k c₁) < y ∧ y < f (Function.update z k c₂)) ∨
        (f (Function.update z k c₂) < y ∧ y < f (Function.update z k c₁)) →
          ∃ c ∈ Ioo c₁ c₂, f (Function.update z k c) = y := fun z hz y hy =>
    exists_mem_Ioo_apply_eq (f := fun c => f (Function.update z k c))
      (hf.comp (definableOver_update (.const_sort z) .id k)) (h₁.trans h₂)
      (hcont.comp (f := fun c : M => Function.update z k c) (by fun_prop)
        fun c hc => (update_mem_box_iff hz).2 (hI c hc)) hy
  have hself : Function.update z₀ k (z₀ k) = z₀ := Function.update_eq_self k z₀
  have hI₀ : z₀ k ∈ Ioo (a k) (b k) := hz₀ k
  rcases hk.strictMonoOn_or with h | h
  · have h₃ := h z₀ hz₀ hI₁ hI₀ h₁
    have h₄ := h z₀ hz₀ hI₀ hI₂ h₂
    simp only [hself] at h₃ h₄
    obtain ⟨y₁, hy₁, hy₁'⟩ := exists_between h₃
    obtain ⟨y₂, hy₂, hy₂'⟩ := exists_between h₄
    refine ⟨_, inter_mem hB (inter_mem (inter_mem ((hc c₁ hI₁).eventually_lt_const hy₁)
      ((hc c₂ hI₂).eventually_const_lt hy₂')) (inter_mem (hc₀.eventually_const_lt hy₁')
        (hc₀.eventually_lt_const hy₂))), fun z hz z' hz' => hivt z hz.1 _ (.inl ⟨?_, ?_⟩)⟩
    · exact lt_trans hz.2.1.1 hz'.2.2.1
    · exact lt_trans hz'.2.2.2 hz.2.1.2
  · have h₃ := h z₀ hz₀ hI₁ hI₀ h₁
    have h₄ := h z₀ hz₀ hI₀ hI₂ h₂
    simp only [hself] at h₃ h₄
    obtain ⟨y₁, hy₁, hy₁'⟩ := exists_between h₃
    obtain ⟨y₂, hy₂, hy₂'⟩ := exists_between h₄
    refine ⟨_, inter_mem hB (inter_mem (inter_mem ((hc c₁ hI₁).eventually_const_lt hy₁')
      ((hc c₂ hI₂).eventually_lt_const hy₂)) (inter_mem (hc₀.eventually_lt_const hy₁)
        (hc₀.eventually_const_lt hy₂'))), fun z hz z' hz' => hivt z hz.1 _ (.inr ⟨?_, ?_⟩)⟩
    · exact lt_trans hz.2.1.2 hz'.2.2.2
    · exact lt_trans hz'.2.2.1 hz.2.1.1

section Compare

variable (f : (Fin n → M) → M) (I : Set M) (e k : Fin n)

/-- The functions that one gets from `f` if one fixes all variables but the `e`-th are compared: the
point `z` is changed into another point `z'` with the `l`-th coordinate `s`. The `k`-th coordinate
of `z'` belongs to `I` and is chosen such that `f z' = f z`. The condition is that the relation `r`
holds between the values of the functions that belong to `z` and `z'`, to the right of the point
`z e`. -/
def CompareAt (r : M → M → Prop) (l : Fin n) (z : Fin n → M) (s : M) : Prop :=
  ∃ c ∈ I, f (Function.update (Function.update z l s) k c) = f z ∧
    ∀ᶠ t in 𝓝[>] (z e), r (f (Function.update z e t))
      (f (Function.update (Function.update (Function.update z l s) k c) e t))

variable {f I e k}

omit [NoMinOrder M] [DenselyOrdered M] [L.IsOMinimal M] in
/-- The result of the comparison is a definable condition on the point `z` and the coordinate `s`.
-/
theorem definableOver_compareAt (hf : L.DefinableOver (univ : Set M) f)
    (hI : L.IsDefinableSetOver (univ : Set M) I) {r : M → M → Prop}
    (hr : L.DefinableOver (univ : Set M) fun p : M × M => r p.1 p.2) (l : Fin n) :
    L.DefinableOver (univ : Set M) fun p : (Fin n → M) × M => CompareAt f I e k r l p.1 p.2 := by
  refine .exists_elem (P := fun (p : (Fin n → M) × M) c => c ∈ I ∧
    f (Function.update (Function.update p.1 l p.2) k c) = f p.1 ∧
      ∀ᶠ t in 𝓝[>] (p.1 e), r (f (Function.update p.1 e t))
        (f (Function.update (Function.update (Function.update p.1 l p.2) k c) e t)))
    (.and (hI.comp .snd) (.and (.eq (hf.comp (by fun_prop)) (hf.comp (by fun_prop)))
      (definableOver_eventually_nhdsGT (by fun_prop) (hr.comp
        (.prodMk (hf.comp (by fun_prop)) (hf.comp (by fun_prop)))))))

/-- After the box has been made smaller, the comparison has the same result for all points `z` and
all `s > z l` up to the end of the `l`-th side. -/
theorem exists_box_compareAt (hf : L.DefinableOver (univ : Set M) f) {a b : Fin n → M}
    (hcont : ContinuousOn f (box a b)) (hk : IsStrictIn f (box a b) k) (l : Fin n)
    {a₁ b₁ : Fin n → M} (h₁ : IsSubbox a b a₁ b₁) :
    ∃ a' b', IsSubbox a₁ b₁ a' b' ∧
      ((∀ z ∈ box a' b', ∀ s ∈ Ioo (z l) (b' l),
          CompareAt f (Ioo (a k) (b k)) e k (· < ·) l z s) ∨
        (∀ z ∈ box a' b', ∀ s ∈ Ioo (z l) (b' l),
          CompareAt f (Ioo (a k) (b k)) e k (· = ·) l z s) ∨
        ∀ z ∈ box a' b', ∀ s ∈ Ioo (z l) (b' l),
          CompareAt f (Ioo (a k) (b k)) e k (· > ·) l z s) := by
  have hI : L.IsDefinableSetOver (univ : Set M) (Ioo (a k) (b k)) := isDefinableSetOver_Ioo _ _
  obtain ⟨a₂, b₂, h₂, h | hlt⟩ := exists_box_forall_right_or
    (definableOver_compareAt (e := e) (k := k) hf hI (r := (· < ·)) (.lt .fst .snd) l) l h₁.lt
  · exact ⟨a₂, b₂, h₂, .inl h⟩
  obtain ⟨a₃, b₃, h₃, h | heq⟩ := exists_box_forall_right_or
    (definableOver_compareAt (e := e) (k := k) hf hI (r := (· = ·)) (.eq .fst .snd) l) l h₂.lt
  · exact ⟨a₃, b₃, h₂.trans h₃, .inr (.inl h)⟩
  obtain ⟨a₄, b₄, h₄, h | hgt⟩ := exists_box_forall_right_or
    (definableOver_compareAt (e := e) (k := k) hf hI (r := (· > ·)) (.lt .snd .fst) l) l h₃.lt
  · exact ⟨a₄, b₄, h₂.trans (h₃.trans h₄), .inr (.inr h)⟩
  -- otherwise there is a point `z` for which none of the three cases holds
  exfalso
  obtain ⟨z, hz⟩ := nonempty_box h₄.lt
  have hz₃ := h₄.subset hz
  have hz₂ := h₃.subset hz₃
  have hz₀ := h₁.subset (h₂.subset hz₂)
  obtain ⟨c₁, hc₁, hc₁'⟩ := exists_between (hz₀ k).1
  obtain ⟨c₂, hc₂, hc₂'⟩ := exists_between (hz₀ k).2
  obtain ⟨N, hN, h⟩ := hk.exists_mem_nhds hf hcont hz₀ hc₁ hc₁' hc₂ hc₂'
  have hN' : ∀ᶠ s in 𝓝[>] (z l), Function.update z l s ∈ N := by
    have h₅ : ContinuousAt (fun s => Function.update z l s) (z l) := by fun_prop
    refine (h₅.eventually_mem ?_).filter_mono nhdsWithin_le_nhds
    rwa [Function.update_eq_self]
  obtain ⟨s, hs, hs'⟩ := (hN'.and (Ioo_mem_nhdsGT (hz l).2)).exists
  obtain ⟨c, hc, hcs⟩ := h _ hs z (mem_of_mem_nhds hN)
  have hc' : c ∈ Ioo (a k) (b k) := ⟨hc₁.trans hc.1, hc.2.trans hc₂'⟩
  have hdef : ∀ y : Fin n → M, L.DefinableOver (univ : Set M) fun t => f (Function.update y e t) :=
    fun y => hf.comp (definableOver_update (.const_sort y) .id e)
  rcases eventually_lt_or_eq_or_gt (hdef z)
    (hdef (Function.update (Function.update z l s) k c)) (z e) with h₅ | h₅ | h₅
  · exact hlt z hz₂ s ⟨hs'.1, hs'.2.trans_le ((h₄.right l).trans (h₃.right l))⟩ ⟨c, hc', hcs, h₅⟩
  · exact heq z hz₃ s ⟨hs'.1, hs'.2.trans_le (h₄.right l)⟩ ⟨c, hc', hcs, h₅⟩
  · exact hgt z hz s hs' ⟨c, hc', hcs, h₅⟩

/-- If the comparison never gives `<` or `>` on a whole box, for all indices `l` in the finite set
`T`, then it gives `=` for all these indices on a smaller box. -/
theorem exists_box_compareAt_eq (hf : L.DefinableOver (univ : Set M) f) {a b : Fin n → M}
    (hab : ∀ i, a i < b i) (hcont : ContinuousOn f (box a b)) (hk : IsStrictIn f (box a b) k)
    (T : Finset (Fin n))
    (hlt : ∀ l ∈ T, ∀ a₁ b₁, IsSubbox a b a₁ b₁ → ¬ ∀ z ∈ box a₁ b₁, ∀ s ∈ Ioo (z l) (b₁ l),
      CompareAt f (Ioo (a k) (b k)) e k (· < ·) l z s)
    (hgt : ∀ l ∈ T, ∀ a₁ b₁, IsSubbox a b a₁ b₁ → ¬ ∀ z ∈ box a₁ b₁, ∀ s ∈ Ioo (z l) (b₁ l),
      CompareAt f (Ioo (a k) (b k)) e k (· > ·) l z s) :
    ∃ a' b', IsSubbox a b a' b' ∧ ∀ l ∈ T, ∀ z ∈ box a' b', ∀ s ∈ Ioo (z l) (b' l),
      CompareAt f (Ioo (a k) (b k)) e k (· = ·) l z s := by
  induction T using Finset.induction_on with
  | empty => exact ⟨a, b, .refl hab, fun l hl => by simp at hl⟩
  | insert l T _ ih =>
    obtain ⟨a₁, b₁, h₁, h⟩ := ih (fun l' hl' => hlt l' (Finset.mem_insert_of_mem hl'))
      fun l' hl' => hgt l' (Finset.mem_insert_of_mem hl')
    obtain ⟨a₂, b₂, h₂, h' | h' | h'⟩ := exists_box_compareAt (e := e) hf hcont hk l h₁
    · exact (hlt l (Finset.mem_insert_self l T) a₂ b₂ (h₁.trans h₂) h').elim
    · refine ⟨a₂, b₂, h₁.trans h₂, fun l' hl' z hz s hs => ?_⟩
      rcases Finset.mem_insert.1 hl' with rfl | hl'
      · exact h' z hz s hs
      · exact h l' hl' z (h₂.subset hz) s ⟨hs.1, hs.2.trans_le (h₂.right l')⟩
    · exact (hgt l (Finset.mem_insert_self l T) a₂ b₂ (h₁.trans h₂) h').elim

omit [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M] [L.Structure M] [NoMinOrder M]
  [DenselyOrdered M] [NoMaxOrder M] [TopologicalSpace M] [OrderTopology M] in
/-- A point that has some of its coordinates from `z` and the others from `z'` belongs to the box if
`z` and `z'` do. -/
theorem piecewise_mem_box {a b z z' : Fin n → M} (hz : z ∈ box a b) (hz' : z' ∈ box a b)
    (D : Finset (Fin n)) : D.piecewise z' z ∈ box a b := fun i => by
  by_cases hi : i ∈ D
  · rw [Finset.piecewise_eq_of_mem _ _ _ hi]
    exact hz' i
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
    exact hz i

omit [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M] [L.Structure M] [NoMinOrder M]
  [DenselyOrdered M] [NoMaxOrder M] [TopologicalSpace M] [OrderTopology M] in
/-- A function that is constant in all variables but the `e`-th only depends on the `e`-th variable.
-/
theorem eq_of_forall_const {a b : Fin n → M}
    (h : ∀ i, i ≠ e → ∀ x ∈ box a b, ∀ t, Function.update x i t ∈ box a b → x i < t →
      f (Function.update x i t) = f x) {z z' : Fin n → M} (hz : z ∈ box a b) (hz' : z' ∈ box a b)
    (hzz' : z e = z' e) : f z = f z' := by
  have key : ∀ D : Finset (Fin n), e ∉ D → f (D.piecewise z' z) = f z := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp
    | insert l D _ ih =>
      intro he
      have hle : l ≠ e := fun h => he (h ▸ Finset.mem_insert_self l D)
      rw [Finset.piecewise_insert, ← ih fun h => he (Finset.mem_insert_of_mem h)]
      have hy := piecewise_mem_box hz hz' D
      have hy' := (update_mem_box_iff hy).2 (hz' l)
      generalize D.piecewise z' z = y at hy hy'
      rcases lt_trichotomy (y l) (z' l) with h₁ | h₁ | h₁
      · exact h l hle y hy _ hy' h₁
      · rw [← h₁, Function.update_eq_self]
      · have h₂ := h l hle _ hy' (y l)
        rw [Function.update_idem, Function.update_eq_self, Function.update_self] at h₂
        exact (h₂ hy h₁).symm
  rw [← key (Finset.univ.erase e) (Finset.notMem_erase e _)]
  refine congrArg f (funext fun i => ?_)
  by_cases hi : i = e
  · rw [Finset.piecewise_eq_of_notMem _ _ _ (by simp [hi]), hi, hzz']
  · rw [Finset.piecewise_eq_of_mem _ _ _ (by simp [hi])]

/-- Let `f` be strictly monotone in the `k`-th variable, and suppose that the comparison gives `=`
for all other parameters. Then on a smaller box, two functions of the family that have the same
value at a point are equal to the right of this point. For the proof we change the parameters of the
first function one after the other into the parameters of the second function. In every step the
`k`-th parameter is changed, too, such that the value at the given point stays the same. -/
theorem exists_box_eventually_eq (hf : L.DefinableOver (univ : Set M) f) {a b : Fin n → M}
    (hcont : ContinuousOn f (box a b)) (hk : IsStrictIn f (box a b) k) (hke : k ≠ e)
    {a₁ b₁ : Fin n → M} (h₁ : IsSubbox a b a₁ b₁)
    (h : ∀ l, l ≠ k → l ≠ e → ∀ z ∈ box a₁ b₁, ∀ s ∈ Ioo (z l) (b₁ l),
      CompareAt f (Ioo (a k) (b k)) e k (· = ·) l z s) :
    ∃ a' b', IsSubbox a₁ b₁ a' b' ∧ ∀ z ∈ box a' b', ∀ z' ∈ box a' b', z e = z' e → f z = f z' →
      ∀ᶠ t in 𝓝[>] (z e), f (Function.update z e t) = f (Function.update z' e t) := by
  obtain ⟨z₀, hz₀⟩ := nonempty_box h₁.lt
  obtain ⟨c₁, hc₁, hc₁'⟩ := exists_between (hz₀ k).1
  obtain ⟨c₂, hc₂, hc₂'⟩ := exists_between (hz₀ k).2
  obtain ⟨N, hN, hNc⟩ := hk.exists_mem_nhds hf hcont (h₁.subset hz₀) ((h₁.left k).trans_lt hc₁)
    hc₁' hc₂ (hc₂'.trans_le (h₁.right k))
  have hN' : N ∩ {z | z k ∈ Ioo c₁ c₂} ∈ 𝓝 z₀ :=
    inter_mem hN ((continuous_apply k).continuousAt (Ioo_mem_nhds hc₁' hc₂))
  obtain ⟨a', b', h₂, -, hsub⟩ := exists_isSubbox_of_mem_nhds hz₀ hN'
  refine ⟨a', b', h₂, fun z hz z' hz' hzz' hfz => ?_⟩
  have hcI : ∀ c ∈ Ioo c₁ c₂, c ∈ Ioo (a₁ k) (b₁ k) := fun c hc =>
    ⟨hc₁.trans hc.1, hc.2.trans hc₂'⟩
  have hcI' : ∀ c ∈ Ioo c₁ c₂, c ∈ Ioo (a k) (b k) := fun c hc => h₁.Ioo_subset k (hcI c hc)
  -- a point of the box is determined by its value and its coordinates different from the `k`-th
  have hinj : ∀ y ∈ box a b, ∀ c ∈ Ioo (a k) (b k), ∀ c' ∈ Ioo (a k) (b k),
      f (Function.update y k c) = f z → f (Function.update y k c') = f z → c = c' :=
    fun y hy c hc c' hc' h₃ h₄ => hk.injOn hy hc hc' (h₃.trans h₄.symm)
  have hbox : ∀ {y}, y ∈ box a' b' → y ∈ box a b := fun hy => h₁.subset (h₂.subset hy)
  have key : ∀ D : Finset (Fin n), k ∉ D → e ∉ D → ∀ c ∈ Ioo c₁ c₂,
      f (Function.update (D.piecewise z' z) k c) = f z → ∀ᶠ t in 𝓝[>] (z e),
        f (Function.update z e t) =
          f (Function.update (Function.update (D.piecewise z' z) k c) e t) := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _ _ c hc hfc
      rw [Finset.piecewise_empty] at hfc ⊢
      rw [hinj z (hbox hz) c (hcI' c hc) (z k) (hcI' _ (hsub hz).2) hfc
        (by rw [Function.update_eq_self]), Function.update_eq_self]
      exact .of_forall fun t => rfl
    | insert l D hl ih =>
      intro hkD heD c hc hfc
      have hlk : l ≠ k := fun h => hkD (h ▸ Finset.mem_insert_self l D)
      have hle : l ≠ e := fun h => heD (h ▸ Finset.mem_insert_self l D)
      replace hkD : k ∉ D := fun h => hkD (Finset.mem_insert_of_mem h)
      replace heD : e ∉ D := fun h => heD (Finset.mem_insert_of_mem h)
      replace ih := ih hkD heD
      rw [Finset.piecewise_insert] at hfc ⊢
      have hy := piecewise_mem_box hz hz' D
      have hyl : D.piecewise z' z l = z l := Finset.piecewise_eq_of_notMem _ _ _ hl
      have hye : D.piecewise z' z e = z e := Finset.piecewise_eq_of_notMem _ _ _ heD
      generalize D.piecewise z' z = y at hfc hy hyl hye ih ⊢
      obtain ⟨c', hc', hfc'⟩ := hNc y (hsub hy).1 z (hsub hz).1
      have hyc' := ih c' hc' hfc'
      rcases lt_trichotomy (z l) (z' l) with h₃ | h₃ | h₃
      · -- compare the function that belongs to the coordinate `z l` with the other one
        obtain ⟨c'', hc'', hcs, hev⟩ := h l hlk hle (Function.update y k c')
          ((update_mem_box_iff (h₂.subset hy)).2 (hcI c' hc')) (z' l)
          ⟨by rwa [Function.update_of_ne hlk, hyl], (hz' l).2.trans_le (h₂.right l)⟩
        have h₄ : Function.update (Function.update (Function.update y k c') l (z' l)) k c'' =
            Function.update (Function.update y l (z' l)) k c'' := by
          rw [Function.update_comm hlk.symm, Function.update_idem]
        rw [h₄, hfc'] at hcs
        rw [h₄, hinj _ ((update_mem_box_iff (hbox hy)).2 (hbox hz' l)) c'' hc'' c (hcI' c hc) hcs
          hfc, Function.update_of_ne hke.symm, hye] at hev
        exact (hyc'.and hev).mono fun t ht => ht.1.trans ht.2
      · rw [← h₃, ← hyl, Function.update_eq_self] at hfc ⊢
        exact ih c hc hfc
      · -- the same with the two functions exchanged
        obtain ⟨c'', hc'', hcs, hev⟩ := h l hlk hle
          (Function.update (Function.update y l (z' l)) k c)
          ((update_mem_box_iff ((update_mem_box_iff (h₂.subset hy)).2 (h₂.subset hz' l))).2
            (hcI c hc)) (z l)
          ⟨by rwa [Function.update_of_ne hlk, Function.update_self],
            (hz l).2.trans_le (h₂.right l)⟩
        have h₄ : Function.update (Function.update (Function.update (Function.update y l (z' l))
            k c) l (z l)) k c'' = Function.update y k c'' := by
          rw [Function.update_comm hlk.symm, Function.update_idem, Function.update_idem, ← hyl,
            Function.update_eq_self]
        rw [h₄, hfc] at hcs
        rw [h₄, hinj y (hbox hy) c'' hc'' c' (hcI' c' hc') hcs hfc',
          Function.update_of_ne hke.symm, Function.update_of_ne hle.symm, hye] at hev
        exact (hyc'.and hev).mono fun t ht => ht.1.trans ht.2.symm
  have hz'k : Function.update ((Finset.univ.erase k).erase e |>.piecewise z' z) k (z' k) = z' := by
    funext i
    by_cases hi : i = k
    · rw [hi, Function.update_self]
    rw [Function.update_of_ne hi]
    by_cases hi' : i = e
    · rw [Finset.piecewise_eq_of_notMem _ _ _ (by simp [hi']), hi', hzz']
    · rw [Finset.piecewise_eq_of_mem _ _ _ (by simp [hi, hi'])]
  have h₃ := key ((Finset.univ.erase k).erase e) (by simp) (by simp) (z' k) (hsub hz').2
    (by rw [hz'k, hfz])
  rwa [hz'k] at h₃

/-- If the family is not coherent on any smaller box, then it depends strictly monotonically on one
of the parameters, and for a second parameter the comparison gives always `<` or always `>` on a
smaller box. -/
theorem exists_box_compareAt_lt_or_gt (hf : L.DefinableOver (univ : Set M) f) {a b : Fin n → M}
    (hab : ∀ i, a i < b i) (e : Fin n)
    (h : ∀ a' b', IsSubbox a b a' b' → ¬ ∀ z ∈ box a' b', ∀ z' ∈ box a' b', z e = z' e →
      f z = f z' → ∀ᶠ t in 𝓝[>] (z e), f (Function.update z e t) = f (Function.update z' e t)) :
    ∃ (a₁ b₁ a₂ b₂ : Fin n → M) (k l : Fin n), k ≠ e ∧ l ≠ e ∧ l ≠ k ∧ IsSubbox a b a₁ b₁ ∧
      IsSubbox a₁ b₁ a₂ b₂ ∧ ContinuousOn f (box a₁ b₁) ∧ IsStrictIn f (box a₁ b₁) k ∧
        ((∀ z ∈ box a₂ b₂, ∀ s ∈ Ioo (z l) (b₂ l),
            CompareAt f (Ioo (a₁ k) (b₁ k)) e k (· < ·) l z s) ∨
          ∀ z ∈ box a₂ b₂, ∀ s ∈ Ioo (z l) (b₂ l),
            CompareAt f (Ioo (a₁ k) (b₁ k)) e k (· > ·) l z s) := by
  obtain ⟨a₁, b₁, h₁, hcont, hmon⟩ := exists_box_monotone hf hab
  obtain ⟨k, hke, hk⟩ : ∃ k, k ≠ e ∧ IsStrictIn f (box a₁ b₁) k := by
    by_contra! hne
    refine h a₁ b₁ h₁ fun z hz z' hz' hzz' _ => ?_
    filter_upwards [Ioo_mem_nhdsGT (hz e).2] with t ht
    refine eq_of_forall_const (e := e) (fun i hi => (hmon i).resolve_right (hne i hi))
      ((update_mem_box_iff hz).2 ⟨(hz e).1.trans ht.1, ht.2⟩)
      ((update_mem_box_iff hz').2 ⟨(hz e).1.trans ht.1, ht.2⟩) ?_
    rw [Function.update_self, Function.update_self]
  refine by_contra fun hne => ?_
  obtain ⟨a₂, b₂, h₂, heq⟩ := exists_box_compareAt_eq (e := e) hf h₁.lt hcont hk
    ((Finset.univ.erase k).erase e)
    (fun l hl a₂ b₂ h₂ h₃ => hne ⟨a₁, b₁, a₂, b₂, k, l, hke, Finset.ne_of_mem_erase hl,
      Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl), h₁, h₂, hcont, hk, .inl h₃⟩)
    fun l hl a₂ b₂ h₂ h₃ => hne ⟨a₁, b₁, a₂, b₂, k, l, hke, Finset.ne_of_mem_erase hl,
      Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl), h₁, h₂, hcont, hk, .inr h₃⟩
  obtain ⟨a₃, b₃, h₃, h₄⟩ := exists_box_eventually_eq hf hcont hk hke h₂
    fun l hlk hle => heq l (by simp [hlk, hle])
  exact h a₃ b₃ (h₁.trans (h₂.trans h₃)) h₄

end Compare

section Family

omit [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered] [L.Structure M]
  [L.OrderedStructure M] [L.IsOMinimal M] [TopologicalSpace M] [OrderTopology M] in
/-- A box in `M ^ (n + 1)` is the product of an interval and a box in `M ^ n`. -/
theorem mem_box_succ_iff {a b z : Fin (n + 1) → M} : z ∈ box a b ↔
    z 0 ∈ Ioo (a 0) (b 0) ∧ Fin.tail z ∈ box (Fin.tail a) (Fin.tail b) :=
  Fin.forall_fin_succ

/-- A family of functions `Φ w`, for `w` in the box with the corners `a` and `b`, is coherent on the
interval `(p, q)` if two of the functions that have the same value at a point `x` are equal to the
right of `x`. -/
def IsCoherent (Φ : (Fin n → M) → M → M) (a b : Fin n → M) (p q : M) : Prop :=
  ∀ w ∈ box a b, ∀ w' ∈ box a b, ∀ x ∈ Ioo p q, Φ w x = Φ w' x → ∀ᶠ t in 𝓝[>] x, Φ w t = Φ w' t

/-- The family is not coherent on any smaller box and interval. -/
def IsNowhereCoherent (Φ : (Fin n → M) → M → M) (a b : Fin n → M) (p q : M) : Prop :=
  ∀ a' b' p' q', IsSubbox a b a' b' → p ≤ p' → p' < q' → q' ≤ q → ¬ IsCoherent Φ a' b' p' q'

variable (L) in
/-- A definable family `G a b` of continuous strictly increasing functions on the interval `X` with
two parameters, such that `G a b x` is strictly monotone in `b`. Two members of the family with
`a < a'` that have the same value at a point are different to the right of this point, and the
relation `r` says which one is larger. -/
structure IsTwoParameterFamily (r : M → M → Prop) (A B X : Set M) (G : M → M → M → M) : Prop where
  isInterval_left : IsInterval A
  isInterval_right : IsInterval B
  isInterval_source : IsInterval X
  definable : L.DefinableOver (univ : Set M) fun p : M × M × M => G p.1 p.2.1 p.2.2
  continuousOn : ContinuousOn (fun p : M × M × M => G p.1 p.2.1 p.2.2) (A ×ˢ B ×ˢ X)
  strictMonoOn : ∀ a ∈ A, ∀ b ∈ B, StrictMonoOn (G a b) X
  monotone_right : (∀ a ∈ A, ∀ x ∈ X, StrictMonoOn (fun b => G a b x) B) ∨
    ∀ a ∈ A, ∀ x ∈ X, StrictAntiOn (fun b => G a b x) B
  eventually : ∀ a ∈ A, ∀ a' ∈ A, a < a' → ∀ b ∈ B, ∀ b' ∈ B, ∀ x ∈ X, G a b x = G a' b' x →
    ∀ᶠ t in 𝓝[>] x, r (G a b t) (G a' b' t)

variable {Φ : (Fin n → M) → M → M} {a b : Fin n → M} {p q : M}

omit [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered] [L.Structure M]
  [L.OrderedStructure M] [L.IsOMinimal M] [OrderTopology M] in
/-- A family of functions of one variable is regarded as a function of `n + 1` variables. The
variable of the functions gets the index `0`. -/
theorem IsNowhereCoherent.not_forall_eventually_eq (h : IsNowhereCoherent Φ a b p q)
    {a' b' : Fin (n + 1) → M}
    (hs : IsSubbox (Fin.cons p a : Fin (n + 1) → M) (Fin.cons q b) a' b') :
    ¬ ∀ z ∈ box a' b', ∀ z' ∈ box a' b', z 0 = z' 0 →
      Φ (Fin.tail z) (z 0) = Φ (Fin.tail z') (z' 0) → ∀ᶠ t in 𝓝[>] (z 0),
        Φ (Fin.tail (Function.update z 0 t)) (Function.update z 0 t 0) =
          Φ (Fin.tail (Function.update z' 0 t)) (Function.update z' 0 t 0) := by
  intro hcoh
  refine h (Fin.tail a') (Fin.tail b') (a' 0) (b' 0) ⟨fun i => hs.lt i.succ, fun i => ?_,
    fun i => ?_⟩ (hs.left 0) (hs.lt 0) (hs.right 0) fun w hw w' hw' x hx heq => ?_
  · exact hs.left i.succ
  · exact hs.right i.succ
  · have h₁ := hcoh (Fin.cons x w) (mem_box_succ_iff.2 ⟨hx, hw⟩) (Fin.cons x w')
      (mem_box_succ_iff.2 ⟨hx, hw'⟩) rfl heq
    simpa using h₁

/-- **Two parameters.** In a family of strictly increasing functions that is nowhere coherent, one
can fix all parameters but two such that the remaining family `G s t` has the following properties.
It is continuous and strictly monotone in `t`; and if `s < s'`, and `G s t` and `G s' t'` have the
same value at a point, then always the first function is smaller to the right of this point, or
always the second one is. -/
theorem exists_isTwoParameterFamily
    (hΦ : L.DefinableOver (univ : Set M) fun p : (Fin n → M) × M => Φ p.1 p.2)
    (hab : ∀ i, a i < b i) (hpq : p < q) (h : IsNowhereCoherent Φ a b p q)
    (hmono : ∀ w ∈ box a b, StrictMonoOn (Φ w) (Ioo p q)) :
    ∃ (A B X : Set M) (G : M → M → M → M), X ⊆ Ioo p q ∧
      (∀ s ∈ A, ∀ t ∈ B, ∃ w ∈ box a b, G s t = Φ w) ∧
        (IsTwoParameterFamily L (· < ·) A B X G ∨ IsTwoParameterFamily L (· > ·) A B X G) := by
  -- regard the family as a function of `n + 1` variables
  let f : (Fin (n + 1) → M) → M := fun z => Φ (Fin.tail z) (z 0)
  have hf : L.DefinableOver (univ : Set M) f :=
    hΦ.comp (.prodMk (.pi fun i => .apply i.succ) (.apply 0))
  obtain ⟨a₁, b₁, a₂, b₂, k, l, hk₀, hl₀, hlk, h₁, h₂, hcont, hk, hcomp⟩ :=
    exists_box_compareAt_lt_or_gt hf (a := Fin.cons p a) (b := Fin.cons q b)
      (Fin.forall_fin_succ.2 ⟨hpq, hab⟩) 0 fun a' b' hs => h.not_forall_eventually_eq hs
  obtain ⟨z₀, hz₀⟩ := nonempty_box h₂.lt
  -- the points where all coordinates but three are fixed
  let P : M → M → M → Fin (n + 1) → M := fun s t x =>
    Function.update (Function.update (Function.update z₀ l s) k t) 0 x
  let G : M → M → M → M := fun s t =>
    Φ (Fin.tail (Function.update (Function.update z₀ l s) k t))
  have hG : ∀ s t x, G s t x = f (P s t x) := fun s t x => by
    simp only [G, f, P, Fin.tail_update_zero, Function.update_self]
  have hPl : ∀ s t x, P s t x l = s := fun s t x => by
    simp only [P, Function.update_of_ne hl₀, Function.update_of_ne hlk, Function.update_self]
  have hP₀ : ∀ s t x, P s t x 0 = x := fun s t x => Function.update_self ..
  have hupk : ∀ s t x t', Function.update (P s t x) k t' = P s t' x := fun s t x t' => by
    simp only [P]
    rw [Function.update_comm hk₀.symm, Function.update_idem]
  have hupl : ∀ s t x s', Function.update (P s t x) l s' = P s' t x := fun s t x s' => by
    simp only [P]
    rw [Function.update_comm hl₀.symm, Function.update_comm hlk.symm, Function.update_idem]
  have hup₀ : ∀ s t x x', Function.update (P s t x) 0 x' = P s t x' := fun s t x x' =>
    Function.update_idem ..
  have hmem : ∀ s ∈ Ioo (a₂ l) (b₂ l), ∀ t ∈ Ioo (a₂ k) (b₂ k), ∀ x ∈ Ioo (a₂ 0) (b₂ 0),
      Function.update (Function.update z₀ l s) k t ∈ box a₂ b₂ ∧ P s t x ∈ box a₂ b₂ :=
    fun s hs t ht x hx =>
      have h₃ := (update_mem_box_iff ((update_mem_box_iff hz₀).2 hs)).2 ht
      ⟨h₃, (update_mem_box_iff h₃).2 hx⟩
  have hPcont : Continuous fun p : M × M × M => P p.1 p.2.1 p.2.2 := by
    simp only [P]
    fun_prop
  -- the comparison of two functions of the family
  have hcross : ∀ r : M → M → Prop, (∀ z ∈ box a₂ b₂, ∀ s ∈ Ioo (z l) (b₂ l),
      CompareAt f (Ioo (a₁ k) (b₁ k)) 0 k r l z s) → ∀ s ∈ Ioo (a₂ l) (b₂ l),
        ∀ s' ∈ Ioo (a₂ l) (b₂ l), s < s' → ∀ t ∈ Ioo (a₂ k) (b₂ k), ∀ t' ∈ Ioo (a₂ k) (b₂ k),
          ∀ x ∈ Ioo (a₂ 0) (b₂ 0), G s t x = G s' t' x →
            ∀ᶠ y in 𝓝[>] x, r (G s t y) (G s' t' y) := by
    intro r hr s hs s' hs' hss' t ht t' ht' x hx heq
    obtain ⟨c, hc, hcf, hev⟩ := hr (P s t x) (hmem s hs t ht x hx).2 s' ⟨by rwa [hPl], hs'.2⟩
    rw [hupl, hupk] at hcf
    have hct : c = t' := by
      refine hk.injOn (h₂.subset (hmem s' hs' t' ht' x hx).2) hc (h₂.Ioo_subset k ht') ?_
      simp only [hupk]
      rw [hcf, ← hG, ← hG, heq]
    rw [hP₀] at hev
    simp only [hupl, hupk, hup₀, hct] at hev
    simpa only [hG] using hev
  have hX : Ioo (a₂ 0) (b₂ 0) ⊆ Ioo p q := (h₁.trans h₂).Ioo_subset 0
  have hGΦ : ∀ s ∈ Ioo (a₂ l) (b₂ l), ∀ t ∈ Ioo (a₂ k) (b₂ k), ∃ w ∈ box a b, G s t = Φ w :=
    fun s hs t ht => ⟨_, (mem_box_succ_iff.1 ((h₁.trans h₂).subset
      (hmem s hs t ht (z₀ 0) (hz₀ 0)).1)).2, rfl⟩
  have hfam : ∀ r : M → M → Prop, (∀ z ∈ box a₂ b₂, ∀ s ∈ Ioo (z l) (b₂ l),
      CompareAt f (Ioo (a₁ k) (b₁ k)) 0 k r l z s) →
        IsTwoParameterFamily L r (Ioo (a₂ l) (b₂ l)) (Ioo (a₂ k) (b₂ k)) (Ioo (a₂ 0) (b₂ 0)) G :=
    fun r hr =>
    { isInterval_left := ⟨_, _, h₂.lt l, rfl⟩
      isInterval_right := ⟨_, _, h₂.lt k, rfl⟩
      isInterval_source := ⟨_, _, h₂.lt 0, rfl⟩
      definable := by
        simp only [hG]
        exact hf.comp (definableOver_update (definableOver_update (definableOver_update
          (.const_sort z₀) .fst l) (.comp .fst .snd) k) (.comp .snd .snd) 0)
      continuousOn := by
        simp only [hG]
        exact hcont.comp hPcont.continuousOn fun p hp =>
          h₂.subset (hmem _ hp.1 _ hp.2.1 _ hp.2.2).2
      strictMonoOn := fun s hs t ht => by
        obtain ⟨w, hw, hGw⟩ := hGΦ s hs t ht
        exact hGw ▸ (hmono w hw).mono hX
      monotone_right := by
        refine hk.strictMonoOn_or.imp (fun h₃ s hs x hx => ?_) fun h₃ s hs x hx => ?_
        · have h₄ := (h₃ _ (h₂.subset (hmem s hs _ (hz₀ k) x hx).2)).mono (h₂.Ioo_subset k)
          simpa only [hupk, ← hG] using h₄
        · have h₄ := (h₃ _ (h₂.subset (hmem s hs _ (hz₀ k) x hx).2)).mono (h₂.Ioo_subset k)
          simpa only [hupk, ← hG] using h₄
      eventually := hcross r hr }
  exact ⟨_, _, _, G, hX, hGΦ, hcomp.imp (hfam _) (hfam _)⟩

omit [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered] [L.Structure M]
  [L.OrderedStructure M] [L.IsOMinimal M] [TopologicalSpace M] [OrderTopology M] in
/-- A box in `M ^ (n + n)` is the product of two boxes in `M ^ n`. -/
theorem append_mem_box_iff {a b : Fin (n + n) → M} {w w' : Fin n → M} : Fin.append w w' ∈ box a b ↔
    w ∈ box (fun i => a (Fin.castAdd n i)) (fun i => b (Fin.castAdd n i)) ∧
      w' ∈ box (fun i => a (Fin.natAdd n i)) fun i => b (Fin.natAdd n i) :=
  (Fin.forall_fin_add _).trans (and_congr (forall_congr' fun i => by rw [Fin.append_left])
    (forall_congr' fun i => by rw [Fin.append_right]))

/-- **Comparison of the functions of a family.** A family that is nowhere coherent can be replaced
by a family of strictly increasing functions with values in the given interval. For `w` and `w'`
close to a fixed point the solution `c` of the equation `Φ w c = Φ w' x` is a strictly increasing
function of `x`, and the family of these functions, with the parameters `(w, w')`, is nowhere
coherent. -/
theorem IsNowhereCoherent.exists_strictMonoOn (h : IsNowhereCoherent Φ a b p q)
    (hΦ : L.DefinableOver (univ : Set M) fun p : (Fin n → M) × M => Φ p.1 p.2)
    (hab : ∀ i, a i < b i) (hpq : p < q) :
    ∃ (m : ℕ) (Ψ : (Fin m → M) → M → M) (a' b' : Fin m → M) (p' q' : M),
      L.DefinableOver (univ : Set M) (fun p : (Fin m → M) × M => Ψ p.1 p.2) ∧ (∀ i, a' i < b' i) ∧
        p ≤ p' ∧ p' < q' ∧ q' ≤ q ∧ IsNowhereCoherent Ψ a' b' p' q' ∧
          ∀ w ∈ box a' b', StrictMonoOn (Ψ w) (Ioo p' q') ∧ MapsTo (Ψ w) (Ioo p' q') (Ioo p q) := by
  have : Nonempty M := ⟨p⟩
  let f : (Fin (n + 1) → M) → M := fun z => Φ (Fin.tail z) (z 0)
  have hf : L.DefinableOver (univ : Set M) f :=
    hΦ.comp (.prodMk (.pi fun i => .apply i.succ) (.apply 0))
  have hfup : ∀ z t, f (Function.update z 0 t) = Φ (Fin.tail z) t := fun z t => by
    simp only [f, Fin.tail_update_zero, Function.update_self]
  -- after the box has been made smaller, the functions are strictly monotone
  obtain ⟨a₁, b₁, h₁, hcont, hmon⟩ := exists_box_monotone hf (a := Fin.cons p a)
    (b := Fin.cons q b) (Fin.forall_fin_succ.2 ⟨hpq, hab⟩)
  have h₀ : IsStrictIn f (box a₁ b₁) 0 := (hmon 0).resolve_left fun hconst =>
    h.not_forall_eventually_eq h₁ fun z hz z' hz' hzz' heq => by
      filter_upwards [Ioo_mem_nhdsGT (hz 0).2] with t ht
      have h₃ := hconst z hz t ((update_mem_box_iff hz).2 ⟨(hz 0).1.trans ht.1, ht.2⟩) ht.1
      have h₄ := hconst z' hz' t ((update_mem_box_iff hz').2 ⟨(hz 0).1.trans ht.1, ht.2⟩)
        (hzz' ▸ ht.1)
      exact h₃.trans (heq.trans h₄.symm)
  obtain ⟨z₀, hz₀⟩ := nonempty_box h₁.lt
  obtain ⟨c₁, hc₁, hc₁'⟩ := exists_between (hz₀ 0).1
  obtain ⟨c₂, hc₂, hc₂'⟩ := exists_between (hz₀ 0).2
  obtain ⟨N, hN, hNc⟩ := h₀.exists_mem_nhds hf hcont hz₀ hc₁ hc₁' hc₂ hc₂'
  obtain ⟨a₂, b₂, h₂, -, hsub⟩ := exists_isSubbox_of_mem_nhds hz₀ hN
  have hcI : Ioo c₁ c₂ ⊆ Ioo (a₁ 0) (b₁ 0) := Ioo_subset_Ioo hc₁.le hc₂'.le
  have hbox : ∀ {w}, w ∈ box (Fin.tail a₂) (Fin.tail b₂) → ∀ {x}, x ∈ Ioo (a₂ 0) (b₂ 0) →
      (Fin.cons x w : Fin (n + 1) → M) ∈ box a₂ b₂ := fun hw _ hx => mem_box_succ_iff.2 ⟨hx, hw⟩
  have hdir : (∀ w ∈ box (Fin.tail a₂) (Fin.tail b₂), StrictMonoOn (Φ w) (Ioo (a₁ 0) (b₁ 0))) ∨
      ∀ w ∈ box (Fin.tail a₂) (Fin.tail b₂), StrictAntiOn (Φ w) (Ioo (a₁ 0) (b₁ 0)) := by
    obtain ⟨x, hx⟩ := nonempty_Ioo.2 (h₂.lt 0)
    refine h₀.strictMonoOn_or.imp (fun h₃ w hw => ?_) fun h₃ w hw => ?_
    · simpa only [hfup, Fin.tail_cons] using h₃ _ (h₂.subset (hbox hw hx))
    · simpa only [hfup, Fin.tail_cons] using h₃ _ (h₂.subset (hbox hw hx))
  have hinj : ∀ w ∈ box (Fin.tail a₂) (Fin.tail b₂), InjOn (Φ w) (Ioo c₁ c₂) := fun w hw =>
    (hdir.elim (fun h₃ => (h₃ w hw).injOn) fun h₃ => (h₃ w hw).injOn).mono hcI
  -- the solution of the equation `Φ w c = Φ w' x`
  obtain ⟨g, hg, hgu⟩ := exists_definableOver_of_unique (L := L) (M := M)
    (X := (Fin (n + n) → M) × M) (P := fun z c => c ∈ Ioo c₁ c₂ ∧
      Φ (fun i => z.1 (Fin.castAdd n i)) c = Φ (fun i => z.1 (Fin.natAdd n i)) z.2)
    (.and (definableOver_mem_Ioo .snd c₁ c₂) (.eq
      (hΦ.comp (.prodMk (.pi fun i => (DefinableOver.apply _).comp (.comp .fst .fst)) .snd))
      (hΦ.comp (.prodMk (.pi fun i => (DefinableOver.apply _).comp (.comp .fst .fst))
        (.comp .snd .fst)))))
  have hgs : ∀ w ∈ box (Fin.tail a₂) (Fin.tail b₂), ∀ w' ∈ box (Fin.tail a₂) (Fin.tail b₂),
      ∀ x ∈ Ioo (a₂ 0) (b₂ 0), g (Fin.append w w', x) ∈ Ioo c₁ c₂ ∧
        Φ w (g (Fin.append w w', x)) = Φ w' x ∧
          ∀ c ∈ Ioo c₁ c₂, Φ w c = Φ w' x → g (Fin.append w w', x) = c := by
    intro w hw w' hw' x hx
    obtain ⟨c, hc, hcs⟩ := hNc _ (hsub (hbox hw hx)) _ (hsub (hbox hw' hx))
    rw [hfup, Fin.tail_cons] at hcs
    have key : ∀ c ∈ Ioo c₁ c₂, Φ w c = Φ w' x → g (Fin.append w w', x) = c := fun c hc hcs =>
      hgu _ c ⟨hc, by simpa only [Fin.append_left, Fin.append_right] using hcs⟩ fun c' hc' =>
        hinj w hw hc'.1 hc (by simpa only [Fin.append_left, Fin.append_right, hcs] using hc'.2)
    rw [key c hc hcs]
    exact ⟨hc, hcs, fun c' hc' hcs' => (key c hc hcs).symm.trans (key c' hc' hcs')⟩
  have h₁₂ := h₁.trans h₂
  refine ⟨n + n, fun w x => g (w, x), Fin.append (Fin.tail a₂) (Fin.tail a₂),
    Fin.append (Fin.tail b₂) (Fin.tail b₂), a₂ 0, b₂ 0, hg, (Fin.forall_fin_add _).2
      ⟨fun i => ?_, fun i => ?_⟩, h₁₂.left 0, h₂.lt 0, h₁₂.right 0, ?_, fun w hw => ?_⟩
  · rw [Fin.append_left, Fin.append_left]
    exact h₂.lt i.succ
  · rw [Fin.append_right, Fin.append_right]
    exact h₂.lt i.succ
  · -- if the new family is coherent, then so is the old one
    intro a₃ b₃ p₃ q₃ hs hp₃ hpq₃ hq₃ hcoh
    have hlt₃ := hs.lt
    have hl := fun i => hs.left (Fin.castAdd n i)
    have hr := fun i => hs.right (Fin.castAdd n i)
    have hl' := fun i => hs.left (Fin.natAdd n i)
    have hr' := fun i => hs.right (Fin.natAdd n i)
    simp only [Fin.append_left] at hl hr
    simp only [Fin.append_right] at hl' hr'
    obtain ⟨w₁, hw₁⟩ := nonempty_box fun i => hlt₃ (Fin.castAdd n i)
    have hw₁' : w₁ ∈ box (Fin.tail a₂) (Fin.tail b₂) := fun i =>
      ⟨(hl i).trans_lt (hw₁ i).1, (hw₁ i).2.trans_le (hr i)⟩
    refine h (fun i => a₃ (Fin.natAdd n i)) (fun i => b₃ (Fin.natAdd n i)) p₃ q₃
      ⟨fun i => hlt₃ _, fun i => (h₁₂.left i.succ).trans (hl' i),
        fun i => (hr' i).trans (h₁₂.right i.succ)⟩ ((h₁₂.left 0).trans hp₃) hpq₃
        (hq₃.trans (h₁₂.right 0)) fun w hw w' hw' x hx heq => ?_
    have hw₂ : w ∈ box (Fin.tail a₂) (Fin.tail b₂) := fun i =>
      ⟨(hl' i).trans_lt (hw i).1, (hw i).2.trans_le (hr' i)⟩
    have hw₂' : w' ∈ box (Fin.tail a₂) (Fin.tail b₂) := fun i =>
      ⟨(hl' i).trans_lt (hw' i).1, (hw' i).2.trans_le (hr' i)⟩
    have hx' : Ioo p₃ q₃ ⊆ Ioo (a₂ 0) (b₂ 0) := Ioo_subset_Ioo hp₃ hq₃
    have h₃ := hgs w₁ hw₁' w hw₂
    have h₄ := hgs w₁ hw₁' w' hw₂'
    have h₅ := hcoh (Fin.append w₁ w) (append_mem_box_iff.2 ⟨hw₁, hw⟩) (Fin.append w₁ w')
      (append_mem_box_iff.2 ⟨hw₁, hw'⟩) x hx ((h₃ x (hx' hx)).2.2 _ (h₄ x (hx' hx)).1
        ((h₄ x (hx' hx)).2.1.trans heq.symm))
    filter_upwards [h₅, Ioo_mem_nhdsGT hx.2] with t ht ht'
    have ht₃ : t ∈ Ioo (a₂ 0) (b₂ 0) := hx' ⟨hx.1.trans ht'.1, ht'.2⟩
    rw [← (h₃ t ht₃).2.1, ← (h₄ t ht₃).2.1, ht]
  · obtain ⟨w₁, w₂, rfl⟩ : ∃ w₁ w₂, w = Fin.append w₁ w₂ :=
      ⟨_, _, (Fin.append_castAdd_natAdd (f := w)).symm⟩
    rw [append_mem_box_iff] at hw
    simp only [Fin.append_left, Fin.append_right] at hw
    have h₃ := hgs w₁ hw.1 w₂ hw.2
    refine ⟨fun x hx x' hx' hlt => ?_, fun x hx => h₁.Ioo_subset 0 (hcI (h₃ x hx).1)⟩
    have h₄ := h₂.Ioo_subset 0
    rcases hdir with h₅ | h₅
    · refine ((h₅ w₁ hw.1).lt_iff_lt (hcI (h₃ x hx).1) (hcI (h₃ x' hx').1)).1 ?_
      rw [(h₃ x hx).2.1, (h₃ x' hx').2.1]
      exact h₅ w₂ hw.2 (h₄ hx) (h₄ hx') hlt
    · refine ((h₅ w₁ hw.1).lt_iff_gt (hcI (h₃ x' hx').1) (hcI (h₃ x hx).1)).1 ?_
      rw [(h₃ x hx).2.1, (h₃ x' hx').2.1]
      exact h₅ w₂ hw.2 (h₄ hx) (h₄ hx') hlt

end Family

end P0109.General
