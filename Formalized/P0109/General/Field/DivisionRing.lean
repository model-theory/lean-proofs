module

public import Formalized.P0109.General.Field.Boxes
public import Formalized.P0109.General.Structure
import Formalized.Common.FieldSort
import Formalized.P0109.General.Field.ImplicitFunction
import Formalized.P0109.General.Field.IntervalLemmas

/-!
# A definable field from an ordered division ring

Let `D` be an ordered division ring and `ι` a strictly increasing map from an interval of the
o-minimal structure `M` onto a convex neighbourhood of `0` in `D`, such that the relation
`ι a * ι b * ι c + ι a' * ι b' * ι c' = ι a'' * ι b'' * ι c''` is definable in `M` (`IsRingChart`).
Then `D` is commutative, and it is isomorphic to a definable field whose universe is contained in
the interval (`IsRingChart.exists_defField`).

* `D` is commutative (`IsRingChart.mul_comm`): the elements of the interval that commute with
  `ι a` form a definable set, and this set contains `ι a` and the elements `ι a / 2 ^ n`. So it
  contains an interval. If an element of `D` commutes with all elements of an interval, then it
  commutes with all small elements, with their inverses, that is, with all large elements, and with
  the differences of large elements. So it is central (`commute_of_forall_mem_Ico`).
* Let `ε = ι e > 0`. Every element of `D` has exactly one representation as `x * (ε - |x|)⁻¹` with
  `|x| < ε`. Here `x = ι q`, and `q` is the element of `M` that represents this element of `D`. If
  one multiplies with the denominators, then one sees that the addition and the multiplication are
  definable (`IsRingChart.exists_defField_of_field`).

This is applied in the file `EndGerms` to the ring of the endomorphisms of an ordered group.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v w

namespace P0109.General

/-- An element of an ordered division ring that commutes with all elements of an interval commutes
with all elements. -/
theorem commute_of_forall_mem_Ico {D : Type*} [DivisionRing D] [LinearOrder D]
    [IsStrictOrderedRing D] {c m η : D} (hη : 0 < η) (h : ∀ x ∈ Ico m (m + η), Commute c x)
    (x : D) : Commute c x := by
  -- small elements
  have h₁ : ∀ x, 0 < x → x < η → Commute c x := fun x hx hxη => by
    simpa using (h (m + x) ⟨le_add_of_nonneg_right hx.le, add_lt_add_right hxη m⟩).sub_right
      (h m ⟨le_rfl, lt_add_of_pos_right m hη⟩)
  -- large elements
  have h₂ : ∀ x, 0 < x → Commute c (x + η⁻¹) := fun x hx => by
    have h₃ : η⁻¹ < x + η⁻¹ := lt_add_of_pos_left _ hx
    exact Commute.inv_right_iff₀.1 (h₁ _ (inv_pos.2 ((inv_pos.2 hη).trans h₃))
      (inv_lt_of_inv_lt₀ hη h₃))
  -- differences of large elements
  have h₃ : 0 < |x| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg x) one_pos
  have h₄ : 0 < x + (|x| + 1) := by
    rw [← add_assoc]
    exact add_pos_of_nonneg_of_pos (neg_le_iff_add_nonneg'.1 (neg_le.1 (neg_abs_le x))) one_pos
  simpa using (h₂ _ h₄).sub_right (h₂ _ h₃)

section Coordinate

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {ε : F}

/-- The function `x ↦ x / (ε - |x|)` is strictly increasing on `(-ε, ε)`. -/
theorem div_sub_abs_lt_div_sub_abs {x y : F} (hx : |x| < ε) (hy : |y| < ε) (hxy : x < y) :
    x / (ε - |x|) < y / (ε - |y|) := by
  have hε : 0 < ε := (abs_nonneg x).trans_lt hx
  rw [div_lt_div_iff₀ (sub_pos.2 hx) (sub_pos.2 hy)]
  rcases le_or_gt 0 x with h₁ | h₁
  · rw [abs_of_nonneg h₁, abs_of_pos (h₁.trans_lt hxy)]
    nlinarith
  · have h₂ := mul_neg_of_neg_of_pos h₁ (sub_pos.2 hy)
    rcases le_or_gt 0 y with h₃ | h₃
    · exact h₂.trans_le (mul_nonneg h₃ (sub_pos.2 hx).le)
    · rw [abs_of_neg h₁, abs_of_neg h₃]
      nlinarith

/-- The function `x ↦ x / (ε - |x|)` maps `(-ε, ε)` onto the field. -/
theorem exists_div_sub_abs_eq (hε : 0 < ε) (x : F) : ∃ y, |y| < ε ∧ y / (ε - |y|) = x := by
  have h₁ : 0 < 1 + |x| := add_pos_of_pos_of_nonneg one_pos (abs_nonneg x)
  have h₂ : |ε * x / (1 + |x|)| = ε * |x| / (1 + |x|) := by
    rw [abs_div, abs_mul, abs_of_pos hε, abs_of_pos h₁]
  refine ⟨ε * x / (1 + |x|), ?_, ?_⟩
  · rw [h₂, div_lt_iff₀ h₁]
    exact mul_lt_mul_of_pos_left (lt_one_add _) hε
  · rw [h₂]
    have h₃ : ε - ε * |x| / (1 + |x|) = ε / (1 + |x|) := by
      field_simp
      ring
    rw [h₃]
    field_simp

end Coordinate

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [L.IsOrdered]
  [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]

variable (L) in
/-- The interval `(lo, hi)` of `M` parametrizes a convex neighbourhood of `0` in the ordered
division ring `D`, and the relation `ι a * ι b * ι c + ι a' * ι b' * ι c' = ι a'' * ι b'' * ι c''`
between elements of the interval is definable. -/
structure IsRingChart {D : Type*} [DivisionRing D] [LinearOrder D] (lo hi o : M) (ι : M → D) :
    Prop where
  mem : o ∈ Ioo lo hi
  strictMonoOn : StrictMonoOn ι (Ioo lo hi)
  map_zero : ι o = 0
  ordConnected : (ι '' Ioo lo hi).OrdConnected
  definable : L.DefinableOver (univ : Set M) fun p : (Fin 3 → M) × (Fin 3 → M) × (Fin 3 → M) =>
    ((∀ i, p.1 i ∈ Ioo lo hi) ∧ (∀ i, p.2.1 i ∈ Ioo lo hi) ∧ ∀ i, p.2.2 i ∈ Ioo lo hi) ∧
      ι (p.1 0) * ι (p.1 1) * ι (p.1 2) + ι (p.2.1 0) * ι (p.2.1 1) * ι (p.2.1 2) =
        ι (p.2.2 0) * ι (p.2.2 1) * ι (p.2.2 2)

namespace IsRingChart

omit [L.IsOrdered] [L.OrderedStructure M] in
/-- **An ordered division ring with a definable interval is commutative.** -/
theorem mul_comm {D : Type w} [DivisionRing D] [LinearOrder D] [IsStrictOrderedRing D]
    {lo hi o : M} {ι : M → D} (h : IsRingChart L lo hi o ι) (x y : D) : x * y = y * x := by
  obtain ⟨ho, hmono, hzero, hconv, hrel⟩ := h
  have hmem : ∀ {a b c : M}, a ∈ Ioo lo hi → b ∈ Ioo lo hi → c ∈ Ioo lo hi →
      ∀ i, (![a, b, c] : Fin 3 → M) i ∈ Ioo lo hi :=
    vec_mem_box (a := fun _ => lo) (b := fun _ => hi)
  -- the elements `ι a > 0` are central
  have key : ∀ a ∈ Ioo lo hi, o < a → ∀ x, Commute (ι a) x := by
    intro a ha hoa
    have ha₀ : 0 < ι a := hzero ▸ hmono ho ha hoa
    let S : Set M := {b | b ∈ Ioo lo hi ∧ Commute (ι a) (ι b)}
    have hSdef : L.IsDefinableSetOver (univ : Set M) S := by
      have h₁ := hrel.comp (g := fun b : M => (![a, b, a], ![o, o, o], ![b, a, a]))
        ((DefinableOver.vecCons (.const_sort a) (.vecCons .id (.vecCons (.const_sort a)
          .vecEmpty))).prodMk ((DefinableOver.const_sort _).prodMk
            (.vecCons .id (.vecCons (.const_sort a) (.vecCons (.const_sort a) .vecEmpty)))))
      refine (congrArg _ (funext fun b => propext ?_)).mp h₁
      constructor
      · rintro ⟨⟨h₂, -, -⟩, h₃⟩
        refine ⟨h₂ 1, mul_right_cancel₀ ha₀.ne' ?_⟩
        simpa [hzero] using h₃
      · rintro ⟨h₂, h₃⟩
        refine ⟨⟨hmem ha h₂ ha, hmem ho ho ho, hmem h₂ ha ha⟩, ?_⟩
        have h₄ := congrArg (· * ι a) h₃.eq
        simpa [hzero] using h₄
    -- it is an infinite set, because it is closed under division by two
    have hSinf : S.Infinite := by
      intro hfin
      obtain ⟨b, ⟨⟨hb, hab⟩, hob⟩, hmin⟩ := exists_min_image (S ∩ Ioi o) id
        (hfin.subset inter_subset_left) ⟨a, ⟨ha, Commute.refl _⟩, hoa⟩
      have hb₀ : 0 < ι b := hzero ▸ hmono ho hb hob
      have h₁ : 0 < ι b * 2⁻¹ := mul_pos hb₀ (inv_pos.2 two_pos)
      have h₂ : ι b * 2⁻¹ < ι b :=
        mul_lt_of_lt_one_right hb₀ (inv_lt_one_of_one_lt₀ one_lt_two)
      obtain ⟨d, hd, hdb⟩ := hconv.out ⟨o, ho, hzero⟩ ⟨b, hb, rfl⟩ ⟨h₁.le, h₂.le⟩
      refine (hmin d ⟨⟨hd, ?_⟩, (hmono.lt_iff_lt ho hd).1 (by rwa [hzero, hdb])⟩).not_gt
        ((hmono.lt_iff_lt hd hb).1 (by rwa [hdb]))
      rw [hdb]
      exact hab.mul_right (Commute.ofNat_right (ι a) 2).inv_right₀
    obtain ⟨c, d, hcd, hsub⟩ := exists_Ioo_subset_of_infinite hSdef hSinf
    obtain ⟨m, hm₁, hm₂⟩ := exists_between hcd
    obtain ⟨m', hm₃, hm₄⟩ := exists_between hm₂
    have hm := hsub ⟨hm₁, hm₂⟩
    have hm' := hsub ⟨hm₁.trans hm₃, hm₄⟩
    refine commute_of_forall_mem_Ico (m := ι m) (sub_pos.2 (hmono hm.1 hm'.1 hm₃)) fun x hx => ?_
    rw [add_sub_cancel] at hx
    obtain ⟨b, hb, rfl⟩ := hconv.out ⟨m, hm.1, rfl⟩ ⟨m', hm'.1, rfl⟩ ⟨hx.1, hx.2.le⟩
    exact (hsub ⟨hm₁.trans_le ((hmono.le_iff_le hm.1 hb).1 hx.1),
      ((hmono.lt_iff_lt hb hm'.1).1 hx.2).trans hm₄⟩).2
  obtain ⟨a, ha₁, ha₂⟩ := exists_between ho.2
  have ha : a ∈ Ioo lo hi := ⟨ho.1.trans ha₁, ha₂⟩
  refine commute_of_forall_mem_Ico (m := 0) (hzero ▸ hmono ho ha ha₁ : 0 < ι a) (fun z hz => ?_) y
  rw [zero_add] at hz
  obtain ⟨b, hb, rfl⟩ := hconv.out ⟨o, ho, hzero⟩ ⟨a, ha, rfl⟩ ⟨hz.1, hz.2.le⟩
  rcases hz.1.eq_or_lt with h | h
  · rw [← h]
    exact Commute.zero_right x
  · exact (key b hb ((hmono.lt_iff_lt ho hb).1 (by rwa [hzero])) x).symm

omit [L.IsOMinimal M] in
/-- **A definable field from an ordered field with a definable interval.** If `ε = ι e > 0`, then
`q ↦ ι q / (ε - |ι q|)` maps an interval of `M` bijectively onto the field. -/
theorem exists_defField_of_field {F : Type w} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {lo hi o : M} {ι : M → F} (h : IsRingChart L lo hi o ι) :
    ∃ C : DefField L M F, range C.code ⊆ Ioo lo hi := by
  obtain ⟨ho, hmono, hzero, hconv, hrel⟩ := h
  -- a symmetric interval `(e', e)`
  obtain ⟨e', e, he', he, hoe, hee'⟩ :
      ∃ e' e, e' ∈ Ioo lo hi ∧ e ∈ Ioo lo hi ∧ o < e ∧ ι e' = -ι e := by
    obtain ⟨a, ha₁, ha₂⟩ := exists_between ho.2
    obtain ⟨b, hb₁, hb₂⟩ := exists_between ho.1
    have ha : a ∈ Ioo lo hi := ⟨ho.1.trans ha₁, ha₂⟩
    have hb : b ∈ Ioo lo hi := ⟨hb₁, hb₂.trans ho.2⟩
    have hε : 0 < min (ι a) (-ι b) :=
      lt_min (hzero ▸ hmono ho ha ha₁) (neg_pos.2 (hzero ▸ hmono hb ho hb₂))
    obtain ⟨e, he, hee⟩ := hconv.out ⟨o, ho, hzero⟩ ⟨a, ha, rfl⟩ ⟨hε.le, min_le_left _ _⟩
    obtain ⟨e', he', hee'⟩ := hconv.out ⟨b, hb, rfl⟩ ⟨o, ho, hzero⟩
      ⟨le_neg_of_le_neg (min_le_right (ι a) _), neg_nonpos.2 hε.le⟩
    exact ⟨e', e, he', he, (hmono.lt_iff_lt ho he).1 (by rwa [hzero, hee]), by rw [hee, hee']⟩
  have hε : 0 < ι e := hzero ▸ hmono ho he hoe
  have hsub : Ioo e' e ⊆ Ioo lo hi := Ioo_subset_Ioo he'.1.le he.2.le
  have habs : ∀ q ∈ Ioo e' e, |ι q| < ι e := fun q hq =>
    abs_lt.2 ⟨hee' ▸ hmono he' (hsub hq) hq.1, hmono (hsub hq) he hq.2⟩
  -- three elements of the interval as an argument of the relation
  have hmem : ∀ {a b c : M}, a ∈ Ioo lo hi → b ∈ Ioo lo hi → c ∈ Ioo lo hi →
      ∀ i, (![a, b, c] : Fin 3 → M) i ∈ Ioo lo hi :=
    vec_mem_box (a := fun _ => lo) (b := fun _ => hi)
  have hvec : ∀ {X : Type w} [PlotSpace L M X] {f g h : X → M}, L.DefinableOver (univ : Set M) f →
      L.DefinableOver (univ : Set M) g → L.DefinableOver (univ : Set M) h →
        L.DefinableOver (univ : Set M) fun x => (![f x, g x, h x] : Fin 3 → M) :=
    fun hf hg hh => .vecCons hf (.vecCons hg (.vecCons hh .vecEmpty))
  have hIoo : L.DefinableOver (univ : Set M) fun q : M => q ∈ Ioo e' e :=
    isDefinableSetOver_Ioo e' e
  -- the function `ε - |x|` in the coordinates
  have hex : ∀ q ∈ Ioo e' e, ∃ r ∈ Ioo lo hi, ι r = ι e - |ι q| := fun q hq =>
    hconv.out ⟨o, ho, hzero⟩ ⟨e, he, rfl⟩
      ⟨(sub_pos.2 (habs q hq)).le, sub_le_self _ (abs_nonneg _)⟩
  have hP : L.DefinableOver (univ : Set M) fun z : M × M =>
      (z.1 ∈ Ioo e' e ∧ z.2 ∈ Ioo lo hi) ∧ ι z.2 = ι e - |ι z.1| := by
    have he₁ : ∀ {X : Type w} [PlotSpace L M X], L.DefinableOver (univ : Set M) fun _ : X => e :=
      .const_sort e
    have h₁ := hrel.comp (g := fun z : M × M => (![z.2, e, e], ![z.1, e, e], ![e, e, e]))
      ((hvec .snd he₁ he₁).prodMk ((hvec .fst he₁ he₁).prodMk (hvec he₁ he₁ he₁)))
    have h₂ := hrel.comp (g := fun z : M × M => (![e, e, e], ![z.1, e, e], ![z.2, e, e]))
      ((hvec he₁ he₁ he₁).prodMk ((hvec .fst he₁ he₁).prodMk (hvec .snd he₁ he₁)))
    refine (DefinableOver.and (.and (hIoo.comp .fst) (definableOver_mem_Ioo .snd lo hi))
      (.or (.and (.le (.const_sort o) .fst) h₁) (.and (.lt .fst (.const_sort o)) h₂))).congr'
        fun ⟨q, r⟩ => propext (and_congr_right fun ⟨hq, hr⟩ => ?_)
    have hpos : ι e * ι e ≠ 0 := (mul_pos hε hε).ne'
    have hq' := hsub hq
    rcases le_or_gt o q with h | h
    · rw [abs_of_nonneg (hzero ▸ (hmono.le_iff_le ho hq').2 h)]
      simp only [h, h.not_gt, true_and, false_and, or_false]
      refine ⟨fun h₃ => eq_sub_of_add_eq (mul_right_cancel₀ hpos ?_),
        fun h₃ => ⟨⟨hmem hr he he, hmem hq' he he, hmem he he he⟩, ?_⟩⟩
      · have h₄ : ι r * ι e * ι e + ι q * ι e * ι e = ι e * ι e * ι e := h₃.2
        linear_combination h₄
      · change ι r * ι e * ι e + ι q * ι e * ι e = ι e * ι e * ι e
        rw [h₃]
        ring
    · rw [abs_of_neg (hzero ▸ hmono hq' ho h), sub_neg_eq_add]
      simp only [h, h.not_ge, true_and, false_and, false_or]
      refine ⟨fun h₃ => mul_right_cancel₀ hpos ?_,
        fun h₃ => ⟨⟨hmem he he he, hmem hq' he he, hmem hr he he⟩, ?_⟩⟩
      · have h₄ : ι e * ι e * ι e + ι q * ι e * ι e = ι r * ι e * ι e := h₃.2
        linear_combination -h₄
      · change ι e * ι e * ι e + ι q * ι e * ι e = ι r * ι e * ι e
        rw [h₃]
        ring
  have : Nonempty M := ⟨o⟩
  obtain ⟨c, hcdef, hcu⟩ := exists_definableOver_of_unique
    (P := fun q r => (q ∈ Ioo e' e ∧ r ∈ Ioo lo hi) ∧ ι r = ι e - |ι q|) hP
  have hc : ∀ q ∈ Ioo e' e, c q ∈ Ioo lo hi ∧ ι (c q) = ι e - |ι q| := fun q hq => by
    obtain ⟨r, hr, hrq⟩ := hex q hq
    rw [hcu q r ⟨⟨hq, hr⟩, hrq⟩ fun r' hr' => hmono.injOn hr'.1.2 hr (hr'.2.trans hrq.symm)]
    exact ⟨hr, hrq⟩
  -- the element of the field that is represented by `q`, and the inverse map
  let t : M → F := fun q => ι q / (ι e - |ι q|)
  have htmono : StrictMonoOn t (Ioo e' e) := fun q hq q' hq' h =>
    div_sub_abs_lt_div_sub_abs (habs q hq) (habs q' hq') (hmono (hsub hq) (hsub hq') h)
  have hsurj : ∀ x, ∃ q ∈ Ioo e' e, t q = x := fun x => by
    obtain ⟨y, hy, hyx⟩ := exists_div_sub_abs_eq hε x
    obtain ⟨hy₁, hy₂⟩ := abs_lt.1 hy
    obtain ⟨q, hq, rfl⟩ := hconv.out ⟨e', he', hee'⟩ ⟨e, he, rfl⟩ ⟨hy₁.le, hy₂.le⟩
    exact ⟨q, ⟨(hmono.lt_iff_lt he' hq).1 (by rwa [hee']), (hmono.lt_iff_lt hq he).1 hy₂⟩, hyx⟩
  choose code hcode hcodet using hsurj
  have htcode : ∀ q ∈ Ioo e' e, code (t q) = q := fun q hq =>
    htmono.injOn (hcode _) hq (hcodet _)
  have ht : ∀ q ∈ Ioo e' e, 0 < ι (c q) ∧ ι q = t q * ι (c q) := fun q hq => by
    have h₁ : 0 < ι e - |ι q| := sub_pos.2 (habs q hq)
    rw [(hc q hq).2]
    exact ⟨h₁, (div_mul_cancel₀ _ h₁.ne').symm⟩
  -- an operation is definable if it is given by a definable relation in the coordinates
  have key : ∀ (op : F → F → F) {R : (Fin 3 → M) → Prop}, L.DefinableOver (univ : Set M) R →
      (∀ z : Fin 3 → M, (∀ i, z i ∈ Ioo e' e) → (R z ↔ op (t (z 0)) (t (z 1)) = t (z 2))) →
        (univ : Set M).Definable L
          {z : Fin 3 → M | ∃ x y, z = ![code x, code y, code (op x y)]} := by
    intro op R hR hRz
    refine definableOver_iff_definable.1 ((congrArg _ (funext fun z => propext ?_)).mp
      (DefinableOver.and (.forall_finite fun i => hIoo.comp (.apply i)) hR))
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨t (z 0), t (z 1), ?_⟩
      rw [(hRz z h₁).1 h₂, htcode _ (h₁ 0), htcode _ (h₁ 1), htcode _ (h₁ 2)]
      funext i
      fin_cases i <;> rfl
    · rintro ⟨x, y, rfl⟩
      have h₁ : ∀ i, (![code x, code y, code (op x y)] : Fin 3 → M) i ∈ Ioo e' e := fun i => by
        fin_cases i <;> exact hcode _
      refine ⟨h₁, (hRz _ h₁).2 ?_⟩
      change op (t (code x)) (t (code y)) = t (code (op x y))
      rw [hcodet, hcodet, hcodet]
  have hz : ∀ i, L.DefinableOver (univ : Set M) fun z : Fin 3 → M => z i := fun i => .apply i
  have hcz : ∀ i, L.DefinableOver (univ : Set M) fun z : Fin 3 → M => c (z i) := fun i =>
    hcdef.comp (hz i)
  refine ⟨⟨code, fun x y hxy => (htmono.lt_iff_lt (hcode x) (hcode y)).1 (by rwa [hcodet, hcodet]),
    ?_, key (· + ·) (hrel.comp (g := fun z : Fin 3 → M => (![z 0, c (z 1), c (z 2)],
      ![z 1, c (z 0), c (z 2)], ![z 2, c (z 0), c (z 1)])) ((hvec (hz 0) (hcz 1) (hcz 2)).prodMk
        ((hvec (hz 1) (hcz 0) (hcz 2)).prodMk (hvec (hz 2) (hcz 0) (hcz 1))))) fun z hz => ?_,
    key (· * ·) (hrel.comp (g := fun z : Fin 3 → M => (![z 0, z 1, c (z 2)],
      ![o, o, o], ![z 2, c (z 0), c (z 1)])) ((hvec (hz 0) (hz 1) (hcz 2)).prodMk
        ((DefinableOver.const_sort _).prodMk (hvec (hz 2) (hcz 0) (hcz 1)))))
          fun z hz => ?_⟩, ?_⟩
  · have h₁ : range code = Ioo e' e :=
      (range_subset_iff.2 hcode).antisymm fun q hq => ⟨t q, htcode q hq⟩
    rw [h₁]
    exact ordConnected_Ioo
  · obtain ⟨h₀, h₀'⟩ := ht _ (hz 0)
    obtain ⟨h₁, h₁'⟩ := ht _ (hz 1)
    obtain ⟨h₂, h₂'⟩ := ht _ (hz 2)
    have h₃ := (mul_pos (mul_pos h₀ h₁) h₂).ne'
    have h₄ : ι (z 0) * ι (c (z 1)) * ι (c (z 2)) + ι (z 1) * ι (c (z 0)) * ι (c (z 2)) =
        ι (z 2) * ι (c (z 0)) * ι (c (z 1)) ↔ t (z 0) + t (z 1) = t (z 2) := by
      rw [h₀', h₁', h₂']
      constructor
      · intro h
        exact mul_right_cancel₀ h₃ (by linear_combination h)
      · intro h
        rw [← h]
        ring
    refine Iff.trans ⟨fun h => h.2, fun h => ⟨⟨?_, ?_, ?_⟩, h⟩⟩ h₄
    · exact hmem (hsub (hz 0)) (hc _ (hz 1)).1 (hc _ (hz 2)).1
    · exact hmem (hsub (hz 1)) (hc _ (hz 0)).1 (hc _ (hz 2)).1
    · exact hmem (hsub (hz 2)) (hc _ (hz 0)).1 (hc _ (hz 1)).1
  · obtain ⟨h₀, h₀'⟩ := ht _ (hz 0)
    obtain ⟨h₁, h₁'⟩ := ht _ (hz 1)
    obtain ⟨h₂, h₂'⟩ := ht _ (hz 2)
    have h₃ := (mul_pos (mul_pos h₀ h₁) h₂).ne'
    have h₄ : ι (z 0) * ι (z 1) * ι (c (z 2)) + ι o * ι o * ι o =
        ι (z 2) * ι (c (z 0)) * ι (c (z 1)) ↔ t (z 0) * t (z 1) = t (z 2) := by
      rw [h₀', h₁', h₂', hzero]
      constructor
      · intro h
        exact mul_right_cancel₀ h₃ (by linear_combination h)
      · intro h
        rw [← h]
        ring
    refine Iff.trans ⟨fun h => h.2, fun h => ⟨⟨?_, ?_, ?_⟩, h⟩⟩ h₄
    · exact hmem (hsub (hz 0)) (hsub (hz 1)) (hc _ (hz 2)).1
    · exact hmem ho ho ho
    · exact hmem (hsub (hz 2)) (hc _ (hz 0)).1 (hc _ (hz 1)).1
  · rintro - ⟨x, rfl⟩
    exact hsub (hcode x)

/-- **A definable field from an ordered division ring with a definable interval.** -/
theorem exists_defField {D : Type w} [DivisionRing D] [LinearOrder D] [IsStrictOrderedRing D]
    {lo hi o : M} {ι : M → D} (h : IsRingChart L lo hi o ι) :
    ∃ (F : Type w) (_ : Field F) (_ : LinearOrder F) (C : DefField L M F),
      IsStrictOrderedRing F ∧ range C.code ⊆ Ioo lo hi := by
  let hF : Field D := { ‹DivisionRing D› with mul_comm := h.mul_comm }
  obtain ⟨C, hC⟩ := exists_defField_of_field (F := D) h
  exact ⟨D, hF, inferInstance, C, inferInstance, hC⟩

end IsRingChart

end P0109.General
