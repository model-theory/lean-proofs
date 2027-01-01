module

public import Formalized.P0112.ValueOne.Configuration
import Formalized.Common.Hyperimaginary.Forking

/-!
# A definable equivalence relation

Let `F` be an equivalence relation as in `Formalized.P0112.ValueOne.EquivOn`, on the set `P` of the
conjugates of `y₀` over `A`. Under a condition on a definable set `ψ` of pairs we find a definable
equivalence relation `E` such that

* `E y y'` is true if `y` and `y'` are the first two members of a sequence that is indiscernible
  over `A` and a member of the class of `y`;
* if `y₀` and `y` are equivalent for `E`, then their classes for `F` are near.

For `y, z ∈ P` we ask: is there an element `x` such that `(x, s i)` belongs to `ψ` for all members
`s i` of a configuration for `y` and `z`, `i < 2N`? By `P0112.IsConfig.exists_forall_mem` the answer
does not depend on the configuration. So the answers "yes" and "no" are both type-definable, and
there is a definable relation `R` that gives the answer. We put `E y y'` if `R y z` and `R y' z` are
equivalent for all `z` in a suitable definable set that contains `P`.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Cardinal Set FirstOrder FirstOrder.Language

namespace P0112

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {κ : Cardinal.{w}}
  {A : Set 𝕄} {α : Type u₁} {β : Type u₂} {γ : Type u₃} {δ : Type*} {ι : Type*} {y₀ y₁ : α → 𝕄}
  {F : (α → 𝕄) → (α → 𝕄) → Prop}

variable [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ A]

include κ

/-- The conjugates of a tuple form a type-definable set. -/
theorem typeDefinable_setOf_conjOver [SmallerThan κ α] (y₀ : α → 𝕄) :
    A.TypeDefinable L {y | L.ConjOver A y₀ y} := by
  simpa only [conjOver_iff_sameTypeOver] using typeDefinable_setOf_sameTypeOver (L := L) y₀

section

variable [IsSimpleIn L 𝕄]

/-- Let `(c, x)` have a given type over `A`. The condition that `x` is independent from `d` over
`A ∪ {c}` is type-definable. -/
theorem typeDefinable_setOf_conjOver_forkIndep [SmallerThan κ ι] [SmallerThan κ δ]
    [SmallerThan κ γ] [Nonempty ι] (c : ι → 𝕄) (a : γ → 𝕄) :
    A.TypeDefinable L {w : (ι ⊕ δ) ⊕ γ → 𝕄 |
      L.ConjOver A (Sum.elim c a) (Sum.elim (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inr)) ∧
        L.ForkIndep (A ∪ range (w ∘ Sum.inl ∘ Sum.inl)) (range (w ∘ Sum.inr))
          (range (w ∘ Sum.inl ∘ Sum.inr))} := by
  let i₀ : ι := Classical.arbitrary ι
  let g : (((A ⊕ ι) ⊕ δ) ⊕ ((A ⊕ ι) ⊕ δ)) ⊕ γ → ((ι ⊕ δ) ⊕ γ) ⊕ A :=
    Sum.elim (Sum.elim
      (Sum.elim (Sum.elim Sum.inr fun i => .inl (.inl (.inl i))) fun _ => .inl (.inl (.inl i₀)))
      (Sum.elim (Sum.elim Sum.inr fun i => .inl (.inl (.inl i))) fun d => .inl (.inl (.inr d))))
      fun k => .inl (.inr k)
  have h := ((typeDefinable_setOf_forkIndep (L := L) a (Sum.elim (Sum.elim ((↑) : A → 𝕄) c)
    fun _ : δ => c i₀)).preimage_comp g).fix_right ((↑) : A → 𝕄)
  rw [Subtype.range_coe, empty_union] at h
  convert h using 1
  ext w
  have h₁ : (range fun i => Sum.elim w ((↑) : A → 𝕄) (g (.inl (.inl i)))) =
      A ∪ range (w ∘ Sum.inl ∘ Sum.inl) := by
    ext x
    constructor
    · rintro ⟨(i | i) | i, rfl⟩
      · exact .inl i.2
      · exact .inr ⟨i, rfl⟩
      · exact .inr ⟨i₀, rfl⟩
    · rintro (hx | ⟨i, rfl⟩)
      · exact ⟨.inl (.inl ⟨x, hx⟩), rfl⟩
      · exact ⟨.inl (.inr i), rfl⟩
  have h₂ : (range fun i => Sum.elim w ((↑) : A → 𝕄) (g (.inl (.inr i)))) =
      (A ∪ range (w ∘ Sum.inl ∘ Sum.inl)) ∪ range (w ∘ Sum.inl ∘ Sum.inr) := by
    ext x
    constructor
    · rintro ⟨(i | i) | i, rfl⟩
      · exact .inl (.inl i.2)
      · exact .inl (.inr ⟨i, rfl⟩)
      · exact .inr ⟨i, rfl⟩
    · rintro ((hx | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact ⟨.inl (.inl ⟨x, hx⟩), rfl⟩
      · exact ⟨.inl (.inr i), rfl⟩
      · exact ⟨.inr i, rfl⟩
  rw [mem_ofPred_eq, mem_ofPred_eq, mem_preimage, mem_ofPred_eq]
  simp only [Function.comp_apply]
  rw [h₁, h₂]
  constructor
  · rintro ⟨⟨σ, hσ, hσw⟩, hind⟩
    refine ⟨σ, ?_, fun k => congr_fun hσw (.inr k), ?_⟩
    swap
    · change L.ForkIndep _ (range (w ∘ Sum.inr)) _
      indep only [hind]
    rintro ((i | i) | i)
    · exact hσ _ i.2
    · exact congr_fun hσw (.inl i)
    · exact congr_fun hσw (.inl i₀)
  · rintro ⟨σ, hσ, hσ', hind⟩
    refine ⟨⟨σ, fun x hx => hσ (.inl (.inl ⟨x, hx⟩)), funext fun i => ?_⟩, ?_⟩
    · rcases i with i | i
      · exact hσ (.inl (.inr i))
      · exact hσ' i
    · exact hind.mono_right subset_union_right

variable [SmallerThan κ α]

/-- The configurations form a type-definable set. -/
theorem typeDefinable_setOf_isConfig [Nonempty α] (y₀ y₁ : α → 𝕄) :
    A.TypeDefinable L {w : (α ⊕ α) ⊕ (ℕ × α) → 𝕄 | IsConfig L A y₀ y₁ (w ∘ Sum.inl ∘ Sum.inl)
      (w ∘ Sum.inl ∘ Sum.inr) fun k i => w (.inr (k, i))} := by
  have : {w : (α ⊕ α) ⊕ (ℕ × α) → 𝕄 | IsConfig L A y₀ y₁ (w ∘ Sum.inl ∘ Sum.inl)
      (w ∘ Sum.inl ∘ Sum.inr) fun k i => w (.inr (k, i))} =
      ⋂ k : ℕ, (fun w : (α ⊕ α) ⊕ (ℕ × α) → 𝕄 => w ∘ (Sum.elim (Sum.elim
        (if k % 2 = 0 then Sum.inl ∘ Sum.inl else Sum.inl ∘ Sum.inr)
          (Sum.elim Sum.inl fun p : Iio k × α => Sum.inr (p.1.1, p.2)))
            fun i => Sum.inr (k, i) : (α ⊕ ((α ⊕ α) ⊕ (Iio k × α))) ⊕ α → (α ⊕ α) ⊕ (ℕ × α))) ⁻¹'
        {w | L.ConjOver A (Sum.elim y₀ y₁) (Sum.elim (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inr)) ∧
          L.ForkIndep (A ∪ range (w ∘ Sum.inl ∘ Sum.inl)) (range (w ∘ Sum.inr))
            (range (w ∘ Sum.inl ∘ Sum.inr))} := by
    ext w
    rw [mem_iInter]
    refine forall_congr' fun k => ?_
    rw [mem_preimage, mem_ofPred_eq]
    have h₁ : center (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inl ∘ Sum.inr) k =
        w ∘ (if k % 2 = 0 then Sum.inl ∘ Sum.inl else Sum.inl ∘ Sum.inr) := by
      unfold center
      split_ifs <;> rfl
    have h₂ : range (w ∘ Sum.inl ∘ Sum.inl) ∪ range (w ∘ Sum.inl ∘ Sum.inr) ∪
        entries (fun k i => w (.inr (k, i))) (Iio k) =
          range (w ∘ Sum.elim Sum.inl fun p : Iio k × α => Sum.inr (p.1.1, p.2)) := by
      ext x
      constructor
      · rintro ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, hj, i, rfl⟩)
        · exact ⟨.inl (.inl i), rfl⟩
        · exact ⟨.inl (.inr i), rfl⟩
        · exact ⟨.inr (⟨j, hj⟩, i), rfl⟩
      · rintro ⟨(i | i) | ⟨j, i⟩, rfl⟩
        · exact .inl (.inl ⟨i, rfl⟩)
        · exact .inl (.inr ⟨i, rfl⟩)
        · exact .inr ⟨j.1, j.2, i, rfl⟩
    rw [h₁, h₂]
    rfl
  rw [this]
  exact .iInter fun k => (typeDefinable_setOf_conjOver_forkIndep y₀ y₁).preimage_comp _

end

/-- The relation `Link` is type-definable. -/
theorem typeDefinable_setOf_link [SmallerThan κ α] (hF : IsEquivOn L A y₀ F) :
    A.TypeDefinable L {w : α ⊕ α → 𝕄 | Link L A F (w ∘ Sum.inl) (w ∘ Sum.inr)} := by
  -- the variables are the two tuples, the member `v` of the class, and the rest of the sequence
  let f : ℕ × ((A ⊕ α) ⊕ α) → ((α ⊕ α) ⊕ (α ⊕ (ℕ × α))) ⊕ A := fun p =>
    Sum.elim (Sum.elim Sum.inr fun i => .inl (.inr (.inl i)))
      (fun i => p.1.casesOn (.inl (.inl (.inl i))) fun n =>
        n.casesOn (.inl (.inl (.inr i))) fun n => .inl (.inr (.inr (n, i)))) p.2
  have h₁ := ((typeDefinable_setOf_isIndiscernibleSeq (L := L) (𝕄 := 𝕄)
    (δ := (A ⊕ α) ⊕ α)).preimage_comp f).fix_right ((↑) : A → 𝕄)
  rw [Subtype.range_coe, empty_union] at h₁
  have h₂ := hF.typeDefinable.preimage_comp
    (Sum.elim (fun i => .inr (.inl i)) fun i => .inl (.inl i) : α ⊕ α → (α ⊕ α) ⊕ (α ⊕ (ℕ × α)))
  have h₃ := (h₂.inter h₁).exists_sumElim
  have key (w : α ⊕ α → 𝕄) (v : α → 𝕄) (I : ℕ → α → 𝕄) (hI₀ : I 0 = w ∘ Sum.inl)
      (hI₁ : I 1 = w ∘ Sum.inr) : (fun (n : ℕ) (i : (A ⊕ α) ⊕ α) => Sum.elim (Sum.elim w
        (Sum.elim v fun p : ℕ × α => I (p.1 + 2) p.2)) ((↑) : A → 𝕄) (f (n, i))) =
          fun n => Sum.elim (Sum.elim ((↑) : A → 𝕄) v) (I n) := by
    funext n i
    rcases i with (i | i) | i
    · rfl
    · rfl
    · rcases n with _ | _ | n
      · exact (congr_fun hI₀ i).symm
      · exact (congr_fun hI₁ i).symm
      · rfl
  convert h₃ using 1
  ext w
  constructor
  · rintro ⟨v, I, hv, hI, hI₀, hI₁⟩
    refine ⟨Sum.elim v fun p => I (p.1 + 2) p.2, hv, ?_⟩
    have : L.IsIndiscernibleSeq (∅ ∪ range (Sum.elim ((↑) : A → 𝕄) v)) I := by
      rwa [Sum.elim_range, Subtype.range_coe, empty_union]
    have := this.sumElim_const
    rw [← key w v I hI₀ hI₁] at this
    exact this
  · rintro ⟨u, hu, hI⟩
    let I : ℕ → α → 𝕄 := fun n => n.casesOn (w ∘ Sum.inl) fun n =>
      n.casesOn (w ∘ Sum.inr) fun n i => u (.inr (n, i))
    refine ⟨u ∘ Sum.inl, I, hu, ?_, rfl, rfl⟩
    have h := key w (u ∘ Sum.inl) I rfl rfl
    have hu' : (Sum.elim (u ∘ Sum.inl) fun p : ℕ × α => I (p.1 + 2) p.2) = u := by
      funext i
      rcases i with i | i <;> rfl
    rw [hu'] at h
    have h' : L.IsIndiscernibleSeq ∅ fun n => Sum.elim (Sum.elim ((↑) : A → 𝕄) (u ∘ Sum.inl))
        (I n) := by
      rw [← h]
      exact hI
    have := h'.of_sumElim_const
    rwa [Sum.elim_range, Subtype.range_coe, empty_union] at this

omit [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ A] in
omit κ in
/-- Classes with equivalent representatives are near at the same time. -/
theorem Near.congr {y z y' z' : α → 𝕄} (h : Near L A F y z) (hF : IsEquivOn L A y₀ F)
    (hy : F y' y) (hz : F z' z) : Near L A F y' z' := fun a b ha hb => by
  obtain ⟨⟨c, hc, hc'⟩, d, hd, hd'⟩ := h a b (hF.trans ha hy) (hF.trans hb hz)
  exact ⟨⟨c, hF.trans hc (hF.symm hy), hc'⟩, d, hF.trans hd (hF.symm hz), hd'⟩

/-- **The definable relation.** Let `ψ` be a definable set of pairs such that the classes of `y` and
`z` are near if `(x, y)` and `(x, z)` belong to `ψ`. We assume that one configuration for `y₀` and
`y₀` has an element `x` such that `(x, s i)` belongs to `ψ` for all `i < 2N`, and that such an
element `x` is always independent from one of the `N` pairs of the configuration. Then there is a
definable set `R` of pairs such that the fibres `R y = {z | (y, z) ∈ R}` have two properties:
linked tuples have the same fibre, and if `y₀` and `y` have the same fibre, then their classes are
near. -/
theorem exists_definable_fibres [IsSimpleIn L 𝕄] [Finite α] [Nonempty α] [Finite β]
    (hF : IsEquivOn L A y₀ F) {m : ℕ} (hm : IsClassRank L κ A F y₀ m) {ψ : Set (β ⊕ α → 𝕄)}
    (hψ : A.Definable L ψ) {N : ℕ} (hN₀ : 0 < N)
    (hnear : ∀ x y z, L.ConjOver A y₀ y → L.ConjOver A y₀ z → Sum.elim x y ∈ ψ →
      Sum.elim x z ∈ ψ → Near L A F y z)
    (hrefl : ∀ y₁ s, IsGenericCopy L κ A F m y₀ y₁ → IsConfig L A y₀ y₁ y₀ y₀ s →
      ∃ x : β → 𝕄, ∀ i < 2 * N, Sum.elim x (s i) ∈ ψ)
    (hN : ∀ y₁ y z s x, IsGenericCopy L κ A F m y₀ y₁ → IsConfig L A y₀ y₁ y z s → Near L A F y z →
      (∀ i < 2 * N, Sum.elim x (s i) ∈ ψ) → ∀ M : Set 𝕄, SmallerThan κ M → IsModelSet L M →
        A ⊆ M → L.IndepFam M (fun k => range (s k)) →
          ∃ j < N, L.ForkIndep M (range x) (range (s (2 * j)) ∪ range (s (2 * j + 1)))) :
    ∃ R : Set (α ⊕ α → 𝕄), A.Definable L R ∧
      (∀ y y', Link L A F y y' → ∀ z, Sum.elim y z ∈ R ↔ Sum.elim y' z ∈ R) ∧
        ∀ y, L.ConjOver A y₀ y → (∀ z, Sum.elim y₀ z ∈ R ↔ Sum.elim y z ∈ R) →
          Near L A F y₀ y := by
  obtain ⟨y₁, h₁⟩ := exists_isGenericCopy hF hm
  -- the two answers
  let X : Set (ℕ × α → 𝕄) := {s | ∃ x : β → 𝕄, ∀ i < 2 * N, Sum.elim x (fun k => s (i, k)) ∈ ψ}
  have hX : A.Definable L X := by
    have : A.Definable L {w : (ℕ × α) ⊕ β → 𝕄 | ∀ i : Fin (2 * N),
        w ∘ (Sum.elim Sum.inr fun k => Sum.inl ((i : ℕ), k)) ∈ ψ} := by
      rw [ofPred_forall]
      exact definable_iInter_of_finite fun i => hψ.preimage_comp _
    convert this.exists_tuple using 1
    ext s
    refine exists_congr fun x => ⟨fun h i => ?_, fun h i hi => ?_⟩
    · convert h i i.2 using 1
      funext k
      rcases k with k | k <;> rfl
    · convert h ⟨i, hi⟩ using 1
      funext k
      rcases k with k | k <;> rfl
  let Q (Z : Set (ℕ × α → 𝕄)) : Set (α ⊕ α → 𝕄) := {w | ∃ s : ℕ × α → 𝕄,
    Sum.elim w s ∈ {w : (α ⊕ α) ⊕ (ℕ × α) → 𝕄 | IsConfig L A y₀ y₁ (w ∘ Sum.inl ∘ Sum.inl)
      (w ∘ Sum.inl ∘ Sum.inr) fun k i => w (.inr (k, i))} ∩ (fun w => w ∘ Sum.inr) ⁻¹' Z}
  have hQ {Z : Set (ℕ × α → 𝕄)} (hZ : A.Definable L Z) : A.TypeDefinable L (Q Z) :=
    ((typeDefinable_setOf_isConfig y₀ y₁).inter
      (hZ.preimage_comp Sum.inr).typeDefinable).exists_sumElim
  have hQ_iff {Z : Set (ℕ × α → 𝕄)} {y z : α → 𝕄} : Sum.elim y z ∈ Q Z ↔
      ∃ s, IsConfig L A y₀ y₁ y z s ∧ (fun p : ℕ × α => s p.1 p.2) ∈ Z :=
    ⟨fun ⟨s, hs, hsZ⟩ => ⟨fun k i => s (k, i), hs, hsZ⟩, fun ⟨s, hs, hsZ⟩ =>
      ⟨fun p => s p.1 p.2, hs, hsZ⟩⟩
  have hQP {y z : α → 𝕄} (h : Sum.elim y z ∈ Q X) :
      L.ConjOver A y₀ y ∧ L.ConjOver A y₀ z ∧ Near L A F y z := by
    obtain ⟨s, hs, x, hx⟩ := hQ_iff.1 h
    have h₂ := hs.rel hF (h₁.rel hF)
    have h₃ : F (s 0) y := h₂ 0
    have h₄ : F (s 1) z := h₂ 1
    exact ⟨hF.conjOver_right h₃, hF.conjOver_right h₄, (hnear x _ _ (hF.conjOver h₃)
      (hF.conjOver h₄) (hx 0 (by omega)) (hx 1 (by omega))).congr hF (hF.symm h₃) (hF.symm h₄)⟩
  -- the answer does not depend on the configuration, and it is the same for linked tuples
  have hchange {y y' z : α → 𝕄} (hyy' : Link L A F y y' ∨ Link L A F y' y)
      (h : Sum.elim y z ∈ Q X) (h' : Sum.elim y' z ∈ Q Xᶜ) : False := by
    obtain ⟨hy, hz, hyz⟩ := hQP h
    obtain ⟨s, hs, x, hx⟩ := hQ_iff.1 h
    obtain ⟨s', hs', hx'⟩ := hQ_iff.1 h'
    exact hx' (hs.exists_forall_mem hF hm h₁ hyz hz hyy' hψ
      (hN y₁ y z s x h₁ hs hyz hx) hs' hx)
  have hlink {y : α → 𝕄} (hy : L.ConjOver A y₀ y) : Link L A F y y :=
    ⟨y, fun _ => y, hF.refl hy,
      isIndiscernibleSeq_iff_sameTypeOver.2 fun _ _ _ _ _ => .refl _ _, rfl, rfl⟩
  obtain ⟨R₀, hR₀, hQR₀, hR₀'⟩ := (hQ hX).exists_definable_superset (κ := κ) (hQ hX.compl)
    (K := Unit) (fun _ => id) fun w hw => ⟨(), fun hw' => by
      rw [Function.comp_id, ← Sum.elim_comp_inl_inr w] at hw'
      rw [← Sum.elim_comp_inl_inr w] at hw
      exact hchange (.inl (hlink (hQP hw').1)) hw' hw⟩
  have hR₀_iff {y z : α → 𝕄} (hy : L.ConjOver A y₀ y) (hz : L.ConjOver A y₀ z) :
      (Sum.elim y z ∈ R₀ → Sum.elim y z ∈ Q X) ∧ (Sum.elim y z ∉ R₀ → Sum.elim y z ∈ Q Xᶜ) := by
    obtain ⟨s, hs⟩ := exists_isConfig (κ := κ) y₁ hy hz
    by_cases h : (fun p : ℕ × α => s p.1 p.2) ∈ X
    · have h' : Sum.elim y z ∈ Q X := hQ_iff.2 ⟨s, hs, h⟩
      exact ⟨fun _ => h', fun h'' => absurd (hQR₀ h') h''⟩
    · have h' : Sum.elim y z ∈ Q Xᶜ := hQ_iff.2 ⟨s, hs, h⟩
      obtain ⟨-, h''⟩ := hR₀' _ h'
      exact ⟨fun h => absurd h h'', fun _ => h'⟩
  -- a definable set that contains all conjugates of `y₀` and only good elements `z`
  let f₁ : α ⊕ α → (α ⊕ α) ⊕ α := Sum.map Sum.inl id
  let f₂ : α ⊕ α → (α ⊕ α) ⊕ α := Sum.map Sum.inr id
  have hf₁ (y y' z : α → 𝕄) : Sum.elim (Sum.elim y y') z ∘ f₁ = Sum.elim y z := by
    funext i
    rcases i with i | i <;> rfl
  have hf₂ (y y' z : α → 𝕄) : Sum.elim (Sum.elim y y') z ∘ f₂ = Sum.elim y' z := by
    funext i
    rcases i with i | i <;> rfl
  obtain ⟨θ, hθ, hPθ, hθY⟩ := (typeDefinable_setOf_conjOver (L := L) (κ := κ) (A := A)
    y₀).exists_definable_superset (κ := κ) (D := A) (K := Unit)
    (Y := ((fun w => w ∘ Sum.inl) ⁻¹' {w : α ⊕ α → 𝕄 | Link L A F (w ∘ Sum.inl) (w ∘ Sum.inr)}) ∩
      (((fun w => w ∘ f₁) ⁻¹' R₀ ∩ (fun w => w ∘ f₂) ⁻¹' R₀)ᶜ ∩
        ((fun w => w ∘ f₁) ⁻¹' R₀ᶜ ∩ (fun w => w ∘ f₂) ⁻¹' R₀ᶜ)ᶜ))
    (((typeDefinable_setOf_link hF).preimage_comp Sum.inl).inter
      (((hR₀.preimage_comp f₁).inter (hR₀.preimage_comp f₂)).compl.inter
        ((hR₀.compl.preimage_comp f₁).inter
          (hR₀.compl.preimage_comp f₂)).compl).typeDefinable) (fun _ => Sum.inr) (by
      intro w ⟨hw, hw₁, hw₂⟩
      refine ⟨(), fun hz => ?_⟩
      obtain ⟨y, y', z, rfl⟩ : ∃ y y' z : α → 𝕄, w = Sum.elim (Sum.elim y y') z :=
        ⟨_, _, _, by rw [Sum.elim_comp_inl_inr, Sum.elim_comp_inl_inr]⟩
      simp only [mem_preimage, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, hf₁, hf₂, not_and,
        not_not] at hw hw₁ hw₂
      change L.ConjOver A y₀ z at hz
      change Link L A F y y' at hw
      have hy'y := hw.rel hF
      have h := hR₀_iff (hF.conjOver_right hy'y) hz
      have h' := hR₀_iff (hF.conjOver hy'y) hz
      by_cases h₂ : Sum.elim y z ∈ R₀
      · exact hchange (.inl hw) (h.1 h₂) (h'.2 (hw₁ h₂))
      · exact hchange (.inr hw) (h'.1 (hw₂ h₂)) (h.2 h₂))
  have hP₀ : L.ConjOver A y₀ y₀ := .refl A y₀
  refine ⟨R₀ ∩ (fun w => w ∘ Sum.inr) ⁻¹' θ, hR₀.inter (hθ.preimage_comp Sum.inr),
    fun y y' h z => ?_, fun y hy h => ?_⟩
  · refine and_congr_left fun (hz : z ∈ θ) => ?_
    by_contra hno
    obtain ⟨-, h'⟩ := hθY (Sum.elim (Sum.elim y y') z) ⟨h, by
      simp only [mem_inter_iff, mem_compl_iff, mem_preimage, hf₁, hf₂]
      tauto⟩
    exact h' hz
  · obtain ⟨s, hs⟩ := exists_isConfig (κ := κ) y₁ hP₀ hP₀
    have h₂ : Sum.elim y₀ y₀ ∈ Q X := hQ_iff.2 ⟨s, hs, hrefl y₁ s h₁ hs⟩
    have h₃ := ((h y₀).1 ⟨hQR₀ h₂, hPθ hP₀⟩).1
    exact (hQP ((hR₀_iff hy hP₀).1 h₃)).2.2.symm

end P0112
