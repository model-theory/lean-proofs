module

public import Formalized.P0083.Steps

/-!
# A tree of strong embeddings

This is the second part of the proof of Theorem 1.6 of the paper on P0083. Let `K` be an abstract
elementary class whose models of cardinality `κ` have amalgamation. Let `P α ≤ Q α ≤ P β`, for all
`α < β < γ`, be strong substructures of a model `N` such that `Q α` is universal over `P α`, and let
`(R ξ)_{ξ ≤ δ}` be a universal chain of strong substructures of a model `W`, where `P 0` has a
strong embedding into `R 0`.

To every increasing sequence `e` of ordinals less than `δ`, of length `γ`, we assign maps `F e α`
for `α < γ` with the following properties (`AEC.exists_tree`).

* The map `F e α` depends only on the values `e β` for `β ≤ α`.
* It is a strong embedding of `P α` into `R (e α + 1)`, and it extends the maps `F e β` for `β < α`.
* If `α = β + 1`, then the image of `Q β` contains `R (e α)`.

For the last property, let `g` be the embedding of `P β` into `R (e α)` that has been constructed.
Since `Q β` is universal over `P β`, there is a strong embedding `h` of `R (e α)` into `Q β` such
that `h ∘ g` is the identity. Since `R (e α + 1)` is universal over `R (e α)`, there is a strong
embedding of `P α` into `R (e α + 1)` that is inverse to `h` on the image of `h`.

For technical reasons the maps are defined on all of `N`, and the predicate `AEC.IsStrongOn` says
that a map is a strong embedding on a given substructure.
-/

@[expose] public section

open Cardinal Ordinal

universe u

namespace FirstOrder.Language.AEC

variable {L : Language.{u, u}} (K : L.AEC) {κ : Cardinal.{u}}

/-! ### Maps that are strong embeddings on a substructure -/

section

variable {M N : Type u} [L.Structure M] [L.Structure N]

/-- The restriction of the map `f` to the substructure `S` is a strong embedding. -/
def IsStrongOn (S : L.Substructure M) (f : M → N) : Prop :=
  ∃ g : S ↪[L] N, K.IsStrong g ∧ ∀ x, g x = f x

variable {K}

theorem IsStrongOn.congr {S : L.Substructure M} {f f' : M → N} (h : K.IsStrongOn S f)
    (hf : ∀ x ∈ S, f x = f' x) : K.IsStrongOn S f' := by
  obtain ⟨g, hg, hg'⟩ := h
  exact ⟨g, hg, fun x => (hg' x).trans (hf x x.2)⟩

/-- Every strong embedding of a substructure is the restriction of a map. -/
theorem IsStrong.exists_isStrongOn {S : L.Substructure M} {k : S ↪[L] N} (hk : K.IsStrong k)
    (f : M → N) : ∃ g : M → N, K.IsStrongOn S g ∧ ∀ x : S, g x = k x := by
  classical
  let g : M → N := fun y => if h : y ∈ S then k ⟨y, h⟩ else f y
  have h (x : S) : g x = k x := dite_eq_left x.2
  exact ⟨g, ⟨k, hk, fun x => (h x).symm⟩, h⟩

/-- A map that is a strong embedding on every member of a chain is a strong embedding on the
union. -/
theorem IsStrongOn.iSup {β : Ordinal.{u}} (h0 : β ≠ 0) {S : Ordinal.{u} → L.Substructure M}
    (mono : ∀ α γ, α ≤ γ → γ < β → S α ≤ S γ) {f : M → N} (h : ∀ α < β, K.IsStrongOn (S α) f) :
    K.IsStrongOn (⨆ α : Set.Iio β, S α) f := by
  have : Nonempty (Set.Iio β) := ⟨⟨0, pos_iff_ne_zero.2 h0⟩⟩
  have hd : Directed (· ≤ ·) fun α : Set.Iio β => S α :=
    Monotone.directed_le fun α γ h => mono α γ h γ.2
  -- finitely many elements of the union are in one member
  have hfin {n : ℕ} (x : Fin n → ↥(⨆ α : Set.Iio β, S α)) :
      ∃ α < β, ∃ y : Fin n → S α, ∀ i, (y i : M) = x i := by
    have h1 (i) : ∃ α : Set.Iio β, (x i : M) ∈ S α :=
      (Substructure.mem_iSup_of_directed hd).1 (x i).2
    choose a ha using h1
    obtain ⟨α, hα⟩ := hd.finite_le a
    exact ⟨α, α.2, fun i => ⟨x i, hα i (ha i)⟩, fun _ => rfl⟩
  let g : ↥(⨆ α : Set.Iio β, S α) ↪[L] N :=
    { toFun := fun x => f x
      inj' := fun x y hxy => by
        obtain ⟨α, hα, z, hz⟩ := hfin ![x, y]
        obtain ⟨k, -, hk⟩ := h α hα
        have h1 : k (z 0) = k (z 1) := by
          rw [hk, hk, hz, hz]
          exact hxy
        have h2 := congrArg Subtype.val (k.injective h1)
        rw [hz, hz] at h2
        exact Subtype.ext h2
      map_fun' := fun {n} F x => by
        obtain ⟨α, hα, z, hz⟩ := hfin x
        obtain ⟨k, -, hk⟩ := h α hα
        have h1 : ((Structure.funMap F x : ↥(⨆ α : Set.Iio β, S α)) : M) =
            (Structure.funMap F z : S α) := by
          change Structure.funMap F (fun i => (x i : M)) = Structure.funMap F (fun i => (z i : M))
          exact congrArg _ (funext fun i => (hz i).symm)
        change f _ = Structure.funMap F (fun i => f (x i))
        rw [h1, ← hk, k.map_fun]
        exact congrArg _ (funext fun i => (hk _).trans (congrArg f (hz i)))
      map_rel' := fun {n} r x => by
        obtain ⟨α, hα, z, hz⟩ := hfin x
        obtain ⟨k, -, hk⟩ := h α hα
        have h1 : (fun i => f (x i)) = k ∘ z := funext fun i => by
          rw [Function.comp_apply, hk, hz]
        change Structure.RelMap r (fun i => f (x i)) ↔ _
        rw [h1, k.map_rel]
        change Structure.RelMap r (fun i => (z i : M)) ↔ Structure.RelMap r (fun i => (x i : M))
        rw [funext hz] }
  refine ⟨g, ?_, fun _ => rfl⟩
  -- the image of the union is the union of the images
  have hR (α : Ordinal.{u}) : ∃ R : L.Substructure N, α < β →
      K.Strong R ∧ ∀ y, y ∈ R ↔ ∃ x ∈ S α, f x = y := by
    by_cases hα : α < β
    swap
    · exact ⟨⊥, fun h => absurd h hα⟩
    obtain ⟨k, hk, hk'⟩ := h α hα
    refine ⟨k.toHom.range, fun _ => ⟨hk, fun y => ⟨?_, ?_⟩⟩⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.2, (hk' x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, hk' ⟨x, hx⟩⟩
  choose R hR using hR
  have hRm (α γ) (hαγ : α ≤ γ) (hγ : γ < β) : R α ≤ R γ := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := ((hR α (hαγ.trans_lt hγ)).2 y).1 hy
    exact ((hR γ hγ).2 _).2 ⟨x, mono α γ hαγ hγ hx, rfl⟩
  have hr : g.toHom.range = ⨆ α : Set.Iio β, R α := by
    ext y
    rw [mem_iSup_Iio h0 hRm]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨α, hα, hx⟩ := (mem_iSup_Iio h0 mono).1 x.2
      exact ⟨α, hα, ((hR α hα).2 _).2 ⟨x, hx, rfl⟩⟩
    · rintro ⟨α, hα, hy⟩
      obtain ⟨x, hx, rfl⟩ := ((hR α hα).2 y).1 hy
      exact ⟨⟨x, (mem_iSup_Iio h0 mono).2 ⟨α, hα, hx⟩⟩, rfl⟩
  rw [IsStrong, hr]
  exact strong_iSup_Iio h0 hRm fun α hα => (hR α hα).1

/-- Maps that extend each other have a common extension on the union of a chain. -/
theorem exists_forall_eq {β : Ordinal.{u}} {S : Ordinal.{u} → Set M} {f : ∀ α < β, M → N}
    (k : M → N) (hf : ∀ α γ (h : α < γ) (hγ : γ < β), ∀ x ∈ S α, f γ hγ x = f α (h.trans hγ) x) :
    ∃ g : M → N, ∀ α (hα : α < β), ∀ x ∈ S α, g x = f α hα x := by
  classical
  refine ⟨fun x => if h : ∃ α, ∃ _ : α < β, x ∈ S α then f h.choose h.choose_spec.1 x else k x,
    fun α hα x hx => ?_⟩
  have h : ∃ α, ∃ _ : α < β, x ∈ S α := ⟨α, hα, hx⟩
  have h1 : (if h : ∃ α, ∃ _ : α < β, x ∈ S α then f h.choose h.choose_spec.1 x else k x) =
      f h.choose h.choose_spec.1 x := dite_eq_left h
  refine h1.trans ?_
  rcases lt_trichotomy h.choose α with h2 | h2 | h2
  · exact (hf _ _ h2 hα x h.choose_spec.2).symm
  · congr!
  · exact hf _ _ h2 h.choose_spec.1 x hx

end

/-! ### One step of the construction -/

section

variable {K} {N W : K.Model κ} {A Q B : L.Substructure N} {R₀ R₁ : L.Substructure W}

theorem IsStrongOn.exists_embedding {f : N → W} (hf : K.IsStrongOn A f) (hR₀ : K.Strong R₀)
    (h : ∀ x ∈ A, f x ∈ R₀) : ∃ g : A ↪[L] R₀, K.IsStrong g ∧ ∀ x, (g x : W) = f x := by
  obtain ⟨g, hg, hg'⟩ := hf
  exact ⟨g.codRestrict R₀ fun x => by rw [hg']; exact h x x.2, hg.codRestrict hR₀ _, hg'⟩

/-- Let `A ≤ B`, and let `R₁` be universal over `R₀`. By amalgamation, every strong embedding of `A`
into `R₀` extends to a strong embedding of `B` into `R₁`. -/
theorem IsStrongOn.exists_extension (hAP : K.Amalgamation κ) (hAB : A ≤ B) (hA : K.Strong A)
    (hB : K.Strong B) (hcA : #A = κ) (hcB : #B = κ) (hR : K.UniversalOver κ R₀ R₁)
    (hR₀ : K.Strong R₀) (hR₁ : K.Strong R₁) {f : N → W} (hf : K.IsStrongOn A f)
    (hfR : ∀ x ∈ A, f x ∈ R₀) :
    ∃ g : N → W, K.IsStrongOn B g ∧ (∀ x ∈ B, g x ∈ R₁) ∧ ∀ x ∈ A, g x = f x := by
  obtain ⟨g₀, hg₀, hg₀'⟩ := hf.exists_embedding hR₀ hfR
  obtain ⟨V, a, b, ha, hb, hab⟩ := hAP ⟨A, K.mem_coe_of_strong hA, hcA⟩
    ⟨B, K.mem_coe_of_strong hB, hcB⟩ ⟨R₀, K.mem_coe_of_strong hR₀, hR.2.2.1⟩
    (Substructure.inclusion hAB) g₀ (isStrong_inclusion hAB hA hB) hg₀
  obtain ⟨w, hw, hw'⟩ := hR.2.2.2.2 V b hb
  obtain ⟨g, hg, hg'⟩ := IsStrong.exists_isStrongOn
    ((isStrong_subtype_iff.2 hR₁).comp (hw.comp ha)) f
  refine ⟨g, hg, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hg' ⟨x, hx⟩]
    exact (w (a ⟨x, hx⟩)).2
  · rw [hg' ⟨x, hAB hx⟩, ← hg₀' ⟨x, hx⟩, ← hw' (g₀ ⟨x, hx⟩), ← hab ⟨x, hx⟩]
    rfl

/-- Let `A ≤ Q ≤ B`, where `Q` is universal over `A`, and let `R₁` be universal over `R₀`. Every
strong embedding of `A` into `R₀` extends to a strong embedding of `B` into `R₁` such that the image
of `Q` contains `R₀`. -/
theorem IsStrongOn.exists_extension_of_universalOver (hAQ : K.UniversalOver κ A Q) (hQB : Q ≤ B)
    (hQ : K.Strong Q) (hB : K.Strong B) (hcB : #B = κ) (hR : K.UniversalOver κ R₀ R₁)
    (hR₀ : K.Strong R₀) (hR₁ : K.Strong R₁) {f : N → W} (hf : K.IsStrongOn A f)
    (hfR : ∀ x ∈ A, f x ∈ R₀) :
    ∃ g : N → W, K.IsStrongOn B g ∧ (∀ x ∈ B, g x ∈ R₁) ∧ (∀ x ∈ A, g x = f x) ∧
      ∀ w ∈ R₀, ∃ x ∈ Q, g x = w := by
  obtain ⟨g₀, hg₀, hg₀'⟩ := hf.exists_embedding hR₀ hfR
  -- an embedding of `R₀` into `Q`
  obtain ⟨h, hh, hh'⟩ := hAQ.2.2.2.2 ⟨R₀, K.mem_coe_of_strong hR₀, hR.2.2.1⟩ g₀ hg₀
  -- its inverse
  obtain ⟨k, hk, hk'⟩ := hR.2.2.2.2 ⟨B, K.mem_coe_of_strong hB, hcB⟩
    ((Substructure.inclusion hQB).comp h) ((isStrong_inclusion hQB hQ hB).comp hh)
  obtain ⟨g, hg, hg'⟩ := IsStrong.exists_isStrongOn ((isStrong_subtype_iff.2 hR₁).comp hk) f
  have key (w : R₀) : g (h w) = w := (hg' (Substructure.inclusion hQB (h w))).trans (hk' w)
  refine ⟨g, hg, fun x hx => ?_, fun x hx => ?_, fun w hw =>
    ⟨h ⟨w, hw⟩, (h ⟨w, hw⟩).2, key ⟨w, hw⟩⟩⟩
  · rw [hg' ⟨x, hx⟩]
    exact (k ⟨x, hx⟩).2
  · have h1 := key (g₀ ⟨x, hx⟩)
    rwa [hh', hg₀'] at h1

end

/-! ### The tree -/

section

variable {N W : K.Model κ}

/-- The models `P α ≤ Q α ≤ P β`, for all `α < β < γ`, are strong in `N`, and `Q α` is universal
over `P α`. -/
structure IsTower (γ : Ordinal.{u}) (P Q : Ordinal.{u} → L.Substructure N) : Prop where
  strong_left : ∀ α < γ, K.Strong (P α)
  strong_right : ∀ α < γ, K.Strong (Q α)
  universal : ∀ α < γ, K.UniversalOver κ (P α) (Q α)
  le : ∀ α β, α < β → β < γ → Q α ≤ P β

/-- The properties of the map `x` at the stage `α`, if `f β` are the maps at the stages `β < α` and
`ξ` is the ordinal at the stage `α`. -/
structure IsStage (P Q : Ordinal.{u} → L.Substructure N) (R : Ordinal.{u} → L.Substructure W)
    (α : Ordinal.{u}) (f : ∀ β < α, N → W) (ξ : Ordinal.{u}) (x : N → W) : Prop where
  strong : K.IsStrongOn (P α) x
  mem : ∀ p ∈ P α, x p ∈ R (ξ + 1)
  eq : ∀ β (hβ : β < α), ∀ p ∈ P β, x p = f β hβ p
  exists_eq : ∀ β, α = β + 1 → ∀ w ∈ R ξ, ∃ q ∈ Q β, x q = w

variable {K} {γ δ : Ordinal.{u}} {P Q : Ordinal.{u} → L.Substructure N}
  {R : Ordinal.{u} → L.Substructure W}

theorem IsTower.mono (h : K.IsTower γ P Q) (α β : Ordinal.{u}) (hαβ : α ≤ β) (hβ : β < γ) :
    P α ≤ P β := by
  rcases hαβ.eq_or_lt with rfl | h1
  · exact le_rfl
  · exact (h.universal α (h1.trans hβ)).1.trans (h.le α β h1 hβ)

theorem IsTower.card_eq (h : K.IsTower γ P Q) {α : Ordinal.{u}} (hα : α < γ) : #(P α) = κ :=
  (h.universal α hα).2.2.1

theorem IsTower.strong_iSup (h : K.IsTower γ P Q) {β : Ordinal.{u}} (h0 : β ≠ 0) (hβ : β ≤ γ) :
    K.Strong (⨆ α : Set.Iio β, P α) :=
  strong_iSup_Iio h0 (fun _ _ h1 h2 => h.mono _ _ h1 (h2.trans_le hβ))
    fun _ h1 => h.strong_left _ (h1.trans_le hβ)

theorem IsTower.card_iSup (h : K.IsTower γ P Q) {β : Ordinal.{u}} (h0 : β ≠ 0) (hβ : β ≤ γ) :
    #(⨆ α : Set.Iio β, P α : L.Substructure N) = κ :=
  have h1 := pos_iff_ne_zero.2 h0
  card_eq_of_le N.card_eq (le_iSup (fun α : Set.Iio β => P α) ⟨0, h1⟩) (h.card_eq (h1.trans_le hβ))

/-- There is a map at the stage `α` if there are maps at all stages before `α`. -/
theorem IsTower.exists_isStage (h : K.IsTower γ P Q) (hAP : K.Amalgamation κ)
    (hR : K.IsUniversalChain κ (δ + 1) R) {f₀ : N → W} (hf₀ : K.IsStrongOn (P 0) f₀)
    (hf₀' : ∀ p ∈ P 0, f₀ p ∈ R 0) {α : Ordinal.{u}} (hα : α < γ) {e : Ordinal.{u} → Ordinal.{u}}
    (he : ∀ β < α, e β < e α) (he' : e α < δ) {f : ∀ β < α, N → W}
    (hf : ∀ β (hβ : β < α), K.IsStage P Q R β (fun β' h' => f β' (h'.trans hβ)) (e β) (f β hβ)) :
    ∃ x, K.IsStage P Q R α f (e α) x := by
  have hξ : e α + 1 < δ + 1 := by simpa using he'
  have hξ' : e α < δ + 1 := lt_of_le_of_lt (by simp) hξ
  have hfR (β) (hβ : β < α) (p) (hp : p ∈ P β) : f β hβ p ∈ R (e α) :=
    hR.mono _ _ (Order.add_one_le_of_lt (he β hβ)) hξ' ((hf β hβ).mem p hp)
  rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hl
  · exact ⟨f₀, hf₀, fun p hp => hR.mono 0 _ zero_le hξ (hf₀' p hp), fun β hβ => absurd hβ (by simp),
      fun β hβ => absurd hβ.symm (by simp)⟩
  · have hβ := Order.lt_succ β
    have hβγ := hβ.trans hα
    obtain ⟨x, h1, h2, h3, h4⟩ := (hf β hβ).strong.exists_extension_of_universalOver
      (h.universal β hβγ) (h.le _ _ hβ hα) (h.strong_right β hβγ) (h.strong_left _ hα)
      (h.card_eq hα) (hR.universal _ hξ) (hR.strong _ hξ') (hR.strong _ hξ) (hfR β hβ)
    refine ⟨x, h1, h2, fun β' hβ' p hp => ?_, fun β' hβ' => ?_⟩
    · rcases (Order.lt_succ_iff.1 hβ').eq_or_lt with rfl | h5
      · exact h3 p hp
      · exact (h3 p (h.mono _ _ h5.le hβγ hp)).trans ((hf β hβ).eq β' h5 p hp)
    · obtain rfl : β = β' := by simpa using hβ'
      exact h4
  · obtain ⟨g, hg⟩ := exists_forall_eq (S := fun β => (P β : Set N)) (f := f) f₀
      fun β β' h1 h2 p hp => (hf β' h2).eq β h1 p hp
    have h1 : K.IsStrongOn (⨆ β : Set.Iio α, P β) g :=
      IsStrongOn.iSup hl.ne_bot (fun _ _ h1 h2 => h.mono _ _ h1 (h2.trans hα)) fun β hβ =>
        (hf β hβ).strong.congr fun p hp => (hg β hβ p hp).symm
    have h2 : ⨆ β : Set.Iio α, P β ≤ P α := iSup_le fun β => h.mono _ _ β.2.le hα
    obtain ⟨x, h3, h4, h5⟩ := h1.exists_extension hAP h2 (h.strong_iSup hl.ne_bot hα.le)
      (h.strong_left α hα) (h.card_iSup hl.ne_bot hα.le) (h.card_eq hα) (hR.universal _ hξ)
      (hR.strong _ hξ') (hR.strong _ hξ) fun p hp => by
        obtain ⟨β, hβ, hp⟩ := (mem_iSup_Iio hl.ne_bot
          fun _ _ h1 h2 => h.mono _ _ h1 (h2.trans hα)).1 hp
        rw [hg β hβ p hp]
        exact hfR β hβ p hp
    exact ⟨x, h3, h4, fun β hβ p hp => (h5 p (le_iSup (fun β : Set.Iio α => P β) ⟨β, hβ⟩ hp)).trans
      (hg β hβ p hp), fun β hβ => absurd hl (hβ ▸ Order.not_isSuccLimit_add_one β)⟩

/-- **The tree.** There are maps `F e α` that depend only on the values `e β` for `β ≤ α`, such that
`F e α` is a map at the stage `α` if `e` is increasing with values less than `δ`. -/
theorem IsTower.exists_tree (h : K.IsTower γ P Q) (hAP : K.Amalgamation κ)
    (hR : K.IsUniversalChain κ (δ + 1) R) {f₀ : N → W} (hf₀ : K.IsStrongOn (P 0) f₀)
    (hf₀' : ∀ p ∈ P 0, f₀ p ∈ R 0) :
    ∃ F : (Ordinal.{u} → Ordinal.{u}) → Ordinal.{u} → N → W,
      (∀ e e' α, (∀ β ≤ α, e β = e' β) → F e α = F e' α) ∧
      ∀ e, (∀ α < γ, e α < δ) → (∀ α β, α < β → β < γ → e α < e β) → ∀ α < γ,
        K.IsStage P Q R α (fun β _ => F e β) (e α) (F e α) := by
  classical
  let step (α : Ordinal.{u}) (f : ∀ β < α, N → W) (ξ : Ordinal.{u}) : N → W :=
    if h : ∃ x, K.IsStage P Q R α f ξ x then h.choose else f₀
  let F (e : Ordinal.{u} → Ordinal.{u}) : Ordinal.{u} → N → W :=
    lt_wf.fix fun α f => step α f (e α)
  have hF (e α) : F e α = step α (fun β _ => F e β) (e α) := WellFoundedLT.fix_eq _ _
  refine ⟨F, fun e e' α => ?_, fun e he he' α => ?_⟩
  · induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro h1
      rw [hF, hF, h1 α le_rfl]
      congr 1
      funext β hβ
      exact ih β hβ fun β' h2 => h1 β' (h2.trans hβ.le)
  · induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro hα
      have h1 := h.exists_isStage hAP hR hf₀ hf₀' hα (f := fun β _ => F e β)
        (fun β hβ => he' β α hβ hα) (he α hα) fun β hβ => ih β hβ (hβ.trans hα)
      have h2 : F e α = h1.choose := (hF e α).trans (dite_eq_left h1)
      have h3 := h1.choose_spec
      rwa [← h2] at h3

/-- **The branches.** The maps of one branch have a common extension to a strong embedding of `N`
into a strong extension of `W`. -/
theorem IsTower.exists_branch (h : K.IsTower γ P Q) (hAP : K.Amalgamation κ) (h0 : γ ≠ 0)
    {f : Ordinal.{u} → N → W} (hf : ∀ α < γ, K.IsStrongOn (P α) (f α))
    (hf' : ∀ α β, α < β → β < γ → ∀ p ∈ P α, f β p = f α p) :
    ∃ (V : K.Model κ) (g : W ↪[L] V) (k : N ↪[L] V), K.IsStrong g ∧ K.IsStrong k ∧
      ∀ α < γ, ∀ p ∈ P α, k p = g (f α p) := by
  obtain ⟨x, hx⟩ := exists_forall_eq (S := fun β => (P β : Set N)) (f := fun α (_ : α < γ) => f α)
    (f 0) fun α β h1 h2 p hp => hf' α β h1 h2 p hp
  obtain ⟨j, hj, hj'⟩ : K.IsStrongOn (⨆ β : Set.Iio γ, P β) x :=
    IsStrongOn.iSup h0 h.mono fun α hα => (hf α hα).congr fun p hp => (hx α hα p hp).symm
  have hs := h.strong_iSup h0 le_rfl
  obtain ⟨V, k, g, hk, hg, hkg⟩ := hAP ⟨_, K.mem_coe_of_strong hs, h.card_iSup h0 le_rfl⟩ N W
    (Substructure.subtype _) j (isStrong_subtype_iff.2 hs) hj
  refine ⟨V, g, k, hg, hk, fun α hα p hp => ?_⟩
  have h1 := hkg ⟨p, le_iSup (fun β : Set.Iio γ => P β) ⟨α, hα⟩ hp⟩
  rw [hj', hx α hα p hp] at h1
  exact h1

end

end FirstOrder.Language.AEC
