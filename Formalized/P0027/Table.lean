module

public import Formalized.P0027.SmallSets
public import Formalized.P0027.Saturation

/-!
# P0027: adding a table

This file contains Proposition 6.1 of the paper: a new element `e` that codes a table which shows a
given set `r`, such that countably many given submodels remain protected in the extension `K(e)`.

We build a decreasing sequence of conditions that meets countably many requirements. The sets of
tables of these conditions have a common element in the countably saturated model `V`, and this
element is the table `e`.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0027

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {K : Submodel V} {𝓗 : Set (Submodel V)}
  {c N : V} {r : Set ℕ}

/-! ### Tools -/

/-- A decreasing sequence that meets countably many dense sets. -/
theorem exists_generic {P : Type*} {R : P → P → Prop} (hR : ∀ p, R p p)
    {ι : Type*} [Countable ι] {D : ι → P → Prop} (hD : ∀ i p, ∃ p', R p' p ∧ D i p') (p₀ : P) :
    ∃ p : ℕ → P, (∀ j, R (p (j + 1)) (p j)) ∧ ∀ i, ∃ j, D i (p j) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨fun _ ↦ p₀, fun _ ↦ hR _, fun i ↦ hι.elim i⟩
  obtain ⟨s, hs⟩ := exists_surjective_nat ι
  choose f hf hfD using hD
  refine ⟨fun n ↦ n.rec p₀ fun j p ↦ f (s j) p, fun j ↦ hf _ _, fun i ↦ ?_⟩
  obtain ⟨j, rfl⟩ := hs i
  exact ⟨j + 1, hfD _ _⟩

/-! ### The first condition -/

theorem exists_first (hN : N ∈ K) (hcK : c ∈ K) (hc : IsNonstandardElement c)
    (hcH : IsBelowAll 𝓗 c) : ∃ p, IsCond K 𝓗 c N r p := by
  obtain ⟨X, hX, hX'⟩ := PredOver.exists_code (K := K) (b := pw 2 N) (P := fun _ ↦ True)
    (.const _) (FunOver.mem (f := fun x ↦ pw 2 x) (by show_over) hN)
  have hz (i : V) : znth 0 i = 0 := by simpa using znth_le 0 i
  have hpw (j : ℕ) : (c + 1) ^ j = pw (c + 1) (j : V) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih, Nat.cast_succ, pw_succ]
  refine ⟨⟨0, 1, pw (c + 1) c, 1, 0, X, 0, 0, fun _ ↦ ⟨K, 0, 0, 0, 0, 0, 0, 0⟩, fun _ ↦ 0⟩, ?_⟩
  refine
    { m_mem := K.one_mem
      q_mem := FunOver.mem (f := fun x ↦ pw (x + 1) x) (by show_over) hcK
      lam_mem := K.one_mem
      σ_mem := K.zero_mem
      X_mem := hX
      G_mem := K.zero_mem
      m_below := fun H _ ↦ .one
      q_below := fun H hH ↦ ?_
      lam_below := fun H _ ↦ .one
      q_large := fun j ↦ by rw [hpw]; exact pw_mono (by simp) (hc j).le
      lt_of_mem := fun f hf ↦ ((hX' f).mp hf).1
      state_le := fun i _ x _ ↦ by simp [row, hz]
      state_zero := fun i _ x _ _ ↦ by simp [row, hz]
      main := fun Δ ↦ ⟨0, by simp, fun t _ x _ h ↦ by simp [hz] at h, ?_⟩
      row_good := fun n hn ↦ absurd hn (Nat.not_lt_zero n)
      isFam := fun φ hφ ↦ absurd hφ (Nat.not_lt_zero φ) }
  · refine IsBelow.app (f := fun x ↦ pw (x + 1) x) (.app₂ defFun_pw (by show_definable) (.proj 0))
      (fun n ↦ ⟨(n + 1) ^ n, ?_⟩) (hcH H hH)
    rw [← pw_natCast]
    push_cast
    rfl
  · have : prob N X (row 0 0) = 1 := by
      rw [← cav_const (S := row (0 : V) 0) (by show_over) (n := N)
        (fun x _ ↦ by simp [row, hz]) 1]
      exact cav_congr (fun _ _ ↦ rfl) fun f hf ↦ ind_of_mem ((hX' f).mpr ⟨hf, trivial⟩)
    simp only [this]
    simp

/-! ### The table -/

theorem Ext.of_le {p : ℕ → Cond V} (h : ∀ j, Ext N (p (j + 1)) (p j)) {i j : ℕ} (hij : i ≤ j) :
    Ext N (p j) (p i) := by
  induction j, hij using Nat.le_induction with
  | base => exact .refl N _
  | succ j _ ih => exact (h j).trans ih

/-- The set of tables of a condition is not empty. -/
theorem IsCond.exists_mem {p : Cond V} (h : IsCond K 𝓗 c N r p) : ∃ f, f ∈ p.X := by
  by_contra! hcon
  obtain ⟨i, -, -, h₁⟩ := h.main 0
  rw [prob, cav_eq_zero fun f _ ↦ ind_of_notMem (hcon f), zero_mul] at h₁
  norm_num at h₁

theorem IsCond.exists_rows {p : Cond V} (h : IsCond K 𝓗 c N r p) (hne : 𝓗.Nonempty)
    (hN : N ∈ K) (n : ℕ) : ∃ p', IsCond K 𝓗 c N r p' ∧ Ext N p' p ∧ n ≤ p'.rows := by
  induction n with
  | zero => exact ⟨p, h, .refl N p, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨p₁, h₁, h₁', h₁''⟩ := ih
    obtain ⟨p₂, h₂, h₂', h₂''⟩ := h₁.exists_split hne hN
    exact ⟨p₂, h₂, h₂'.trans h₁', by omega⟩

variable (hle : ∀ H ∈ 𝓗, H ≤ K) (hns : ∀ H ∈ 𝓗, ∃ t ∈ H, IsNonstandardElement t)
  (hp : ∀ H ∈ 𝓗, IsProtected H K)

include hle hns hp

theorem IsCond.exists_num {p : Cond V} (h : IsCond K 𝓗 c N r p) (hne : 𝓗.Nonempty)
    (hN : N ∈ K) (n : ℕ) : ∃ p', IsCond K 𝓗 c N r p' ∧ Ext N p' p ∧ n ≤ p'.num := by
  induction n with
  | zero => exact ⟨p, h, .refl N p, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨p₁, h₁, h₁', h₁''⟩ := ih
    obtain ⟨H, hH⟩ := hne
    obtain ⟨p₂, h₂, h₂', h₂'', -⟩ := h₁.exists_family hN hH (hle H hH) (hns H hH) (hp H hH)
      K.zero_mem .zero K.zero_mem
    exact ⟨p₂, h₂, h₂'.trans h₁', by omega⟩

/-- A sequence of conditions that meets all requirements. -/
theorem exists_sequence_cond (hK : (K : Set V).Countable) (h𝓗 : 𝓗.Countable) (hne : 𝓗.Nonempty)
    (hN : N ∈ K) (hcK : c ∈ K) (hc : IsNonstandardElement c) (hcH : IsBelowAll 𝓗 c) :
    ∃ p : ℕ → Cond V, (∀ j, IsCond K 𝓗 c N r (p j)) ∧ (∀ j, Ext N (p (j + 1)) (p j)) ∧
      (∀ n : ℕ, ∀ d ∈ K, π₁ d ≠ 0 → ∃ j, n < (p j).rows ∧ ∀ f ∈ (p j).X, ∀ x < N,
        znth (p j).G x = d + 1 → dig 2 f x + 1 = π₁ d) ∧
      (∀ t ∈ K, ∃ j, ∃ v ∈ K, ∀ f ∈ (p j).X, min (znth t f) c = v) ∧
      (∀ H ∈ 𝓗, ∀ ℓ ∈ K, IsBelow H ℓ → ∀ t ∈ K, ∃ j, ∃ φ < (p j).num,
        ((p j).fam φ).H = H ∧ ((p j).fam φ).ℓ = ℓ ∧ ((p j).fam φ).t = t) ∧
      ∀ φ : ℕ, ∀ B ∈ K, ∃ j, φ < (p j).num ∧ (B ∈ ((p j).fam φ).H → ∀ f ∈ (p j).X,
        ∀ l < ((p j).fam φ).ℓ,
          (∃ i < ((p j).fam φ).d, znth B i = znth (znth ((p j).fam φ).t f) l) →
            ∃ i < ((p j).fam φ).w, znth ((p j).fam φ).W i = znth (znth ((p j).fam φ).t f) l) := by
  have : Countable K := hK.to_subtype
  have : Countable 𝓗 := h𝓗.to_subtype
  let P := {p : Cond V // IsCond K 𝓗 c N r p}
  let D : (ℕ × K) ⊕ K ⊕ (𝓗 × K × K) ⊕ (ℕ × K) → P → Prop
    | .inl (n, d), p => π₁ (d : V) ≠ 0 → n < p.1.rows ∧ ∀ f ∈ p.1.X, ∀ x < N,
        znth p.1.G x = d + 1 → dig 2 f x + 1 = π₁ (d : V)
    | .inr (.inl t), p => ∃ v ∈ K, ∀ f ∈ p.1.X, min (znth (t : V) f) c = v
    | .inr (.inr (.inl (H, ℓ, t))), p => IsBelow H.1 (ℓ : V) → ∃ φ < p.1.num,
        (p.1.fam φ).H = H.1 ∧ (p.1.fam φ).ℓ = ℓ ∧ (p.1.fam φ).t = t
    | .inr (.inr (.inr (φ, B))), p => φ < p.1.num ∧ ((B : V) ∈ (p.1.fam φ).H → ∀ f ∈ p.1.X,
        ∀ l < (p.1.fam φ).ℓ,
          (∃ i < (p.1.fam φ).d, znth (B : V) i = znth (znth (p.1.fam φ).t f) l) →
            ∃ i < (p.1.fam φ).w, znth (p.1.fam φ).W i = znth (znth (p.1.fam φ).t f) l)
  obtain ⟨p₀, hp₀⟩ := exists_first (𝓗 := 𝓗) (r := r) hN hcK hc hcH
  have hdense : ∀ i, ∀ p : P, ∃ p' : P, Ext N p'.1 p.1 ∧ D i p' := by
    rintro (⟨n, d⟩ | t | ⟨H, ℓ, t⟩ | ⟨φ, B⟩) ⟨p, h⟩
    · -- the values at the positions of one colour
      by_cases hd0 : π₁ (d : V) = 0
      · exact ⟨⟨p, h⟩, .refl N p, fun h ↦ absurd hd0 h⟩
      obtain ⟨p₁, h₁, h₁', h₁''⟩ := h.exists_rows hne hN (n + 1)
      obtain ⟨p₂, h₂, h₂', hG, hrows, h₂''⟩ :=
        h₁.exists_demand hN (by simpa using (hc 1).le) d.2 hd0
      refine ⟨⟨p₂, h₂⟩, h₂'.trans h₁', fun _ ↦ ⟨by change n < p₂.rows; omega, fun f hf x hx ↦ ?_⟩⟩
      change znth p₂.G x = _ → _
      rw [hG]
      exact h₂'' f hf x hx
    · -- a decision
      obtain ⟨p₁, h₁, h₁', h₁''⟩ := h.exists_decide hN hcK hcH t.2
      exact ⟨⟨p₁, h₁⟩, h₁', h₁''⟩
    · -- a family of small sets
      by_cases hℓ : IsBelow H.1 (ℓ : V)
      · obtain ⟨p₁, h₁, h₁', h₁'', h₂⟩ := h.exists_family hN H.2 (hle _ H.2) (hns _ H.2)
          (hp _ H.2) ℓ.2 hℓ t.2
        exact ⟨⟨p₁, h₁⟩, h₁', fun _ ↦ ⟨p.num, h₁'', h₂⟩⟩
      · exact ⟨⟨p, h⟩, .refl N p, fun h ↦ absurd h hℓ⟩
    · -- a small set that we avoid
      obtain ⟨p₁, h₁, h₁', h₁''⟩ := h.exists_num hle hns hp hne hN (φ + 1)
      by_cases hB : (B : V) ∈ (p₁.fam φ).H
      · obtain ⟨p₂, h₂, h₂', h₂''⟩ := h₁.exists_avoid hN hle h₁'' hB
        have hφ : φ < p₂.num := lt_of_lt_of_le h₁'' h₂'.num_le
        refine ⟨⟨p₂, h₂⟩, h₂'.trans h₁', hφ, fun _ ↦ ?_⟩
        change ∀ f ∈ p₂.X, ∀ l < (p₂.fam φ).ℓ, _
        rw [h₂'.fam_eq φ h₁'']
        exact h₂''
      · exact ⟨⟨p₁, h₁⟩, h₁', h₁'', fun h ↦ absurd h hB⟩
  obtain ⟨p, hpR, hpD⟩ := exists_generic (R := fun p' p : P ↦ Ext N p'.1 p.1)
    (fun p ↦ .refl N p.1) (D := D) hdense ⟨p₀, hp₀⟩
  refine ⟨fun j ↦ (p j).1, fun j ↦ (p j).2, hpR, fun n d hd hd0 ↦ ?_, fun t ht ↦ ?_,
    fun H hH ℓ hℓ hℓb t ht ↦ ?_, fun φ B hB ↦ ?_⟩
  · obtain ⟨j, hj⟩ := hpD (.inl (n, ⟨d, hd⟩))
    exact ⟨j, hj hd0⟩
  · exact hpD (.inr (.inl ⟨t, ht⟩))
  · obtain ⟨j, hj⟩ := hpD (.inr (.inr (.inl (⟨H, hH⟩, ⟨ℓ, hℓ⟩, ⟨t, ht⟩))))
    exact ⟨j, hj hℓb⟩
  · exact hpD (.inr (.inr (.inr (φ, ⟨B, hB⟩))))

omit hle hns hp in
/-- **Proposition 6.1.** Let `K` be a countable submodel, and let `𝓗` be a countable nonempty set of
nonstandard submodels `H ≤ K` that are protected in `K`. Let `c ∈ K` be a nonstandard element below
all `H ∈ 𝓗`, let `a ∈ K`, and let `r` be any set of natural numbers. Then there is a table `e` below
some element of `K` such that `K(e)` has no new elements below `c`, all `H ∈ 𝓗` are protected in
`K(e)`, and `e` shows `r` at all positions below `a`. -/
theorem exists_table (hV : CountablySaturated V) {K : Submodel V} (hK : (K : Set V).Countable)
    {𝓗 : Set (Submodel V)} (h𝓗 : 𝓗.Countable) (hne : 𝓗.Nonempty) (hle : ∀ H ∈ 𝓗, H ≤ K)
    (hns : ∀ H ∈ 𝓗, ∃ t ∈ H, IsNonstandardElement t) (hp : ∀ H ∈ 𝓗, IsProtected H K) {c : V}
    (hcK : c ∈ K) (hc : IsNonstandardElement c) (hcH : ∀ H ∈ 𝓗, IsBelow H c) {a : V} (ha : a ∈ K)
    (r : Set ℕ) :
    ∃ e : V, (∃ b ∈ K, e < b) ∧ (∀ y ∈ K.hull e, y < c → y ∈ K) ∧
      (∀ H ∈ 𝓗, IsProtected H (K.hull e)) ∧
        ∀ n : ℕ, ∃ G ∈ K, ∃ η ∈ K, ∃ C ∈ K, (∀ H ∈ 𝓗, IsBelow H C) ∧ (∀ x < a, znth G x ≤ C) ∧
          (∀ x < a, znth G x = 0 → ∃ t < C, znth η t = x) ∧
            ∀ x < a, znth G x ∈ K → znth G x ≠ 0 → (⟪x, (n : V)⟫ ∈ e ↔ n ∈ r) := by
  classical
  -- the positions
  set N : V := ⟪a, c⟫ with hNdef
  have hN : N ∈ K := FunOver.mem (f := fun x ↦ ⟪a, x⟫) (by show_over) hcK
  have hpos {x : V} (hx : x < a) (n : ℕ) : ⟪x, (n : V)⟫ < N := pair_lt_pair hx (hc n)
  have hpw : pw 2 N ∈ K := FunOver.mem (f := fun x ↦ pw 2 x) (by show_over) hN
  obtain ⟨p, hpC, hpE, hdem, hdec, hfam, havo⟩ :=
    exists_sequence_cond (r := r) hle hns hp hK h𝓗 hne hN hcK hc hcH
  have hle' {i j : ℕ} (hij : i ≤ j) : Ext N (p j) (p i) := Ext.of_le hpE hij
  -- the table
  obtain ⟨e, he⟩ := hV.exists_forall (P := fun j x ↦ x ∈ (p j).X) (fun j ↦ by show_over)
    fun s ↦ by
      obtain ⟨f, hf⟩ := (hpC (s.sup id)).exists_mem
      exact ⟨f, fun j hj ↦ (hle' (Finset.le_sup (f := id) hj)).subset f hf⟩
  have heN : e < pw 2 N := (hpC 0).lt_of_mem e (he 0)
  -- the value of a definable function at `e`
  have hcode {y : V} (hy : y ∈ K.hull e) : ∃ t ∈ K, znth t e = y := by
    obtain ⟨F, hF, rfl⟩ := hy
    obtain ⟨t, ht, h⟩ := hF.exists_code hpw
    exact ⟨t, ht, h e heN⟩
  refine ⟨e, ⟨_, hpw, heN⟩, fun y hy hyc ↦ ?_, fun H hH ↦ ?_, fun n ↦ ?_⟩
  · -- no new elements below `c`
    obtain ⟨t, ht, rfl⟩ := hcode hy
    obtain ⟨j, v, hv, h⟩ := hdec t ht
    have := h e (he j)
    rw [min_eq_left hyc.le] at this
    rwa [this]
  · -- protected submodels
    refine IsTame.isProtected (K := K) (fun Y hY ℓ hℓ hℓb ↦ ?_) (K.le_hull e) (hp H hH)
    obtain ⟨t, ht, rfl⟩ := hcode hY
    obtain ⟨j, φ, hφ, rfl, rfl, rfl⟩ := hfam H hH ℓ hℓ hℓb t ht
    have hF := (hpC j).isFam φ hφ
    refine ⟨_, hF.W_mem, _, hF.w_mem, hF.w_below, _, hF.d_mem, hF.d_nonstandard,
      fun B hB l hl hBl ↦ ?_⟩
    obtain ⟨j', hφ', h⟩ := havo φ B (hle _ hH hB)
    have hfe : (p j').fam φ = (p j).fam φ :=
      ((hle' (le_max_right j j')).fam_eq φ hφ').symm.trans ((hle' (le_max_left j j')).fam_eq φ hφ)
    rw [hfe] at h
    exact h hB e (he j') l hl hBl
  · -- the rows
    obtain ⟨j, hj, -⟩ := hdem n ⟪1, 0⟫ (K.pair_mem K.one_mem K.zero_mem) (by simp)
    obtain ⟨C, hC, hCb, η, hη, hgood⟩ := (hpC j).row_good n hj
    have hG := (hpC j).G_mem
    have hn := K.natCast_mem n
    obtain ⟨G', hG', hG''⟩ := FunOver.exists_code (K := K) (f := fun x ↦ znth (p j).G ⟪x, (n : V)⟫)
      (by show_over) ha
    obtain ⟨η', hη', hη''⟩ := FunOver.exists_code (K := K) (f := fun t ↦ π₁ (znth η t))
      (by show_over) hC
    refine ⟨G', hG', η', hη', C, hC, hCb, fun x hx ↦ ?_, fun x hx hx0 ↦ ?_, fun x hx hxK hx0 ↦ ?_⟩
    · rw [hG'' x hx]
      exact (hgood _ (hpos hx n) (by simp)).1
    · rw [hG'' x hx] at hx0
      obtain ⟨t, ht, h⟩ := (hgood _ (hpos hx n) (by simp)).2.1 hx0
      exact ⟨t, ht, by rw [hη'' t ht, h, pi₁_pair]⟩
    · rw [hG'' x hx] at hxK hx0
      obtain ⟨i, hi⟩ := (hgood _ (hpos hx n) (by simp)).2.2 hx0
      rw [hi] at hxK
      have hd : ⟪(target r n : V), i⟫ ∈ K := by
        have := FunOver.mem (f := fun x ↦ x - 1) (by show_over) hxK
        rwa [add_sub_self] at this
      have ht0 : (target r n : V) ≠ 0 := by
        rcases target_eq (V := V) r n with h | h <;> rw [h] <;> simp
      obtain ⟨j', hj', h⟩ := hdem n _ hd (by rwa [pi₁_pair])
      have hGe : znth (p j').G ⟪x, (n : V)⟫ = znth (p j).G ⟪x, (n : V)⟫ :=
        ((hle' (le_max_right j j')).G_eq _ (hpos hx n) (by simpa using hj')).symm.trans
          ((hle' (le_max_left j j')).G_eq _ (hpos hx n) (by simpa using hj))
      have h₁ := h e (he j') _ (hpos hx n) (hGe.trans hi)
      rw [pi₁_pair] at h₁
      obtain ⟨h₂, h₃⟩ := dig_two_eq e ⟪x, (n : V)⟫
      constructor
      · intro hxe
        by_contra hnr
        rw [h₂ hxe, target, ite_eq_right hnr] at h₁
        simp at h₁
      · intro hnr
        by_contra hxe
        rw [h₃ hxe, target, ite_eq_left hnr] at h₁
        simp at h₁

end P0027
