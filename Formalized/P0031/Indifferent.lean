module

public import Formalized.P0031.Ramsey

/-!
# P0031: sequences that do not distinguish elements of the same type

This file corresponds to the second part of Section 7 of the paper. Let `M` be a recursively
saturated model of Peano arithmetic, and let `c` be an element of `M`. We find many increasing
sequences `V` such that the type of the pair `(u, V)`, for `u < c`, depends only on the type of `u`
(`P0031.Indifferent`).

* `P0031.exists_select`: Lemma 7.4 of the paper.
* `P0031.exists_indifferent`: Lemma 7.6 of the paper.
* `P0031.exists_indifferent_iff`, `P0031.exists_indifferent_eq`, `P0031.exists_indifferent_size`:
  the three parts of Corollary 7.7 of the paper. In the second part we allow two sequences `a` and
  `a'` of the same length and find `V` and `W` with `V(aᵢ) = W(a'ᵢ)`; the paper has the case where
  `a'ᵢ` is the next element after `aᵢ`.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0031

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-! ### The choice of the truth values

Let `φ` be a relation between elements `u` and sequences `V`, and let `D` be a relation between
elements `c` and sequences `V`, such that `{V | D (c, V)}` is large for all `c`. We choose the truth
values of `φ(0, V), φ(1, V), …` one after the other, always in such a way that the set of all
remaining `V` is large. A set `e` codes the choices: `u ∈ e` means that `φ(u, V)` shall be true. -/

/-- We can choose that `φ(u, V)` is true, if the earlier choices are given by the set `e`. -/
def Admissible (φ D : (Fin 2 → M) → Prop) (e u : M) : Prop :=
  ∀ c, Large fun V ↦ D ![c, V] ∧ (∀ v < u, (φ ![v, V] ↔ v ∈ e)) ∧ φ ![u, V]

/-- The set `e` contains the right choices for all `u < m`. -/
def IsChoice (φ D : (Fin 2 → M) → Prop) (e m : M) : Prop := ∀ u < m, (u ∈ e ↔ Admissible φ D e u)

/-- The truth value that we choose for `φ(u, V)`. -/
def Chosen (φ D : (Fin 2 → M) → Prop) (u : M) : Prop :=
  ∃ e, IsChoice φ D e u ∧ Admissible φ D e u

/-- The set of the remaining sequences. -/
def Remaining (φ D : (Fin 2 → M) → Prop) (w : Fin 2 → M) : Prop :=
  D w ∧ ∀ u < w 0, (φ ![u, w 1] ↔ Chosen φ D u)

section Choice

variable {φ D : (Fin 2 → M) → Prop}

/-- Only the choices before `u` matter. -/
theorem admissible_congr {e e' u : M} (h : ∀ v < u, (v ∈ e ↔ v ∈ e')) :
    Admissible φ D e u ↔ Admissible φ D e' u := by
  have key {e e' : M} (h : ∀ v < u, (v ∈ e ↔ v ∈ e')) (ha : Admissible φ D e u) :
      Admissible φ D e' u := fun c ↦
    (ha c).mono fun V hV ↦ ⟨hV.1, fun v hv ↦ (hV.2.1 v hv).trans (h v hv), hV.2.2⟩
  exact ⟨key h, key fun v hv ↦ (h v hv).symm⟩

/-- The choices are unique. -/
theorem IsChoice.unique {e e' m m' : M} (h : IsChoice φ D e m) (h' : IsChoice φ D e' m') :
    ∀ u, u < m → u < m' → (u ∈ e ↔ u ∈ e') := by
  refine isInductiveFamily_definable.strong_induction (DefPred.predicate
    (P := fun w : Fin 5 → M ↦ w 0 < w 3 → w 0 < w 4 → (w 0 ∈ w 1 ↔ w 0 ∈ w 2))
      (by show_definable) ![e, e', m, m']) fun u ih hu hu' ↦ ?_
  rw [h u hu, h' u hu']
  exact admissible_congr fun v hv ↦ ih v hv (hv.trans hu) (hv.trans hu')

/-- For every `m` there is a set that contains the right choices for all `u < m`. -/
theorem exists_isChoice (hφ : DefPred φ) (hD : DefPred D) (m : M) : ∃ e, IsChoice φ D e m := by
  refine DefPred.ind (P := fun w : Fin 1 → M ↦ ∃ e, IsChoice φ D e (w 0))
    (by show_definable [IsChoice, Admissible, Large, Pow, IsInc, hφ.comp, hD.comp]) ![]
      ⟨0, fun u hu ↦ by simp at hu⟩ ?_ m
  rintro m ⟨e, he⟩
  replace he : IsChoice φ D e m := he
  obtain ⟨e', he'⟩ := DefPred.exists_code (P := fun w : Fin 3 → M ↦ (w 0 < w 2 ∧ w 0 ∈ w 1) ∨
      w 0 = w 2 ∧ Admissible φ D (w 1) (w 2))
    (by show_definable [Admissible, Large, Pow, IsInc, hφ.comp, hD.comp]) ![e, m] (m + 1)
  replace he' (x : M) : x ∈ e' ↔ x < m + 1 ∧ ((x < m ∧ x ∈ e) ∨ x = m ∧ Admissible φ D e m) := he' x
  have h₁ : ∀ v < m, (v ∈ e' ↔ v ∈ e) := fun v hv ↦ by
    rw [he']
    simp [hv, hv.ne, hv.trans (lt_add_one m)]
  refine ⟨e', fun u hu ↦ ?_⟩
  rcases (lt_succ_iff_le.mp hu).lt_or_eq with hu | rfl
  · rw [h₁ u hu, he u hu]
    exact admissible_congr fun v hv ↦ (h₁ v (hv.trans hu)).symm
  · rw [he', ← admissible_congr fun v hv ↦ (h₁ v hv).symm]
    simp

theorem IsChoice.chosen_iff {e m : M} (h : IsChoice φ D e m) {u : M} (hu : u < m) :
    Chosen φ D u ↔ u ∈ e := by
  constructor
  · rintro ⟨e', he', hu'⟩
    exact (h u hu).mpr ((admissible_congr fun v hv ↦
      he'.unique h v hv (hv.trans hu)).mp hu')
  · exact fun hue ↦ ⟨e, fun v hv ↦ h v (hv.trans hu), (h u hu).mp hue⟩

/-- After each choice the set of the remaining sequences is large. -/
theorem IsChoice.large (hφ : DefPred φ) (hD : DefPred D)
    (hmono : ∀ {c c' : M} (V), c ≤ c' → D ![c', V] → D ![c, V])
    (hlarge : ∀ c, Large fun V ↦ D ![c, V]) {e m : M} (h : IsChoice φ D e m) :
    ∀ u, u ≤ m → ∀ c, Large fun V ↦ D ![c, V] ∧ ∀ v < u, (φ ![v, V] ↔ v ∈ e) := by
  refine DefPred.ind (P := fun w : Fin 3 → M ↦ w 0 ≤ w 2 → ∀ c, Large fun V ↦ D ![c, V] ∧
    ∀ v < w 0, (φ ![v, V] ↔ v ∈ w 1)) (by show_definable [Large, Pow, IsInc, hφ.comp, hD.comp])
      ![e, m] (fun _ c ↦ (hlarge c).mono fun V hV ↦ ⟨hV, by simp⟩) fun u ih hu c ↦ ?_
  replace hu : u + 1 ≤ m := hu
  have hum : u < m := succ_le_iff_lt.mp hu
  replace ih : ∀ c, Large fun V ↦ D ![c, V] ∧ ∀ v < u, (φ ![v, V] ↔ v ∈ e) := ih hum.le
  change Large fun V ↦ D ![c, V] ∧ ∀ v < u + 1, (φ ![v, V] ↔ v ∈ e)
  by_cases hue : u ∈ e
  · refine ((h u hum).mp hue c).mono fun V ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, fun v hv ↦ ?_⟩
    rcases (lt_succ_iff_le.mp hv).lt_or_eq with hv | rfl
    exacts [h₂ v hv, iff_of_true h₃ hue]
  · obtain ⟨c₀, hc₀⟩ := not_forall.mp (mt (h u hum).mpr hue)
    have h₁ := Large.or (P := fun w : Fin 4 → M ↦ (D ![w 1, w 0] ∧
        ∀ v < w 2, (φ ![v, w 0] ↔ v ∈ w 3)) ∧ φ ![w 2, w 0])
      (Q := fun w : Fin 4 → M ↦ (D ![w 1, w 0] ∧
        ∀ v < w 2, (φ ![v, w 0] ↔ v ∈ w 3)) ∧ ¬φ ![w 2, w 0])
      (by show_definable [hφ.comp, hD.comp]) (by show_definable [hφ.comp, hD.comp])
      (p := ![max c c₀, u, e]) ((ih (max c c₀)).mono fun V hV ↦
        (em (φ ![u, V])).imp (fun h ↦ ⟨hV, h⟩) fun h ↦ ⟨hV, h⟩)
    rcases h₁ with h₁ | h₁
    · refine absurd (h₁.mono fun V ⟨⟨h₂, h₃⟩, h₄⟩ ↦ ?_) hc₀
      exact ⟨hmono V (le_max_right c c₀) h₂, h₃, h₄⟩
    · refine h₁.mono fun V ⟨⟨h₂, h₃⟩, h₄⟩ ↦ ⟨hmono V (le_max_left c c₀) h₂, fun v hv ↦ ?_⟩
      rcases (lt_succ_iff_le.mp hv).lt_or_eq with hv | rfl
      exacts [h₃ v hv, iff_of_false h₄ hue]

end Choice

/-- **Lemma 7.4 of the paper.** For a recursive list of formulas `φₖ(u, V)` there is a recursive
list of formulas `θₖ(u)` such that for all `n` and `c` the set of all `V` with `φₖ(u, V) ↔ θₖ(u)`
for all `k < n` and `u < c` is large. -/
theorem exists_select {φ : ℕ → (Fin 2 → M) → Prop} (hφ : RecPred φ) :
    ∃ θ : ℕ → (Fin 1 → M) → Prop, RecPred θ ∧ ∀ (n : ℕ) (c : M),
      Large fun V ↦ ∀ k < n, ∀ u < c, (φ k ![u, V] ↔ θ k ![u]) := by
  -- the set `Dₙ(c)` of the paper is `{V | D n ![c, V]}`
  let D (n : ℕ) : (Fin 2 → M) → Prop := Nat.rec (fun _ ↦ True) (fun k ↦ Remaining (φ k)) n
  have hD : RecPred D := recPred_of_succ hφ Remaining (fun P' Q' hP' hQ' ↦ by
    show_definable [Remaining, Chosen, IsChoice, Admissible, Large, Pow, IsInc, hP'.comp,
      hQ'.comp]) (defPred_const True) fun k ↦ rfl
  refine ⟨fun n w ↦ Chosen (φ n) (D n) (w 0), by
    show_definable [Chosen, IsChoice, Admissible, Large, Pow, IsInc, hφ.comp, hD.comp], ?_⟩
  have hmono (n : ℕ) {c c' : M} (V : M) (hc : c ≤ c') (h : D n ![c', V]) : D n ![c, V] := by
    induction n with
    | zero => trivial
    | succ n ih => exact ⟨ih h.1, fun u hu ↦ h.2 u (lt_of_lt_of_le hu hc)⟩
  have hlarge (n : ℕ) : ∀ c, Large fun V ↦ D n ![c, V] := by
    induction n with
    | zero => exact fun c ↦ large_true
    | succ n ih =>
      intro c
      obtain ⟨e, he⟩ := exists_isChoice (hφ.defPred n) (hD.defPred n) c
      refine (he.large (hφ.defPred n) (hD.defPred n) (hmono n) ih c le_rfl c).mono
        fun V hV ↦ ⟨hV.1, fun u hu ↦ ?_⟩
      exact (hV.2 u hu).trans (he.chosen_iff hu).symm
  intro n c
  refine (hlarge n c).mono fun V hV k hk u hu ↦ ?_
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    exacts [ih hV.1 hk, hV.2 u hu]

/-- **Definition 7.5 of the paper.** The set `𝓥` of increasing sequences is **indifferent** below
`c` if every `V ∈ 𝓥` has at least `c` entries, and if for all `V, W ∈ 𝓥` and all `u, v < c` of the
same type the pairs `(u, V)` and `(v, W)` have the same type. -/
def Indifferent (c : M) (𝓥 : Set M) : Prop :=
  (∀ V ∈ 𝓥, IsInc V ∧ c ≤ lh V) ∧
    ∀ V ∈ 𝓥, ∀ W ∈ 𝓥, ∀ u < c, ∀ v < c, SameType u v → SameType ⟪u, V⟫ ⟪v, W⟫

theorem Indifferent.mono {c c' : M} {𝓥 𝓥' : Set M} (h : Indifferent c 𝓥) (hc : c' ≤ c)
    (h' : 𝓥' ⊆ 𝓥) : Indifferent c' 𝓥' :=
  ⟨fun V hV ↦ ⟨(h.1 V (h' hV)).1, hc.trans (h.1 V (h' hV)).2⟩, fun V hV W hW u hu v hv ↦
    h.2 V (h' hV) W (h' hW) u (hu.trans_le hc) v (hv.trans_le hc)⟩

/-- **Lemma 7.6 of the paper**, for the function `λ(d) = (a + 1)(d + 1)`. -/
theorem exists_indifferent (hM : RecursivelySaturated ℒₒᵣ M) (c a : M) :
    ∃ d, c ≤ d ∧ ∃ Y, (∃ s, Pow Y ((a + 1) * (d + 1)) s) ∧ Indifferent c {V | Pow Y d V} := by
  -- the list of all formulas in the variables `u` and `V`
  let φ (n : ℕ) (w : Fin 2 → M) : Prop := M ⊧/![⟪w 0, w 1⟫] (nthFormula 1 n)
  have hφ : RecPred φ := by show_definable
  obtain ⟨θ, hθ, hlarge⟩ := exists_select hφ
  obtain ⟨x, hx⟩ := exists_forall_of_recPred hM (P := fun n (v : Fin 3 → M) ↦ v 1 ≤ π₁ (v 0) ∧
      (∃ s, Pow (π₂ (v 0)) ((v 2 + 1) * (π₁ (v 0) + 1)) s) ∧ ∀ V, Pow (π₂ (v 0)) (π₁ (v 0)) V →
        ∀ u < v 1, (φ n ![u, V] ↔ θ n ![u]))
    (by show_definable [Pow, IsInc, hφ.comp, hθ.comp]) ![c, a] fun m ↦ by
      obtain ⟨d, hd, h⟩ := hlarge (m + 1) c c
      obtain ⟨Y, hs, hY⟩ := h ((a + 1) * (d + 1))
      refine ⟨⟪d, Y⟫, fun n hn ↦ ⟨by simpa using hd, by simpa using hs, fun V hV u hu ↦ ?_⟩⟩
      exact hY V (by simpa using hV) n (Nat.lt_succ_of_le hn) u hu
  replace hx (n : ℕ) : c ≤ π₁ x ∧ (∃ s, Pow (π₂ x) ((a + 1) * (π₁ x + 1)) s) ∧
    ∀ V, Pow (π₂ x) (π₁ x) V → ∀ u < c, (φ n ![u, V] ↔ θ n ![u]) := hx n
  refine ⟨π₁ x, (hx 0).1, π₂ x, (hx 0).2.1, fun V hV ↦ ⟨hV.1, hV.2.1 ▸ (hx 0).1⟩, ?_⟩
  intro V hV W hW u hu v hv huv χ
  have h₁ := (hx (Encodable.encode χ)).2.2 V hV u hu
  have h₂ := (hx (Encodable.encode χ)).2.2 W hW v hv
  have h₃ := huv.pred (hθ.defPred (Encodable.encode χ))
  have h₄ := h₁.trans (h₃.trans h₂.symm)
  change M ⊧/![⟪u, V⟫] (nthFormula 1 (Encodable.encode χ)) ↔
    M ⊧/![⟪v, W⟫] (nthFormula 1 (Encodable.encode χ)) at h₄
  rwa [nthFormula_encode] at h₄

/-- **Corollary 7.7 (i) of the paper.** There are `V` and `W` such that `{V, W}` is indifferent
below `c`, and for all `u < c` we have `V(u) = W(u)` if and only if `u ∈ E`. Here `E` is a coded
set. The paper allows definable sets, but only the elements below `c` matter. -/
theorem exists_indifferent_iff (hM : RecursivelySaturated ℒₒᵣ M) (c E : M) :
    ∃ V W, Indifferent c {V, W} ∧ ∀ u < c, (znth V u = znth W u ↔ u ∈ E) := by
  classical
  obtain ⟨d, hd, Y, ⟨s, hs⟩, hY⟩ := exists_indifferent hM c 1
  have hlt {u : M} (hu : u < d) : 2 * u + 1 < (1 + 1) * (d + 1) := by
    calc 2 * u + 1 < 2 * u + 2 := by simp
      _ = 2 * (u + 1) := by rw [mul_add, mul_one]
      _ ≤ 2 * d := mul_le_mul' le_rfl (succ_le_iff_lt.mpr hu)
      _ ≤ (1 + 1) * (d + 1) := by rw [one_add_one_eq_two]; exact mul_le_mul' le_rfl le_self_add
  have hinc {u u' : M} (hu : u' < u) : 2 * u' + 1 < 2 * u := by
    calc 2 * u' + 1 < 2 * u' + 2 := by simp
      _ = 2 * (u' + 1) := by rw [mul_add, mul_one]
      _ ≤ 2 * u := mul_le_mul' le_rfl (succ_le_iff_lt.mpr hu)
  obtain ⟨V, hV, hV'⟩ := hs.exists_comp (v := fun v : Fin 1 → M ↦ 2 * v 0) (by show_definable) ![] d
    (fun u hu ↦ (lt_add_one _).trans (hlt hu)) fun u _ u' hu' ↦ (lt_add_one _).trans (hinc hu')
  have hwlt (u : M) (hu : u < d) :
      (if u ∈ E then 2 * u else 2 * u + 1) < (1 + 1) * (d + 1) := by
    split_ifs
    exacts [(lt_add_one _).trans (hlt hu), hlt hu]
  have hwinc (u : M) (_ : u < d) (u' : M) (hu' : u' < u) :
      (if u' ∈ E then 2 * u' else 2 * u' + 1) < if u ∈ E then 2 * u else 2 * u + 1 := by
    refine lt_of_le_of_lt (b := 2 * u' + 1) ?_ (lt_of_lt_of_le (hinc hu') ?_)
    · split_ifs
      exacts [(lt_add_one _).le, le_rfl]
    · split_ifs
      exacts [le_rfl, (lt_add_one _).le]
  obtain ⟨W, hW, hW'⟩ := hs.exists_comp
    (v := fun v : Fin 2 → M ↦ if v 0 ∈ v 1 then 2 * v 0 else 2 * v 0 + 1) (by show_definable)
      ![E] d hwlt hwinc
  refine ⟨V, W, hY.mono le_rfl ?_, fun u hu ↦ ?_⟩
  · rintro _ (rfl | rfl)
    exacts [hV, hW]
  · have hu' := hu.trans_le hd
    rw [hV' u hu', hW' u hu']
    change znth s (2 * u) = znth s (if u ∈ E then 2 * u else 2 * u + 1) ↔ u ∈ E
    split_ifs with h
    · exact iff_of_true rfl h
    · rw [hs.1.eq_iff (by rw [hs.2.1]; exact (lt_add_one _).trans (hlt hu'))
        (by rw [hs.2.1]; exact hlt hu')]
      exact iff_of_false (lt_add_one _).ne h

/-- An increasing function `v` that maps the `i`-th entry of the sequence `a` to `(i + 1)(d + 1)`.
Between two entries of `a` it goes up in steps of `1`. -/
theorem exists_places : ∃ v : (Fin 3 → M) → M, DefFun v ∧ ∀ {a d : M}, IsInc a →
    (∀ i < lh a, znth a i < d) → (∀ u < d, v ![u, a, d] < (lh a + 1) * (d + 1)) ∧
      (∀ u < d, ∀ u' < u, v ![u', a, d] < v ![u, a, d]) ∧
        ∀ i < lh a, v ![znth a i, a, d] = (i + 1) * (d + 1) := by
  -- the number of the entries up to `u`, and the distance from `u` to the last one
  obtain ⟨I, hI, hI'⟩ := exists_least (P := fun v : Fin 3 → M ↦ v 0 = lh (v 2) ∨
    v 1 < znth (v 2) (v 0)) (by show_definable)
  obtain ⟨T, hT, hT'⟩ := exists_least (P := fun v : Fin 3 → M ↦
    (∃ j < lh (v 2), znth (v 2) j + v 0 = v 1) ∨ v 0 = v 1) (by show_definable)
  refine ⟨fun v ↦ I ![v 0, v 1] * (v 2 + 1) + T ![v 0, v 1], by show_definable [hI.comp, hT.comp],
    fun {a d} ha had ↦ ?_⟩
  have hI₁ (u : M) := (hI' ![u, a] ⟨lh a, .inl rfl⟩).1
  have hI₂ (u : M) := (hI' ![u, a] ⟨lh a, .inl rfl⟩).2
  have hT₁ (u : M) := (hT' ![u, a] ⟨u, .inr rfl⟩).1
  have hT₂ (u : M) := (hT' ![u, a] ⟨u, .inr rfl⟩).2
  replace hI₁ (u : M) : I ![u, a] = lh a ∨ u < znth a (I ![u, a]) := hI₁ u
  replace hI₂ (u : M) : ∀ i < I ![u, a], ¬(i = lh a ∨ u < znth a i) := hI₂ u
  replace hT₁ (u : M) : (∃ j < lh a, znth a j + T ![u, a] = u) ∨ T ![u, a] = u := hT₁ u
  replace hT₂ (u : M) : ∀ t < T ![u, a], ¬((∃ j < lh a, znth a j + t = u) ∨ t = u) := hT₂ u
  have hIle (u : M) : I ![u, a] ≤ lh a := not_lt.mp fun h ↦ hI₂ u _ h (.inl rfl)
  have hTle (u : M) : T ![u, a] ≤ u := not_lt.mp fun h ↦ hT₂ u _ h (.inr rfl)
  have hItop (u : M) (j : M) (hj : j < lh a) : j < I ![u, a] ↔ znth a j ≤ u := by
    refine ⟨fun h ↦ not_lt.mp fun h' ↦ hI₂ u j h (.inr h'), fun h ↦ ?_⟩
    by_contra! hle
    rcases hI₁ u with h' | h'
    · exact (hle.trans_lt hj).ne h'
    · refine h.not_gt (h'.trans_le ?_)
      rcases hle.lt_or_eq with hle | hle
      exacts [(ha.2 j hj _ hle).le, hle ▸ le_rfl]
  refine ⟨fun u hu ↦ ?_, fun u hu u' hu' ↦ ?_, fun i hi ↦ ?_⟩
  · calc I ![u, a] * (d + 1) + T ![u, a] < I ![u, a] * (d + 1) + (d + 1) :=
          add_lt_add_right ((hTle u).trans_lt (hu.trans (lt_add_one d))) _
      _ = (I ![u, a] + 1) * (d + 1) := by rw [add_mul, one_mul]
      _ ≤ (lh a + 1) * (d + 1) := mul_le_mul' (add_le_add_left (hIle u) 1) le_rfl
  · change I ![u', a] * (d + 1) + T ![u', a] < I ![u, a] * (d + 1) + T ![u, a]
    rcases lt_or_ge (I ![u', a]) (I ![u, a]) with h | h
    · calc I ![u', a] * (d + 1) + T ![u', a] < I ![u', a] * (d + 1) + (d + 1) :=
            add_lt_add_right ((hTle u').trans_lt ((hu'.trans hu).trans (lt_add_one d))) _
        _ = (I ![u', a] + 1) * (d + 1) := by rw [add_mul, one_mul]
        _ ≤ I ![u, a] * (d + 1) := mul_le_mul' (succ_le_iff_lt.mpr h) le_rfl
        _ ≤ I ![u, a] * (d + 1) + T ![u, a] := le_self_add
    · -- no entry of `a` lies between `u'` and `u`
      have h₁ : I ![u', a] ≤ I ![u, a] := not_lt.mp fun h₂ ↦ by
        have h₃ := h₂.trans_le (hIle u')
        exact (hItop u _ h₃).not.mp (_root_.lt_irrefl _) (((hItop u' _ h₃).mp h₂).trans hu'.le)
      refine add_lt_add_of_le_of_lt (mul_le_mul' h₁ le_rfl) ?_
      rcases hT₁ u with ⟨j, hj, h₂⟩ | h₂
      · have h₃ : znth a j ≤ u' :=
          (hItop u' j hj).mp (((hItop u j hj).mpr (h₂ ▸ le_self_add)).trans_le h)
        obtain ⟨t, ht⟩ := exists_add_of_le h₃
        refine lt_of_le_of_lt (not_lt.mp fun h₄ ↦ hT₂ u' t h₄ (.inl ⟨j, hj, ht.symm⟩)) ?_
        refine lt_of_add_lt_add_left (a := znth a j) ?_
        rwa [← ht, h₂]
      · rw [h₂]
        exact (hTle u').trans_lt hu'
  · have h₁ : T ![znth a i, a] = 0 := by
      by_contra h
      exact hT₂ _ 0 (pos_iff_ne_zero.mpr h) (.inl ⟨i, hi, add_zero _⟩)
    have h₂ : I ![znth a i, a] = i + 1 := by
      refine le_antisymm ?_ (succ_le_iff_lt.mpr ((hItop _ i hi).mpr le_rfl))
      by_contra! h
      have h₃ : i + 1 < lh a := h.trans_le (hIle _)
      exact ((hItop _ (i + 1) h₃).mp h).not_gt (ha.2 _ h₃ i (lt_add_one i))
    change I ![znth a i, a] * (d + 1) + T ![znth a i, a] = _
    rw [h₁, h₂, add_zero]

/-- **Corollary 7.7 (ii) of the paper**, for two increasing sequences `a` and `a'` of the same
length. -/
theorem exists_indifferent_eq (hM : RecursivelySaturated ℒₒᵣ M) {c a a' : M} (ha : IsInc a)
    (ha' : IsInc a') (hl : lh a' = lh a) (hc : ∀ i < lh a, znth a i < c)
    (hc' : ∀ i < lh a, znth a' i < c) :
    ∃ V W, Indifferent c {V, W} ∧ ∀ i < lh a, znth V (znth a i) = znth W (znth a' i) := by
  obtain ⟨v, hv, hv'⟩ := exists_places (M := M)
  obtain ⟨d, hd, Y, ⟨s, hs⟩, hY⟩ := exists_indifferent hM c (lh a)
  obtain ⟨h₁, h₂, h₃⟩ := hv' (d := d) ha fun i hi ↦ (hc i hi).trans_le hd
  obtain ⟨h₁', h₂', h₃'⟩ := hv' (d := d) ha' fun i hi ↦ (hc' i (hl ▸ hi)).trans_le hd
  rw [hl] at h₁' h₃'
  obtain ⟨V, hV, hV'⟩ := hs.exists_comp hv ![a, d] d h₁ h₂
  obtain ⟨W, hW, hW'⟩ := hs.exists_comp hv ![a', d] d h₁' h₂'
  refine ⟨V, W, hY.mono le_rfl ?_, fun i hi ↦ ?_⟩
  · rintro _ (rfl | rfl)
    exacts [hV, hW]
  · rw [hV' _ ((hc i hi).trans_le hd), hW' _ ((hc' i hi).trans_le hd)]
    exact congrArg (znth s) ((h₃ i hi).trans (h₃' i hi).symm)

/-- **Corollary 7.7 (iii) of the paper.** For every `k` some coded set with exactly `k` elements is
indifferent below `c`. -/
theorem exists_indifferent_size (hM : RecursivelySaturated ℒₒᵣ M) (c k : M) :
    ∃ 𝓥 : M, HasSize 𝓥 k ∧ Indifferent c {V | V ∈ 𝓥} := by
  obtain ⟨d, hd, Y, ⟨s, hs⟩, hY⟩ := exists_indifferent hM (c + 1) k
  have hd' : 0 < d := lt_of_lt_of_le (by simp) hd
  -- the `j`-th sequence begins with the `j`-th entry of `s`
  obtain ⟨f, hf, hf'⟩ := exists_least (P := fun v : Fin 4 → M ↦ Seq (v 0) ∧ lh (v 0) = v 3 ∧
    ∀ u < v 3, znth (v 0) u = znth (v 2) (v 1 + u)) (by show_definable)
  have hlt {j u : M} (hj : j < k) (hu : u < d) : j + u < (k + 1) * (d + 1) := by
    calc j + u < k + d := add_lt_add hj hu
      _ ≤ k * (d + 1) + (d + 1) := add_le_add (le_mul_of_one_le_right' (by simp)) le_self_add
      _ = (k + 1) * (d + 1) := by rw [add_mul, one_mul]
  have hfj (j : M) (hj : j < k) : Pow Y d (f ![j, s, d]) ∧
      ∀ u < d, znth (f ![j, s, d]) u = znth s (j + u) := by
    obtain ⟨V, hV, hV'⟩ := hs.exists_comp (v := fun v : Fin 2 → M ↦ v 1 + v 0) (by show_definable)
      ![j] d (fun u hu ↦ hlt hj hu) fun u _ u' hu' ↦ add_lt_add_right hu' j
    replace hV' : ∀ u < d, znth V u = znth s (j + u) := hV'
    obtain ⟨h₁, h₂, h₃⟩ := (hf' ![j, s, d] ⟨V, hV.1.1, hV.2.1, hV'⟩).1
    replace h₁ : Seq (f ![j, s, d]) := h₁
    replace h₂ : lh (f ![j, s, d]) = d := h₂
    replace h₃ : ∀ u < d, znth (f ![j, s, d]) u = znth s (j + u) := h₃
    have h₄ : f ![j, s, d] = V := Seq.ext_znth h₁ hV.1.1 (h₂.trans hV.2.1.symm) fun u hu ↦ by
      rw [h₂] at hu
      rw [h₃ u hu, hV' u hu]
    exact ⟨h₄ ▸ hV, h₃⟩
  obtain ⟨𝓥, h𝓥, h𝓥'⟩ := exists_hasSize_range hf ![s, d] k fun i hi j hj h ↦ by
    have h₁ := (hfj i hi).2 0 hd'
    have h₂ := (hfj j (hj.trans hi)).2 0 hd'
    replace h : f ![j, s, d] = f ![i, s, d] := h
    rw [← h, h₂, hs.1.eq_iff (by rw [hs.2.1]; exact hlt (hj.trans hi) hd')
      (by rw [hs.2.1]; exact hlt hi hd'), add_zero, add_zero] at h₁
    exact hj.ne h₁
  refine ⟨𝓥, h𝓥, hY.mono (le_self_add) fun V hV ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := (h𝓥' V).mp hV
  exact (hfj j hj).1

end P0031
