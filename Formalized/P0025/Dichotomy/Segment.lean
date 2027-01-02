module

public import Formalized.P0025.Dichotomy.Table

/-!
# P0025: a table of nonstandard length gives an initial segment that satisfies Peano arithmetic

Let `a`, `b` be a table (see `Formalized.P0025.Dichotomy.Table`) of nonstandard length in a model
`M` of `PA⁻`. Let `J` be the set of all elements of `M` that are at most equal to a level `u i` with
a standard index `i`. The rules for the table say that the entries with a standard number `e`
describe the truth in `J`. So for every formula there is a standard number `e` such that the
relation with the number `e` is the relation which the formula defines in `J`
(`P0025.Good.exists_row_formula`). As the rules also give least witnesses, every nonempty subset of
`J` that is defined by a formula with parameters has a least element. Therefore `J` satisfies
induction (`P0025.Good.induction`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u v

namespace P0025

open Question

/-! ### The pairing function and the array -/

section Pairing

variable {M : Type u} [PAMinus M]

theorem pr_mono {x y x' y' : M} (h : x ≤ x') (h' : y ≤ y') : pr x y ≤ pr x' y' := by
  unfold pr; gcongr

theorem le_mul_self_of (x : M) : x ≤ x * x := by
  rcases eq_zero_or_eq_add_one x with rfl | ⟨y, rfl⟩
  · simp
  · exact le_mul_of_one_le_left zero_le le_add_self

theorem left_le_pr (x y : M) : x ≤ pr x y := le_add_self

theorem right_le_pr (x y : M) : y ≤ pr x y :=
  (le_add_self.trans (le_mul_self_of (x + y))).trans le_self_add

theorem pr_zero : pr (0 : M) 0 = 0 := by simp [pr]

theorem pr_lt {x y x' y' : M} (h : x + y < x' + y') : pr x y < pr x' y' :=
  calc (x + y) * (x + y) + x ≤ (x + y) * (x + y) + (x + y) := by gcongr; exact le_self_add
    _ < (x + y + 1) * (x + y + 1) := by
      have : (x + y + 1) * (x + y + 1) = (x + y) * (x + y) + (x + y) + (x + y + 1) := by ring
      rw [this]
      exact lt_add_of_pos_right _ (lt_of_lt_of_le zero_lt_one le_add_self)
    _ ≤ (x' + y') * (x' + y') := mul_le_mul' (add_one_le_iff.2 h) (add_one_le_iff.2 h)
    _ ≤ pr x' y' := le_self_add

theorem pr_inj {x y x' y' : M} (h : pr x y = pr x' y') : x = x' ∧ y = y' := by
  have hs : x + y = x' + y' := by
    rcases lt_trichotomy (x + y) (x' + y') with h' | h' | h'
    exacts [((pr_lt h').ne h).elim, h', ((pr_lt h').ne' h).elim]
  have hx : x = x' := by
    unfold pr at h
    rw [hs] at h
    exact add_left_cancel h
  subst hx
  exact ⟨rfl, add_left_cancel hs⟩

theorem natCast_pr (m n : ℕ) : ((pr m n : ℕ) : M) = pr (m : M) n := by simp [pr]

theorem Lk.unique {a b i r r' : M} (h : Lk a b i r) (h' : Lk a b i r') : r = r' := by
  obtain ⟨hr, q, _, hq⟩ := h
  obtain ⟨hr', q', _, hq'⟩ := h'
  have key : ∀ {q q' r r' d : M}, r ≤ d → q < q' → q * (d + 1) + r < q' * (d + 1) + r' := by
    intro q q' r r' d hr h
    calc q * (d + 1) + r < q * (d + 1) + (d + 1) := by gcongr; exact lt_add_one_iff.2 hr
      _ = (q + 1) * (d + 1) := by ring
      _ ≤ q' * (d + 1) := by gcongr; exact add_one_le_iff.2 h
      _ ≤ _ := le_self_add
  rcases lt_trichotomy q q' with h | rfl | h
  · exact ((key hr h).ne (hq ▸ hq')).elim
  · exact add_left_cancel (hq.symm.trans hq')
  · exact ((key hr' h).ne (hq' ▸ hq)).elim

theorem Div.tr_iff {l a b : M} (hD : Div l a b) {e y c : M} (he : e ≤ 8 * pr a a + 8) (hy : y ≤ a)
    (hc : c ≤ pr a a) : TrU a b e y c ↔ Tr a b e y c := by
  obtain ⟨r, hr, h⟩ := hD.2 e he y hy c hc 0 zero_le
  rw [add_zero] at h
  refine ⟨fun hU => ?_, fun h₁ r' _ h' => h'.unique h₁⟩
  obtain rfl := hU r hr h
  exact h

/-- The number `x` is the member with the index `j` of the sequence that `c` codes. -/
def Comp : ℕ → M → M → Prop
  | 0, c, x => ∃ c', c = pr x c'
  | j + 1, c, x => ∃ x' c', c = pr x' c' ∧ Comp j c' x

theorem comp_zero {x y c : M} : Comp 0 (pr y c) x ↔ x = y :=
  ⟨fun ⟨_, h⟩ => (pr_inj h).1.symm, fun h => ⟨c, by rw [h]⟩⟩

theorem comp_succ {j : ℕ} {x y c : M} : Comp (j + 1) (pr y c) x ↔ Comp j c x :=
  ⟨fun ⟨_, _, h, h'⟩ => (pr_inj h).2 ▸ h', fun h => ⟨y, c, rfl, h⟩⟩

theorem Comp.unique {j : ℕ} : ∀ {c x y : M}, Comp j c x → Comp j c y → x = y := by
  induction j with
  | zero => rintro _ x y ⟨c', rfl⟩ h; exact (comp_zero.1 h).symm
  | succ j ih => rintro _ x y ⟨x', c', rfl, h⟩ h'; exact ih h (comp_succ.1 h')

theorem comp_zero_zero : Comp 0 (0 : M) 0 := ⟨0, pr_zero.symm⟩

end Pairing

/-! ### Tables with standard indices -/

variable {M : Type u} [PAMinus M]

/-- What we need from a table of nonstandard length: the levels `U i` with standard indices, and the
rules. -/
structure Good (a b : M) (U : ℕ → M) : Prop where
  le (i : ℕ) : U i ≤ a
  nat_le (n i : ℕ) : (n : M) ≤ U i
  step (i : ℕ) : (U i + 1) * (U i + 1) ≤ U (i + 1)
  tr {e y c : M} : e ≤ 8 * pr a a + 8 → y ≤ a → c ≤ pr a a → (TrU a b e y c ↔ Tr a b e y c)
  wit {e y c s : M} : e ≤ 8 * pr a a + 8 → y ≤ a → c ≤ pr a a → s ≤ 2 →
    ∃ r ≤ a, Lk a b (4 * cell e y c + s) r
  rules (i : ℕ) {e₁ e₂ y c : M} : e₁ ≤ U i → e₂ ≤ U i → y ≤ U i → c ≤ U i →
    Rules a b (U (i + 1)) e₁ e₂ y c

theorem exists_good {l a b : M} (hl : ∀ n : ℕ, (n : M) < l) (hD : Div l a b) (hT : Tab l a b) :
    ∃ U : ℕ → M, Good a b U ∧ l ≤ U 0 := by
  choose U hU hU' using fun i : ℕ => hD.1 (i : M) (hl i).le
  have h0 : l ≤ U 0 := hT.1 _ (hU 0) (by simpa using hU' 0)
  have hs (i : ℕ) := hT.2 i (hl i).le (hl i) _ (hU i) _ (hU (i + 1)) (hU' i)
    (by simpa using hU' (i + 1))
  have hmono : Monotone U := monotone_nat_of_le_succ fun i =>
    ((le_mul_self_of _).trans (by gcongr <;> exact le_self_add)).trans (hs i).1
  exact ⟨U, ⟨hU, fun n i => ((hl n).le.trans h0).trans (hmono i.zero_le), fun i => (hs i).1,
    hD.tr_iff, fun he hy hc hs => hD.2 _ he _ hy _ hc _ hs,
    fun i e₁ e₂ y c h₁ h₂ h₃ h₄ => (hs i).2 e₁ h₁ e₂ h₂ y h₃ c h₄⟩, h0⟩

/-- The initial segment that is given by the levels. -/
def segment (U : ℕ → M) : Set M := {x | ∃ i, x ≤ U i}

/-- The relation `R` on the initial segment has a number. -/
def Row (a b : M) (U : ℕ → M) (R : M → M → Prop) : Prop :=
  ∃ e : ℕ, ∀ y ∈ segment U, ∀ c ∈ segment U, Tr a b (e : M) y c ↔ R y c

namespace Good

variable {a b : M} {U : ℕ → M} (h : Good a b U)

include h

theorem mono : Monotone U := monotone_nat_of_le_succ fun i =>
  ((le_mul_self_of _).trans (by gcongr <;> exact le_self_add)).trans (h.step i)

theorem natCast_mem (n : ℕ) : (n : M) ∈ segment U := ⟨0, h.nat_le n 0⟩

theorem zero_mem : (0 : M) ∈ segment U := by simpa using h.natCast_mem 0

theorem le_of_mem {x : M} (hx : x ∈ segment U) : x ≤ a := hx.elim fun i hi => hi.trans (h.le i)

omit h in
theorem mem_of_le {x y : M} (hx : x ∈ segment U) (hy : y ≤ x) : y ∈ segment U :=
  hx.imp fun _ => hy.trans

theorem exists_le₂ {x y : M} (hx : x ∈ segment U) (hy : y ∈ segment U) :
    ∃ i, x ≤ U i ∧ y ≤ U i :=
  let ⟨i, hi⟩ := hx
  let ⟨j, hj⟩ := hy
  ⟨max i j, hi.trans (h.mono (le_max_left i j)), hj.trans (h.mono (le_max_right i j))⟩

theorem add_mem {x y : M} (hx : x ∈ segment U) (hy : y ∈ segment U) : x + y ∈ segment U := by
  obtain ⟨i, hi, hj⟩ := h.exists_le₂ hx hy
  refine ⟨i + 1, le_trans ?_ (h.step i)⟩
  calc x + y ≤ U i + U i := add_le_add hi hj
    _ ≤ U i + U i + (U i * U i + 1) := le_self_add
    _ = (U i + 1) * (U i + 1) := by ring

theorem mul_mem {x y : M} (hx : x ∈ segment U) (hy : y ∈ segment U) : x * y ∈ segment U := by
  obtain ⟨i, hi, hj⟩ := h.exists_le₂ hx hy
  refine ⟨i + 1, le_trans ?_ (h.step i)⟩
  exact mul_le_mul' (hi.trans le_self_add) (hj.trans le_self_add)

theorem pr_mem {x y : M} (hx : x ∈ segment U) (hy : y ∈ segment U) : pr x y ∈ segment U :=
  h.add_mem (h.mul_mem (h.add_mem hx hy) (h.add_mem hx hy)) hx

theorem code_le {e₁ e₂ : ℕ} {k : M} (hk : k ≤ 8) :
    8 * pr (e₁ : M) e₂ + k ≤ 8 * pr a a + 8 := by
  have h₁ := h.le_of_mem (h.natCast_mem e₁)
  have h₂ := h.le_of_mem (h.natCast_mem e₂)
  have := pr_mono h₁ h₂
  gcongr

theorem natCast_le (e : ℕ) : (e : M) ≤ 8 * pr a a + 8 :=
  calc (e : M) ≤ a := h.le_of_mem (h.natCast_mem e)
    _ ≤ pr a a := left_le_pr a a
    _ ≤ 8 * pr a a := le_mul_of_one_le_left zero_le (by exact_mod_cast (by norm_num : 1 ≤ 8))
    _ ≤ _ := le_self_add

/-- The rule for one operation, for standard numbers `e₁`, `e₂` and arguments in the segment. -/
theorem rule {k : ℕ} {κ : M} (hκ : (k : M) = κ) (hk : k ≤ 8) {HU HE H : M → M → Prop}
    {e₁ e₂ : ℕ} {y c : M} (hy : y ∈ segment U) (hc : c ∈ segment U)
    (hR : ∀ i, (e₁ : M) ≤ U i → (e₂ : M) ≤ U i → y ≤ U i → c ≤ U i →
      Rule a b (U (i + 1)) e₁ e₂ y c κ HU HE)
    (h₁ : ∀ z₁ z₂, z₁ ≤ a → z₂ ≤ a → HU z₁ z₂ → H z₁ z₂)
    (h₂ : ∀ z₁ z₂, z₁ ≤ a → z₂ ≤ a → H z₁ z₂ → HE z₁ z₂) :
    Tr a b ((8 * pr e₁ e₂ + k : ℕ) : M) y c ↔
      ∃ z₁ ∈ segment U, ∃ z₂ ∈ segment U, H z₁ z₂ := by
  have hcode : ((8 * pr e₁ e₂ + k : ℕ) : M) = 8 * pr (e₁ : M) e₂ + κ := by
    rw [← hκ, ← natCast_pr]; push_cast; ring
  have hk' : κ ≤ 8 := by rw [← hκ]; exact_mod_cast hk
  have hya := h.le_of_mem hy
  have hca := (h.le_of_mem hc).trans (left_le_pr a a)
  rw [hcode]
  constructor
  · intro hT
    obtain ⟨i, hyi, hci⟩ := h.exists_le₂ hy hc
    obtain ⟨z₁, hz₁, hz₁'⟩ := h.wit (s := 1) (h.code_le hk') hya hca
      (by exact_mod_cast (by norm_num : 1 ≤ 2))
    obtain ⟨z₂, hz₂, hz₂'⟩ := h.wit (s := 2) (h.code_le hk') hya hca le_rfl
    obtain ⟨h₃, h₄, h₅⟩ := (hR i (h.nat_le _ i) (h.nat_le _ i) hyi hci).1 hT z₁ hz₁ z₂ hz₂ hz₁' hz₂'
    exact ⟨z₁, ⟨_, h₃⟩, z₂, ⟨_, h₄⟩, h₁ _ _ hz₁ hz₂ h₅⟩
  · rintro ⟨z₁, hz₁, z₂, hz₂, hH⟩
    obtain ⟨i, hyi, hci⟩ := h.exists_le₂ hy hc
    obtain ⟨j, hz₁j, hz₂j⟩ := h.exists_le₂ hz₁ hz₂
    have hi := h.mono (le_max_left i j)
    have hj := h.mono ((le_max_right i j).trans (Nat.le_succ _))
    exact (h.tr (h.code_le hk') hya hca).1 ((hR (max i j) (h.nat_le _ _) (h.nat_le _ _)
      (hyi.trans hi) (hci.trans hi)).2 z₁ (hz₁j.trans hj) z₂ (hz₂j.trans hj)
        (h₂ _ _ (h.le_of_mem hz₁) (h.le_of_mem hz₂) hH))

/-! ### Relations that have a number -/

variable {R S : M → M → Prop}

theorem tr_iff_of_mem (e : ℕ) {y c : M} (hy : y ≤ a) (hc : c ≤ a) :
    TrU a b (e : M) y c ↔ Tr a b (e : M) y c :=
  h.tr (h.natCast_le e) hy (hc.trans (left_le_pr a a))

theorem row_succ (hR : Row a b U R) :
    Row a b U fun y c => ∃ z ∈ segment U, R z c ∧ y = z + 1 := by
  obtain ⟨e, he⟩ := hR
  refine ⟨8 * pr e 0 + 1, fun y hy c hc => ?_⟩
  have hca := h.le_of_mem hc
  refine (h.rule (k := 1) Nat.cast_one (by norm_num) hy hc (H := fun z₁ _ => Tr a b e z₁ c ∧
    y = z₁ + 1) (fun i h₁ h₂ h₃ h₄ => (h.rules i h₁ h₂ h₃ h₄).1) ?_ ?_).trans ?_
  · exact fun z₁ _ hz₁ _ h' => ⟨(h.tr_iff_of_mem e hz₁ hca).1 h'.1, h'.2⟩
  · exact fun _ _ _ _ => id
  · exact ⟨fun ⟨z, hz, _, _, h', h''⟩ => ⟨z, hz, (he z hz c hc).1 h', h''⟩, fun ⟨z, hz, h', h''⟩ =>
      ⟨z, hz, 0, h.zero_mem, (he z hz c hc).2 h', h''⟩⟩

/-- The three operations that combine a value of `R` and a value of `S`. -/
theorem row_two {k : ℕ} {κ : M} (hκ : (k : M) = κ) (hk : k ≤ 8) {Q : M → M → M → Prop}
    (hQ : ∀ i {e₁ e₂ y c : M}, e₁ ≤ U i → e₂ ≤ U i → y ≤ U i → c ≤ U i →
      Rule a b (U (i + 1)) e₁ e₂ y c κ
        (fun z₁ z₂ => TrU a b e₁ z₁ c ∧ TrU a b e₂ z₂ c ∧ Q y z₁ z₂)
        fun z₁ z₂ => Tr a b e₁ z₁ c ∧ Tr a b e₂ z₂ c ∧ Q y z₁ z₂)
    (hR : Row a b U R) (hS : Row a b U S) :
    Row a b U fun y c => ∃ z₁ ∈ segment U, ∃ z₂ ∈ segment U, R z₁ c ∧ S z₂ c ∧ Q y z₁ z₂ := by
  obtain ⟨e₁, he₁⟩ := hR
  obtain ⟨e₂, he₂⟩ := hS
  refine ⟨8 * pr e₁ e₂ + k, fun y hy c hc => ?_⟩
  have hca := h.le_of_mem hc
  refine (h.rule hκ hk hy hc (H := fun z₁ z₂ => Tr a b e₁ z₁ c ∧ Tr a b e₂ z₂ c ∧ Q y z₁ z₂)
    (fun i h₁ h₂ h₃ h₄ => hQ i h₁ h₂ h₃ h₄) ?_ ?_).trans ?_
  · exact fun z₁ z₂ hz₁ hz₂ h' => ⟨(h.tr_iff_of_mem e₁ hz₁ hca).1 h'.1,
      (h.tr_iff_of_mem e₂ hz₂ hca).1 h'.2.1, h'.2.2⟩
  · exact fun _ _ _ _ => id
  · refine exists_congr fun z₁ => and_congr_right fun hz₁ => exists_congr fun z₂ =>
      and_congr_right fun hz₂ => and_congr (he₁ z₁ hz₁ c hc) (and_congr_left' (he₂ z₂ hz₂ c hc))

theorem row_add (hR : Row a b U R) (hS : Row a b U S) :
    Row a b U fun y c => ∃ z₁ ∈ segment U, ∃ z₂ ∈ segment U, R z₁ c ∧ S z₂ c ∧ y = z₁ + z₂ :=
  h.row_two (k := 2) (Q := fun y z₁ z₂ => y = z₁ + z₂) Nat.cast_ofNat (by norm_num)
    (fun i _ _ _ _ h₁ h₂ h₃ h₄ => (h.rules i h₁ h₂ h₃ h₄).2.1) hR hS

theorem row_mul (hR : Row a b U R) (hS : Row a b U S) :
    Row a b U fun y c => ∃ z₁ ∈ segment U, ∃ z₂ ∈ segment U, R z₁ c ∧ S z₂ c ∧ y = z₁ * z₂ :=
  h.row_two (k := 3) (Q := fun y z₁ z₂ => y = z₁ * z₂) Nat.cast_ofNat (by norm_num)
    (fun i _ _ _ _ h₁ h₂ h₃ h₄ => (h.rules i h₁ h₂ h₃ h₄).2.2.1) hR hS

theorem row_lt (hR : Row a b U R) (hS : Row a b U S) :
    Row a b U fun _ c => ∃ z₁ ∈ segment U, ∃ z₂ ∈ segment U, R z₁ c ∧ S z₂ c ∧ z₁ < z₂ :=
  h.row_two (k := 5) (Q := fun _ z₁ z₂ => z₁ < z₂) Nat.cast_ofNat (by norm_num)
    (fun i _ _ _ _ h₁ h₂ h₃ h₄ => (h.rules i h₁ h₂ h₃ h₄).2.2.2.2.1) hR hS

theorem row_eq (hR : Row a b U R) (hS : Row a b U S) :
    Row a b U fun _ c => ∃ z ∈ segment U, R z c ∧ S z c := by
  obtain ⟨e₁, he₁⟩ := hR
  obtain ⟨e₂, he₂⟩ := hS
  refine ⟨8 * pr e₁ e₂ + 4, fun y hy c hc => ?_⟩
  have hca := h.le_of_mem hc
  refine (h.rule (k := 4) Nat.cast_ofNat (by norm_num) hy hc (H := fun z₁ _ => Tr a b e₁ z₁ c ∧
    Tr a b e₂ z₁ c) (fun i h₁ h₂ h₃ h₄ => (h.rules i h₁ h₂ h₃ h₄).2.2.2.1) ?_ ?_).trans ?_
  · exact fun z₁ _ hz₁ _ h' => ⟨(h.tr_iff_of_mem e₁ hz₁ hca).1 h'.1,
      (h.tr_iff_of_mem e₂ hz₁ hca).1 h'.2⟩
  · exact fun _ _ _ _ => id
  · exact ⟨fun ⟨z, hz, _, _, h', h''⟩ => ⟨z, hz, (he₁ z hz c hc).1 h', (he₂ z hz c hc).1 h''⟩,
      fun ⟨z, hz, h', h''⟩ => ⟨z, hz, 0, h.zero_mem, (he₁ z hz c hc).2 h', (he₂ z hz c hc).2 h''⟩⟩

theorem row_comp (j : ℕ) : Row a b U fun y c => Comp j c y := by
  induction j with
  | zero =>
    refine ⟨8 * pr 0 0 + 6, fun y hy c hc => ?_⟩
    refine (h.rule (k := 6) Nat.cast_ofNat (by norm_num) hy hc (H := fun z₁ _ => c = pr y z₁)
      (fun i h₁ h₂ h₃ h₄ => (h.rules i h₁ h₂ h₃ h₄).2.2.2.2.2.1) (fun _ _ _ _ => id)
      fun _ _ _ _ => id).trans ?_
    exact ⟨fun ⟨z, _, _, _, h'⟩ => ⟨z, h'⟩, fun ⟨z, h'⟩ =>
      ⟨z, mem_of_le hc (h' ▸ right_le_pr _ _), 0, h.zero_mem, h'⟩⟩
  | succ j ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨8 * pr e 0 + 7, fun y hy c hc => ?_⟩
    refine (h.rule (k := 7) Nat.cast_ofNat (by norm_num) hy hc (H := fun z₁ z₂ => c = pr z₁ z₂ ∧
      Tr a b e y z₂) (fun i h₁ h₂ h₃ h₄ => (h.rules i h₁ h₂ h₃ h₄).2.2.2.2.2.2.1) ?_ ?_).trans ?_
    · exact fun z₁ z₂ _ hz₂ h' => ⟨h'.1, (h.tr_iff_of_mem e (h.le_of_mem hy) hz₂).1 h'.2⟩
    · exact fun _ _ _ _ => id
    · refine ⟨fun ⟨z₁, _, z₂, hz₂, h', h''⟩ => ⟨z₁, z₂, h', (he y hy z₂ hz₂).1 h''⟩,
        fun ⟨z₁, z₂, h', h''⟩ => ?_⟩
      have hz₂ := mem_of_le hc (h' ▸ right_le_pr z₁ z₂)
      exact ⟨z₁, mem_of_le hc (h' ▸ left_le_pr z₁ z₂), z₂, hz₂, h', (he y hy z₂ hz₂).2 h''⟩

/-- The last operation, together with the least witness. -/
theorem row_diff (hR : Row a b U R) (hS : Row a b U S) :
    (Row a b U fun _ c => ∃ z ∈ segment U, R 0 (pr z c) ∧ ¬ S 0 (pr z c)) ∧
      ∀ c ∈ segment U, (∃ z ∈ segment U, R 0 (pr z c) ∧ ¬ S 0 (pr z c)) →
        ∃ z ∈ segment U, (R 0 (pr z c) ∧ ¬ S 0 (pr z c)) ∧
          ∀ z' < z, R 0 (pr z' c) → S 0 (pr z' c) := by
  obtain ⟨e₁, he₁⟩ := hR
  obtain ⟨e₂, he₂⟩ := hS
  have key : ∀ y ∈ segment U, ∀ c ∈ segment U, Tr a b ((8 * pr e₁ e₂ + 8 : ℕ) : M) y c ↔
      ∃ z₁ ∈ segment U, ∃ z₂ ∈ segment U, Tr a b e₁ 0 (pr z₁ c) ∧ ¬ Tr a b e₂ 0 (pr z₁ c) := by
    intro y hy c hc
    have hca := h.le_of_mem hc
    refine h.rule (k := 8) Nat.cast_ofNat le_rfl hy hc
      (fun i h₁ h₂ h₃ h₄ => (h.rules i h₁ h₂ h₃ h₄).2.2.2.2.2.2.2) ?_ ?_
    · exact fun z₁ _ hz₁ _ h' =>
        ⟨(h.tr (h.natCast_le e₁) zero_le (pr_mono hz₁ hca)).1 h'.1.1, h'.1.2⟩
    · exact fun z₁ _ hz₁ _ h' =>
        ⟨h'.1, fun h'' => h'.2 ((h.tr (h.natCast_le e₂) zero_le (pr_mono hz₁ hca)).1 h'')⟩
  have key' : ∀ z ∈ segment U, ∀ c ∈ segment U, (Tr a b e₁ 0 (pr z c) ∧ ¬ Tr a b e₂ 0 (pr z c) ↔
      R 0 (pr z c) ∧ ¬ S 0 (pr z c)) := fun z hz c hc =>
    and_congr (he₁ 0 h.zero_mem _ (h.pr_mem hz hc)) (not_congr (he₂ 0 h.zero_mem _
      (h.pr_mem hz hc)))
  refine ⟨⟨8 * pr e₁ e₂ + 8, fun y hy c hc => (key y hy c hc).trans ?_⟩, fun c hc => ?_⟩
  · exact ⟨fun ⟨z, hz, _, _, h'⟩ => ⟨z, hz, (key' z hz c hc).1 h'⟩, fun ⟨z, hz, h'⟩ =>
      ⟨z, hz, 0, h.zero_mem, (key' z hz c hc).2 h'⟩⟩
  · rintro ⟨z, hz, h'⟩
    have hca := h.le_of_mem hc
    have hT := (key 0 h.zero_mem c hc).2 ⟨z, hz, 0, h.zero_mem, (key' z hz c hc).2 h'⟩
    -- the rule with the least witness
    have hcode : ((8 * pr e₁ e₂ + 8 : ℕ) : M) = 8 * pr (e₁ : M) e₂ + 8 := by
      rw [← natCast_pr]; push_cast; ring
    rw [hcode] at hT
    obtain ⟨i, hci⟩ := hc
    have hca' := hca.trans (left_le_pr a a)
    obtain ⟨z₁, hz₁, hz₁'⟩ := h.wit (s := 1) (h.code_le (e₁ := e₁) (e₂ := e₂) le_rfl)
      (zero_le : (0 : M) ≤ a) hca' (by exact_mod_cast (by norm_num : 1 ≤ 2))
    obtain ⟨z₂, hz₂, hz₂'⟩ := h.wit (s := 2) (h.code_le (e₁ := e₁) (e₂ := e₂) le_rfl)
      (zero_le : (0 : M) ≤ a) hca' le_rfl
    obtain ⟨h₃, _, h₅, h₆⟩ := (h.rules i (h.nat_le e₁ i) (h.nat_le e₂ i) (zero_le : (0 : M) ≤ U i)
      hci).2.2.2.2.2.2.2.1 hT z₁ hz₁ z₂ hz₂ hz₁' hz₂'
    have hz₁s : z₁ ∈ segment U := ⟨_, h₃⟩
    have hc : c ∈ segment U := ⟨i, hci⟩
    refine ⟨z₁, hz₁s, (key' z₁ hz₁s c hc).1
      ⟨(h.tr (h.natCast_le e₁) zero_le (pr_mono hz₁ hca)).1 h₅.1, h₅.2⟩, fun z' hz' hR' => ?_⟩
    have hz's := mem_of_le hz₁s hz'.le
    have hm := h.pr_mem hz's hc
    exact (he₂ 0 h.zero_mem _ hm).1 ((h.tr (h.natCast_le e₂) zero_le
      (pr_mono (h.le_of_mem hz's) hca)).1 (h₆ z' hz'.le hz' ((he₁ 0 h.zero_mem _ hm).2 hR')))

end Good

end P0025
