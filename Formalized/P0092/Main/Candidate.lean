module

public import Formalized.P0092.Main.Search

/-!
# P0092: candidates for the leaves of the next stage

Let `S` be a stage whose data are internal (`P0092.Main.IsInternal`), and let `σ` be an internal
function. We look for an extension of `S` that splits all leaves by `σ`. The set `E'` of its leaves
and the map `π` to the leaves of `S` are given. A candidate at the place `n` is a list `z` of
numbers that contains the left endpoints, the lengths and the widths of all new leaves
(`P0092.Main.zlo`, `zlen`, `zwid`).

`P0092.Main.Valid` lists the conditions on these numbers. For a valid candidate we consider all
tuples in the new box that satisfy the condition on sections in `P0092.Ext` and the condition in
`P0092.Splits` for all leaves (`P0092.Main.Keep`). Both conditions are internal
(`P0092.Main.internal_valid`, `P0092.Main.internal_keep`).

The condition in `P0092.Splits` speaks about all increasing maps `φ : ℕ → ℕ`. Only the values of
`φ` at the endpoints of the intervals matter, and we may subtract a constant from all of them if
they are large. So it suffices to consider finitely many bounded values
(`P0092.Main.splitAt_iff`).
-/

@[expose] public section

open Filter Finset

namespace P0092.Main

set_option linter.concreteInstances false

variable [Models] {X : Type*} [Primcodable X]

/-- A stage is *internal* if the endpoints, the lengths and the widths of its leaves are internal
sequences, and if its sets of tuples are given by an internal relation. -/
structure IsInternal (S : Stage) : Prop where
  lo : ∀ e ∈ S.E, IntSeq (S.lo e)
  len : ∀ e ∈ S.E, IntSeq (S.len e)
  W : ∀ e ∈ S.E, IntSeq (S.W e)
  Γ : Internal fun n (l : List ℕ) => fs l ∈ S.Γ n

theorem IsInternal.hi {S : Stage} (hS : IsInternal S) {e : ℕ} (he : e ∈ S.E) : IntSeq (S.hi e) :=
  IntFun.add (hS.lo e he) (hS.len e he)

/-- The first stage is internal. -/
theorem isInternal_root : IsInternal Stage.root where
  lo _ _ := intFun_const 0
  len _ _ := intFun_index.pow (intFun_const 2)
  W _ _ := intFun_index
  Γ := internal_mem_finsupp {0} (fun _ _ => intFun_const 0)
    (fun _ _ => intFun_index.pow (intFun_const 2)) intFun_id

/-! ### The numbers in a candidate -/

/-- The left endpoint of the leaf `c` in the candidate `z`. -/
def zlo (z : List ℕ) (c : ℕ) : ℕ := z.getD (3 * c) 0

/-- The length of the interval of the leaf `c` in the candidate `z`. -/
def zlen (z : List ℕ) (c : ℕ) : ℕ := z.getD (3 * c + 1) 0

/-- The width of the leaf `c` in the candidate `z`. -/
def zwid (z : List ℕ) (c : ℕ) : ℕ := z.getD (3 * c + 2) 0

variable {z : ℕ → X → List ℕ}

theorem IntFun.zlo (hz : IntFun z) (c : ℕ) : IntFun fun n x => zlo (z n x) c :=
  hz.getD (intFun_const _)

theorem IntFun.zlen (hz : IntFun z) (c : ℕ) : IntFun fun n x => zlen (z n x) c :=
  hz.getD (intFun_const _)

theorem IntFun.zwid (hz : IntFun z) (c : ℕ) : IntFun fun n x => zwid (z n x) c :=
  hz.getD (intFun_const _)

/-- The conditions on the numbers in the candidate `z`. Here `J` is a fixed exponent, and `D` is the
set of the leaves that keep the width of the leaf above them. -/
def Valid (S : Stage) (E' D : Finset ℕ) (π : ℕ → ℕ) (J n : ℕ) (z : List ℕ) : Prop :=
  ∀ c ∈ E', (1 ≤ zwid z c ∧ zwid z c ≤ n) ∧ zlo z c + zlen z c ≤ n ^ 2 ∧
    n * zwid z c ^ J ≤ zlen z c ^ J ∧
    (S.lo (π c) n ≤ zlo z c ∧ zlo z c + zlen z c ≤ S.hi (π c) n) ∧
    (c ∈ D → zwid z c = S.W (π c) n)

theorem internal_valid {S : Stage} (hS : IsInternal S) {E' D : Finset ℕ} {π : ℕ → ℕ} {J : ℕ}
    (hπ : ∀ c ∈ E', π c ∈ S.E) : Internal (Valid S E' D π J) := by
  have hz : IntFun fun _ (z : List ℕ) => z := intFun_id
  refine Internal.forall_finset E' fun c hc => ?_
  refine (((intFun_const 1).le (hz.zwid c)).and ((hz.zwid c).le intFun_index)).and ?_
  refine (((hz.zlo c).add (hz.zlen c)).le (intFun_index.pow (intFun_const 2))).and ?_
  refine ((intFun_index.mul ((hz.zwid c).pow (intFun_const J))).le
    ((hz.zlen c).pow (intFun_const J))).and ?_
  refine (((hS.lo _ (hπ c hc)).intFun.le (hz.zlo c)).and
    (((hz.zlo c).add (hz.zlen c)).le (hS.hi (hπ c hc)).intFun)).and ?_
  exact (internal_const _).imp ((hz.zwid c).eq (hS.W _ (hπ c hc)).intFun)

/-! ### The condition on sections -/

/-- The condition on sections in `P0092.Ext` for one tuple `x`. -/
def SectAt (S : Stage) (E' : Finset ℕ) (π : ℕ → ℕ) (n : ℕ) (x : ℕ →₀ ℕ) : Prop :=
  ∀ s : ℕ → ℕ, (∀ e ∈ S.E, s e ∈ E' ∧ π (s e) = e) →
    Finsupp.indicator S.E (fun e _ => x (s e)) ∈ S.Γ n

theorem internal_sectAt {S : Stage} (hS : IsInternal S) (E' : Finset ℕ) (π : ℕ → ℕ)
    {l : ℕ → X → List ℕ} (hl : IntFun l) :
    Internal fun n x => SectAt S E' π n (fs (l n x)) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ i ∈ S.E, i < M :=
    ⟨S.E.sup id + 1, fun i hi => Nat.lt_succ_of_le (le_sup (f := id) hi)⟩
  let T : Finset ((e : ℕ) → e ∈ S.E → ℕ) := S.E.pi fun e => {c ∈ E' | π c = e}
  let ext : ((e : ℕ) → e ∈ S.E → ℕ) → ℕ → ℕ := fun p e => if h : e ∈ S.E then p e h else 0
  refine (Internal.forall_finset T fun p _ =>
    hS.Γ.comp_intFun (hl.pull S.E M (ext p))).congr' fun n x => ?_
  simp only [fs_pull hM]
  constructor
  · intro h s hs
    have := h (fun e _ => s e) (mem_pi.2 fun e he => mem_filter.2 (hs e he))
    convert this using 1
    refine congrArg (Finsupp.indicator S.E) (funext fun e => funext fun he => ?_)
    simp [ext, he]
  · intro h p hp
    refine h (ext p) fun e he => ?_
    simpa [ext, he] using mem_filter.1 (mem_pi.1 hp e he)

/-! ### The condition on splitting -/

section Splitting

variable {m : ℕ} (S : Stage) (E' : Finset ℕ) (π : ℕ → ℕ) (σ : ℕ → ℕ → (Fin m → ℕ) → ℕ)

/-- The condition in `P0092.Splits` for one tuple `x`. The endpoints and widths of the new leaves
are taken from the candidate `z`. -/
def SplitAt (n : ℕ) (z : List ℕ) (e : ℕ) (f : Fin m → ℕ) (x : ℕ →₀ ℕ) : Prop :=
  ∀ φ : ℕ → ℕ, Monotone φ → φ (S.hi e n) ≤ φ (S.lo e n) + S.W e n →
    ∃ c ∈ E', π c = e ∧ φ (zlo z c + zlen z c) ≤ φ (zlo z c) + zwid z c ∧
      ¬ (φ (zlo z c) ≤ σ n (x c) (fun l => x (f l)) ∧
        σ n (x c) (fun l => x (f l)) < φ (zlo z c + zlen z c))

/-- The numbers of the endpoints that are relevant for the leaf `e`: the numbers `2 * c` and
`2 * c + 1` belong to the new leaf `c` below `e`, and `2 * M` and `2 * M + 1` belong to `e`. -/
def places (M e : ℕ) : Finset ℕ :=
  {i ∈ range (2 * M + 2) | 2 * M ≤ i ∨ i / 2 ∈ E' ∧ π (i / 2) = e}

/-- The endpoint with the number `i`. -/
def point (M n : ℕ) (z : List ℕ) (e i : ℕ) : ℕ :=
  if i = 2 * M then S.lo e n else if i = 2 * M + 1 then S.hi e n
  else if i % 2 = 0 then zlo z (i / 2) else zlo z (i / 2) + zlen z (i / 2)

/-- The condition `P0092.Main.SplitAt` for bounded values of `φ` at the endpoints. The value at the
endpoint with the number `i` is the entry of the list `y` with this number. -/
def SplitB (M n : ℕ) (z : List ℕ) (e : ℕ) (f : Fin m → ℕ) (x : ℕ →₀ ℕ) : Prop :=
  ∀ y ∈ tuples (2 * n ^ 2 + 2) (2 * M + 2),
    (∀ i ∈ places E' π M e, ∀ j ∈ places E' π M e,
      point S M n z e i ≤ point S M n z e j → y.getD i 0 ≤ y.getD j 0) →
    y.getD (2 * M + 1) 0 ≤ y.getD (2 * M) 0 + S.W e n →
    ∃ c ∈ E', π c = e ∧ y.getD (2 * c + 1) 0 ≤ y.getD (2 * c) 0 + zwid z c ∧
      ¬ (y.getD (2 * c) 0 ≤ σ n (x c) (fun l => x (f l)) ∧
        σ n (x c) (fun l => x (f l)) < y.getD (2 * c + 1) 0)

variable {S E' π σ}

omit [Models] in
/-- **Finitely many values suffice.** Suppose that the new leaves below `e` lie in the interval of
`e`, that the width of `e` is at most `n`, and that the values of `σ` are at most `n ^ 2`. Then the
condition on splitting for all increasing maps `φ` is equivalent to the condition for bounded values
at the endpoints. -/
theorem splitAt_iff {M n : ℕ} {z : List ℕ} {e : ℕ} {f : Fin m → ℕ} {x : ℕ →₀ ℕ}
    (hM : ∀ c ∈ E', c < M) (hW : S.W e n ≤ n)
    (hz : ∀ c ∈ E', π c = e → S.lo e n ≤ zlo z c ∧ zlo z c + zlen z c ≤ S.hi e n)
    (hv : ∀ c ∈ E', σ n (x c) (fun l => x (f l)) ≤ n ^ 2) :
    SplitAt S E' π σ n z e f x ↔ SplitB S E' π σ M n z e f x := by
  have p0 : point S M n z e (2 * M) = S.lo e n := by simp [point]
  have p1 : point S M n z e (2 * M + 1) = S.hi e n := by simp [point]
  have pc : ∀ c < M, point S M n z e (2 * c) = zlo z c ∧
      point S M n z e (2 * c + 1) = zlo z c + zlen z c := by
    intro c hc
    have h₁ : (2 * c + 1) / 2 = c := by omega
    have h₂ : 2 * c ≠ 2 * M := by omega
    have h₃ : 2 * c ≠ 2 * M + 1 := by omega
    have h₄ : 2 * c + 1 ≠ 2 * M := by omega
    have h₅ : 2 * c + 1 ≠ 2 * M + 1 := by omega
    have h₆ : (2 * c + 1) % 2 ≠ 0 := by omega
    constructor
    · simp only [point, h₂, h₃, ite_false, Nat.mul_mod_right, ite_true,
        Nat.mul_div_cancel_left c two_pos]
    · simp only [point, h₄, h₅, h₆, h₁, ite_false]
  have m0 : 2 * M ∈ places E' π M e := by simp [places]
  have m1 : 2 * M + 1 ∈ places E' π M e := by simp [places]
  have mc : ∀ c ∈ E', π c = e → 2 * c ∈ places E' π M e ∧ 2 * c + 1 ∈ places E' π M e := by
    intro c hc hce
    have h₁ : (2 * c + 1) / 2 = c := by omega
    have := hM c hc
    simp only [places, mem_filter, mem_range, h₁, Nat.mul_div_cancel_left c two_pos]
    exact ⟨⟨by omega, .inr ⟨hc, hce⟩⟩, by omega, .inr ⟨hc, hce⟩⟩
  constructor
  · intro h y _ hmono hus
    obtain ⟨φ, hφ, hφy⟩ := exists_monotone_forall_eq (places E' π M e) (point S M n z e)
      (fun i => y.getD i 0) hmono
    obtain ⟨c, hc, hce, h₁, h₂⟩ := h φ hφ (by
      rw [← p0, ← p1, hφy _ m0, hφy _ m1]
      exact hus)
    have h₃ := hφy _ (mc c hc hce).1
    have h₄ := hφy _ (mc c hc hce).2
    rw [(pc c (hM c hc)).1] at h₃
    rw [(pc c (hM c hc)).2] at h₄
    rw [h₃, h₄] at h₁ h₂
    exact ⟨c, hc, hce, h₁, h₂⟩
  · intro h φ hφ hus
    -- all relevant endpoints lie in the interval of `e`
    have hrange : ∀ i ∈ places E' π M e,
        S.lo e n ≤ point S M n z e i ∧ point S M n z e i ≤ S.hi e n := by
      intro i hi
      have hlohi : S.lo e n ≤ S.hi e n := Nat.le_add_right _ _
      simp only [places, mem_filter, mem_range] at hi
      obtain ⟨hi, h | ⟨h, he⟩⟩ := hi
      · obtain rfl | rfl : i = 2 * M ∨ i = 2 * M + 1 := by omega
        · rw [p0]; exact ⟨le_rfl, hlohi⟩
        · rw [p1]; exact ⟨hlohi, le_rfl⟩
      · have h₁ := hz _ h he
        have h₂ := pc _ (hM _ h)
        obtain h₃ | h₃ : i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1 := by omega
        · rw [h₃, h₂.1]; omega
        · rw [h₃, h₂.2]; omega
    -- the values of `φ` are translated
    obtain ⟨d, hd⟩ : ∃ d, d = φ (S.lo e n) - (n ^ 2 + 1) := ⟨_, rfl⟩
    have hnn : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
    have hval : ∀ i ∈ places E' π M e, φ (S.lo e n) ≤ φ (point S M n z e i) ∧
        φ (point S M n z e i) ≤ φ (S.lo e n) + n := fun i hi =>
      ⟨hφ (hrange i hi).1, (hφ (hrange i hi).2).trans (hus.trans (Nat.add_le_add_left hW _))⟩
    let y : List ℕ := (List.range (2 * M + 2)).map fun i =>
      if i ∈ places E' π M e then φ (point S M n z e i) - d else 0
    have hy : ∀ i ∈ places E' π M e, y.getD i 0 = φ (point S M n z e i) - d := by
      intro i hi
      have : i < 2 * M + 2 := mem_range.1 (mem_filter.1 hi).1
      simp [y, List.getD, this, hi]
    have hyt : y ∈ tuples (2 * n ^ 2 + 2) (2 * M + 2) := by
      refine mem_tuples.2 ⟨by simp [y], fun a ha => ?_⟩
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      split_ifs with hi
      · have := hval i hi
        omega
      · omega
    obtain ⟨c, hc, hce, h₁, h₂⟩ := h y hyt
      (fun i hi j hj hij => by
        rw [hy i hi, hy j hj]
        exact Nat.sub_le_sub_right (hφ hij) d)
      (by
        rw [hy _ m0, hy _ m1, p0, p1]
        omega)
    have h₃ := hval _ (mc c hc hce).1
    have h₄ := hval _ (mc c hc hce).2
    have h₅ := hv c hc
    rw [hy _ (mc c hc hce).1, hy _ (mc c hc hce).2, (pc c (hM c hc)).1, (pc c (hM c hc)).2]
      at h₁ h₂
    rw [(pc c (hM c hc)).1] at h₃
    rw [(pc c (hM c hc)).2] at h₄
    exact ⟨c, hc, hce, by omega, by omega⟩

/-- The value of an internal function at entries of an internal tuple is internal. -/
theorem intFun_val (hσ : IntFun fun n (l : List ℕ) => σ n (l.getD 0 0) fun i => l.getD (i + 1) 0)
    {l : ℕ → X → List ℕ} (hl : IntFun l) (c : ℕ) (f : Fin m → ℕ) :
    IntFun fun n x => σ n (fs (l n x) c) fun i => fs (l n x) (f i) := by
  let g : Fin (m + 1) → ℕ := Fin.cons c f
  refine (hσ.comp (IntFun.ofFn (a := fun i n x => (l n x).getD (g i) 0)
    fun i => hl.getD (intFun_const _))).congr (Eventually.of_forall fun n x => ?_)
  congr 1
  · simp [List.getD, g]
  · funext i
    simp [List.getD, g]

theorem internal_splitB (hS : IsInternal S) {e : ℕ} (he : e ∈ S.E)
    (hσ : IntFun fun n (l : List ℕ) => σ n (l.getD 0 0) fun i => l.getD (i + 1) 0) (M : ℕ)
    (f : Fin m → ℕ) :
    Internal fun n (p : List ℕ × List ℕ) => SplitB S E' π σ M n p.1 e f (fs p.2) := by
  have hz : IntFun fun _ (q : (List ℕ × List ℕ) × List ℕ) => q.1.1 :=
    intFun_of_computable (by comput)
  have hx : IntFun fun _ (q : (List ℕ × List ℕ) × List ℕ) => q.1.2 :=
    intFun_of_computable (by comput)
  have hy : IntFun fun _ (q : (List ℕ × List ℕ) × List ℕ) => q.2 :=
    intFun_of_computable (by comput)
  have hy' : ∀ i, IntFun fun _ (q : (List ℕ × List ℕ) × List ℕ) => q.2.getD i 0 :=
    fun i => hy.getD (intFun_const i)
  have hp : ∀ i, IntFun fun n (q : (List ℕ × List ℕ) × List ℕ) => point S M n q.1.1 e i := by
    intro i
    unfold point
    split_ifs
    exacts [(hS.lo e he).intFun, (hS.hi he).intFun, hz.zlo _, (hz.zlo _).add (hz.zlen _)]
  refine Internal.forall_mem (R := fun n (p : List ℕ × List ℕ) (y : List ℕ) => _ → _ → _) ?_
    ((((intFun_const 2).mul (intFun_index.pow (intFun_const 2))).add (intFun_const 2)).tuples
      (intFun_const (2 * M + 2)))
  refine Internal.imp (Internal.forall_finset _ fun i _ => Internal.forall_finset _ fun j _ =>
    ((hp i).le (hp j)).imp ((hy' i).le (hy' j))) ?_
  refine ((hy' _).le ((hy' _).add (hS.W e he).intFun)).imp ?_
  refine Internal.exists_finset E' fun c _ => (internal_const _).and ?_
  have hval := intFun_val hσ hx c f
  exact ((hy' _).le ((hy' _).add (hz.zwid c))).and (((hy' _).le hval).and (hval.lt (hy' _))).not

end Splitting

end P0092.Main
