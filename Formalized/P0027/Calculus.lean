module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Order.Lattice.Nat

/-!
# P0027: relations and functions that belong to a family of sets

The proof of Shelah's theorem constructs names and tree maps from other ones, and one has to know
that they belong to the given arithmetically closed family. This file contains a small calculus for
this purpose. It avoids formulas. Instead of them it uses four closure properties.

* `P0027.PrimrecClosed R`: the family `R` of sets of natural numbers contains all primitive
  recursive sets, and it is closed under complements, under intersections of two sets, and under the
  operations `A ↦ V[A] = {n | V n v for some v ∈ A}` for primitive recursive relations `V`. We show
  in `Formalized.P0027.Definable` that `R` has these properties if and only if it is arithmetically
  closed.
* `P0027.In R P`: the relation `P` *belongs to* `R`. Here `P` is a property of the elements of a
  type with a primitive recursive coding by natural numbers, for example `ℕ × ℕ` or `List ℕ`, and
  the condition is that the set of all codes of elements with this property belongs to `R`.
* `P0027.InF R f`: the function `f` belongs to `R`, that is, its graph belongs to `R`.
* `P0027.InS R F`: the sequence `F` of sets of natural numbers belongs to `R`, that is, the relation
  `v ∈ F m` belongs to `R`.

The relations that belong to `R` are closed under the logical operations, under both quantifiers,
and under substitution of functions that belong to `R` (`P0027.In.and`, `P0027.In.not`,
`P0027.In.ex`, `P0027.In.compF` and so on). The functions that belong to `R` are closed under
composition (`P0027.InF.comp`), under the search for the least number with a property
(`P0027.InF.least`), and under recursion (`P0027.InF.recursion`). In the recursion, the value at `m`
may depend on the list of all earlier values.

The tactic `belongs` applies these rules. It proves that a relation or a function belongs to `R` if
it is given by an explicit expression.
-/

@[expose] public section

open Set Encodable

namespace P0027

/-- The family `R` of sets of natural numbers contains the primitive recursive sets, and it is
closed under complements, under intersections of two sets, and under the operations
`A ↦ {n | ∃ v ∈ A, V n v}` for primitive recursive relations `V`. This means that `R` is
arithmetically closed, see `P0027.arithClosed_iff_primrecClosed`. -/
class PrimrecClosed (R : Set (Set ℕ)) : Prop where
  prim : ∀ A : Set ℕ, PrimrecPred (fun n => n ∈ A) → A ∈ R
  compl : ∀ A ∈ R, Aᶜ ∈ R
  inter : ∀ A ∈ R, ∀ B ∈ R, A ∩ B ∈ R
  image : ∀ V : ℕ → ℕ → Prop, PrimrecRel V → ∀ A ∈ R, {n | ∃ v ∈ A, V n v} ∈ R

/-- The relation `P` *belongs to* the family `R`: the set of the codes of all `a` with the property
`P` is a member of `R`. -/
def In (R : Set (Set ℕ)) {α : Type*} [Primcodable α] (P : α → Prop) : Prop :=
  {n : ℕ | ∃ a : α, decode n = some a ∧ P a} ∈ R

/-- The function `f` *belongs to* the family `R`: its graph belongs to `R`. -/
def InF (R : Set (Set ℕ)) {α β : Type*} [Primcodable α] [Primcodable β] (f : α → β) : Prop :=
  In R fun p : α × β => f p.1 = p.2

/-- The sequence `F` of sets of natural numbers *belongs to* the family `R`: the relation `v ∈ F m`
belongs to `R`. -/
def InS (R : Set (Set ℕ)) (F : ℕ → Set ℕ) : Prop := In R fun p : ℕ × ℕ => p.2 ∈ F p.1

section

variable {R : Set (Set ℕ)} {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem In.congr {P Q : α → Prop} (hP : In R P) (h : ∀ a, Q a ↔ P a) : In R Q := by
  rwa [show Q = P from funext fun a => propext (h a)]

/-- For sets of natural numbers, "belongs to" has its usual meaning. -/
theorem in_mem {A : Set ℕ} : (In R fun n : ℕ => n ∈ A) ↔ A ∈ R := by
  have : {n : ℕ | ∃ a : ℕ, decode n = some a ∧ a ∈ A} = A := by
    ext n; simp
  unfold In; rw [this]

variable [PrimrecClosed R]

/-! ### Relations -/

/-- Primitive recursive relations belong to `R`. -/
theorem In.prim {P : α → Prop} (hP : PrimrecPred P) : In R P := by
  classical
  refine PrimrecClosed.prim _ ?_
  have h : PrimrecPred fun n : ℕ =>
      ((decode n : Option α).map fun a => decide (P a)).getD false = true :=
    Primrec.eq.comp (Primrec.option_getD.comp
      (Primrec.option_map Primrec.decode (hP.decide.comp Primrec.snd).to₂) (Primrec.const false))
      (Primrec.const true)
  refine h.of_eq fun n => ?_
  cases h : (decode n : Option α) <;> simp [h]

/-- Substitution of a primitive recursive function. -/
theorem In.comp {P : β → Prop} (hP : In R P) {f : α → β} (hf : Primrec f) :
    In R fun a => P (f a) := by
  have hV : PrimrecRel fun n v : ℕ =>
      (decode n : Option α).map (fun a => encode (f a)) = some v :=
    Primrec.eq.comp (Primrec.option_map (Primrec.decode.comp Primrec.fst)
      ((Primrec.encode.comp (hf.comp Primrec.snd)).to₂)) (Primrec.option_some.comp Primrec.snd)
  have := PrimrecClosed.image _ hV _ hP
  refine (congrArg (· ∈ R) (Set.ext fun n => ?_)).mpr this
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨encode (f a), ⟨f a, encodek _, h⟩, by simp [ha]⟩
  · rintro ⟨v, ⟨b, hb, h⟩, hv⟩
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hv
    rw [encodek] at hb
    refine ⟨a, ha, ?_⟩
    show P (f a)
    rwa [Option.some.inj hb]

theorem In.and {P Q : α → Prop} (hP : In R P) (hQ : In R Q) : In R fun a => P a ∧ Q a := by
  have := PrimrecClosed.inter _ hP _ hQ
  refine (congrArg (· ∈ R) (Set.ext fun n => ?_)).mpr this
  constructor
  · rintro ⟨a, ha, h1, h2⟩
    exact ⟨⟨a, ha, h1⟩, ⟨a, ha, h2⟩⟩
  · rintro ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩
    rw [ha] at hb
    exact ⟨a, ha, h1, by rwa [Option.some.inj hb]⟩

theorem In.not {P : α → Prop} (hP : In R P) : In R fun a => ¬ P a := by
  have h1 : In R fun _ : α => True := In.prim
    (Primrec.eq.comp (Primrec.const 0) (Primrec.const 0) |>.of_eq fun _ => by simp)
  have := PrimrecClosed.inter _ h1 _ (PrimrecClosed.compl _ hP)
  refine (congrArg (· ∈ R) (Set.ext fun n => ?_)).mpr this
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨⟨a, ha, trivial⟩, ?_⟩
    rintro ⟨b, hb, h'⟩
    rw [ha] at hb
    exact h (by rwa [Option.some.inj hb])
  · rintro ⟨⟨a, ha, -⟩, h⟩
    exact ⟨a, ha, fun h' => h ⟨a, ha, h'⟩⟩

/-- Existential quantification over all elements of a type with a primitive recursive coding. -/
theorem In.ex {P : α → β → Prop} (hP : In R fun p : α × β => P p.1 p.2) :
    In R fun a => ∃ b, P a b := by
  have hV : PrimrecRel fun n v : ℕ =>
      (decode v : Option (α × β)).map Prod.fst = (decode n : Option α) :=
    Primrec.eq.comp (Primrec.option_map (Primrec.decode.comp Primrec.snd)
      (Primrec.fst.comp Primrec.snd).to₂) (Primrec.decode.comp Primrec.fst)
  have := PrimrecClosed.image _ hV _ hP
  refine (congrArg (· ∈ R) (Set.ext fun n => ?_)).mpr this
  constructor
  · rintro ⟨a, ha, b, h⟩
    refine ⟨encode (a, b), ⟨(a, b), encodek _, h⟩, ?_⟩
    rw [encodek, ha]; rfl
  · rintro ⟨v, ⟨⟨a, b⟩, hb, h⟩, hv⟩
    rw [hb] at hv
    exact ⟨a, hv.symm, b, h⟩

theorem In.or {P Q : α → Prop} (hP : In R P) (hQ : In R Q) : In R fun a => P a ∨ Q a :=
  (hP.not.and hQ.not).not.congr fun a => by tauto

theorem In.imp {P Q : α → Prop} (hP : In R P) (hQ : In R Q) : In R fun a => P a → Q a :=
  (hP.and hQ.not).not.congr fun a => by tauto

theorem In.iff {P Q : α → Prop} (hP : In R P) (hQ : In R Q) : In R fun a => (P a ↔ Q a) :=
  ((hP.imp hQ).and (hQ.imp hP)).congr fun _ => iff_iff_implies_and_implies

theorem In.all {P : α → β → Prop} (hP : In R fun p : α × β => P p.1 p.2) :
    In R fun a => ∀ b, P a b :=
  (In.ex (P := fun a b => ¬ P a b) hP.not).not.congr fun a => by simp

/-! ### Functions -/

/-- Primitive recursive functions belong to `R`. -/
theorem InF.prim {f : α → β} (hf : Primrec f) : InF R f :=
  In.prim (Primrec.eq.comp (hf.comp Primrec.fst) Primrec.snd)

/-- Substitution of a function that belongs to `R`. -/
theorem In.compF {P : β → Prop} (hP : In R P) {f : α → β} (hf : InF R f) :
    In R fun a => P (f a) :=
  (In.ex (P := fun a b => f a = b ∧ P b) (In.and hf (hP.comp Primrec.snd))).congr
    fun a => by simp

theorem InF.pair {f : α → β} {g : α → γ} (hf : InF R f) (hg : InF R g) :
    InF R fun a => (f a, g a) :=
  (In.and (In.comp hf (f := fun p : α × (β × γ) => (p.1, p.2.1))
      (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
    (In.comp hg (f := fun p : α × (β × γ) => (p.1, p.2.2))
      (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)))).congr fun p => by
        simp [Prod.ext_iff]

/-- The composition of two functions that belong to `R` belongs to `R`. -/
theorem InF.comp {g : β → γ} (hg : InF R g) {f : α → β} (hf : InF R f) :
    InF R fun a => g (f a) := by
  have h1 : InF R fun p : α × γ => (f p.1, p.2) :=
    InF.pair (f := fun p : α × γ => f p.1)
      (In.comp hf (f := fun p : (α × γ) × β => (p.1.1, p.2))
        ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)) (InF.prim Primrec.snd)
  exact In.compF (P := fun q : β × γ => g q.1 = q.2) hg h1

/-- The function that gives the least number with a property belongs to `R` if the property does. If
there is no such number, then the value is `0`. -/
theorem InF.least {C : α → ℕ → Prop} (hC : In R fun p : α × ℕ => C p.1 p.2) :
    InF R fun a => sInf {y | C a y} := by
  have h1 : In R fun p : α × ℕ =>
      (C p.1 p.2 ∧ ∀ y, y < p.2 → ¬ C p.1 y) ∨ ((∀ y, ¬ C p.1 y) ∧ p.2 = 0) := by
    refine In.or (In.and hC (In.all (In.imp (In.prim ?_) (In.not ?_))))
      (In.and (In.all (In.not ?_)) (In.prim ?_))
    · exact Primrec.nat_lt.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
    · exact In.comp hC (f := fun q : (α × ℕ) × ℕ => (q.1.1, q.2))
        ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
    · exact In.comp hC (f := fun q : (α × ℕ) × ℕ => (q.1.1, q.2))
        ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
    · exact Primrec.eq.comp Primrec.snd (Primrec.const 0)
  refine h1.congr fun ⟨a, y⟩ => ?_
  constructor
  · rintro h
    rcases eq_empty_or_nonempty {y | C a y} with he | hne
    · right
      refine ⟨fun z hz => ?_, ?_⟩
      · exact (he ▸ (show z ∈ {y | C a y} from hz) : z ∈ (∅ : Set ℕ))
      · simp only at h ⊢; rw [← h, he]; simp
    · left
      simp only at h ⊢
      exact ⟨h ▸ Nat.sInf_mem hne,
        fun z hz hc => absurd (Nat.sInf_le (s := {y | C a y}) hc) (by omega)⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine le_antisymm (Nat.sInf_le h1) ?_
      by_contra! h
      exact h2 _ h (Nat.sInf_mem (s := {y | C a y}) ⟨y, h1⟩)
    · have he : {y | C a y} = ∅ := eq_empty_of_forall_notMem h1
      simp only at h2 ⊢; rw [he, h2]; simp

/-- A function `h : ℕ → ℕ` belongs to `R` if and only if the set of the codes of all pairs
`(n, h n)` is a member of `R`. -/
theorem inF_iff_graph_mem {h : ℕ → ℕ} : InF R h ↔ (range fun n => Nat.pair n (h n)) ∈ R := by
  constructor
  · intro hh
    refine in_mem.1 ((In.comp hh (f := Nat.unpair) Primrec.unpair).congr fun n => ?_)
    constructor
    · rintro ⟨m, rfl⟩
      simp
    · intro hn
      exact ⟨n.unpair.1, by simp only at hn ⊢; rw [hn, Nat.pair_unpair]⟩
  · intro hh
    refine (In.comp (in_mem.2 hh) (f := fun p : ℕ × ℕ => Nat.pair p.1 p.2)
      (Primrec₂.natPair.comp Primrec.fst Primrec.snd)).congr fun p => ?_
    constructor
    · intro hp
      exact ⟨p.1, by simp only at hp ⊢; rw [hp]⟩
    · rintro ⟨n, hn⟩
      obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 hn
      rw [← h1, h2]

end

/-! ### Recursion -/

/-- Recursion on the list of all earlier values: `hist g m` is the list `[f 0, …, f (m - 1)]`, where
`f` is the function with `f m = g [f 0, …, f (m - 1)]` for all `m`. -/
def hist (g : List ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | m + 1 => hist g m ++ [g (hist g m)]

theorem hist_length (g : List ℕ → ℕ) (m : ℕ) : (hist g m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [hist, ih]

theorem hist_getD (g : List ℕ → ℕ) {m i : ℕ} (h : i < m) :
    (hist g m).getD i 0 = g (hist g i) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h1 | rfl
    · rw [← ih h1]
      simp [hist, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (show i < (hist g m).length by rwa [hist_length])]
    · simp [hist, List.getD_eq_getElem?_getD, hist_length]

variable {R : Set (Set ℕ)} [PrimrecClosed R] {α : Type*} [Primcodable α]

/-- The lists of the values of a function that is defined by recursion belong to `R`. The function
`g` may depend on a parameter `a`. The proof says that a list `s` is `hist g m` if it has the length
`m`, and if every entry of `s` is the value of `g` at the list of the entries before it. -/
theorem InF.hist {g : α → List ℕ → ℕ} (hg : InF R fun p : α × List ℕ => g p.1 p.2) :
    InF R fun p : α × ℕ => P0027.hist (g p.1) p.2 := by
  have h1 : In R fun p : (α × ℕ) × List ℕ => p.2.length = p.1.2 ∧
      ∀ q : List ℕ × ℕ × List ℕ, q.1 ++ q.2.1 :: q.2.2 = p.2 → g p.1.1 q.1 = q.2.1 := by
    refine In.and (In.prim ?_) (In.all (In.imp (In.prim ?_) ?_))
    · exact Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)
    · exact Primrec.eq.comp (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))) (Primrec.snd.comp Primrec.fst)
    · exact In.comp hg (f := fun q : ((α × ℕ) × List ℕ) × (List ℕ × ℕ × List ℕ) =>
          ((q.1.1.1, q.2.1), q.2.2.1))
        (((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
          (Primrec.fst.comp Primrec.snd)).pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  refine h1.congr ?_
  rintro ⟨⟨a, m⟩, s⟩
  simp only
  generalize g a = g
  induction m generalizing s with
  | zero =>
    simp only [P0027.hist]
    constructor
    · rintro rfl
      exact ⟨rfl, fun q hq => by simp at hq⟩
    · rintro ⟨h, -⟩
      exact (List.length_eq_zero_iff.1 h).symm
  | succ m ih =>
    constructor
    · rintro rfl
      refine ⟨hist_length g _, ?_⟩
      rintro ⟨t, y, u⟩ hq
      simp only [P0027.hist] at hq
      rcases List.eq_nil_or_concat u with rfl | ⟨u', z, rfl⟩
      · obtain ⟨h1, h2⟩ := List.append_inj' hq rfl
        simp only [List.cons.injEq, and_true] at h2
        simp only [h1, h2]
      · have hq' : (t ++ y :: u') ++ [z] = P0027.hist g m ++ [g (P0027.hist g m)] := by
          simpa using hq
        obtain ⟨h1, -⟩ := List.append_inj' hq' rfl
        exact ((ih (P0027.hist g m)).1 rfl).2 (t, y, u') h1
    · rintro ⟨hl, h⟩
      rcases List.eq_nil_or_concat s with rfl | ⟨s', z, rfl⟩
      · simp at hl
      · have hs' : P0027.hist g m = s' := by
          refine (ih s').2 ⟨by simpa using hl, fun ⟨t, y, u⟩ hq => ?_⟩
          exact h (t, y, u ++ [z]) (by simp only [← hq]; simp)
        have := h (s', z, []) (by simp)
        simp only [P0027.hist, hs']
        simp only at this
        rw [this]; simp

/-- **Recursion with a parameter.** If `g` belongs to `R`, then so does the function `f` with
`f a m = g a [f a 0, …, f a (m - 1)]`. -/
theorem InF.recursion_param {g : α → List ℕ → ℕ} (hg : InF R fun p : α × List ℕ => g p.1 p.2) :
    InF R fun p : α × ℕ => g p.1 (P0027.hist (g p.1) p.2) :=
  InF.comp hg (f := fun p : α × ℕ => (p.1, P0027.hist (g p.1) p.2))
    (InF.pair (InF.prim Primrec.fst) (InF.hist hg))

/-- **Recursion.** If `g` belongs to `R`, then so does the function `f` with
`f m = g [f 0, …, f (m - 1)]`. -/
theorem InF.recursion {g : List ℕ → ℕ} (hg : InF R g) : InF R fun m => g (P0027.hist g m) :=
  InF.comp (InF.recursion_param (α := Unit) (g := fun _ => g)
    (InF.comp hg (InF.prim Primrec.snd))) (f := fun m : ℕ => ((), m))
    (InF.prim ((Primrec.const ()).pair Primrec.id))

/-! ### A tactic -/

theorem primrec_id {α : Type*} [Primcodable α] : Primrec fun a : α => a := Primrec.id

theorem primrec_pow : Primrec₂ fun n j : ℕ => n ^ j := Primrec₂.unpaired'.1 Nat.Primrec.pow

section

variable {β γ : Type*} [Primcodable β] [Primcodable γ]

/-- Substitution of two functions that belong to `R`. -/
theorem In.comp₂ {P : β → γ → Prop} (hP : In R fun p : β × γ => P p.1 p.2) {f : α → β} {g : α → γ}
    (hf : InF R f) (hg : InF R g) : In R fun a => P (f a) (g a) :=
  In.compF hP (InF.pair hf hg)

theorem InF.comp₂ {δ : Type*} [Primcodable δ] {h : β → γ → δ}
    (hh : InF R fun p : β × γ => h p.1 p.2) {f : α → β} {g : α → γ} (hf : InF R f)
    (hg : InF R g) : InF R fun a => h (f a) (g a) :=
  InF.comp hh (InF.pair hf hg)

theorem in_eq {f g : α → β} (hf : InF R f) (hg : InF R g) : In R fun a => f a = g a :=
  In.comp₂ (P := fun p q : β => p = q) (In.prim Primrec.eq) hf hg

theorem in_lt {f g : α → ℕ} (hf : InF R f) (hg : InF R g) : In R fun a => f a < g a :=
  In.comp₂ (P := fun p q : ℕ => p < q) (In.prim Primrec.nat_lt) hf hg

theorem in_le {f g : α → ℕ} (hf : InF R f) (hg : InF R g) : In R fun a => f a ≤ g a :=
  In.comp₂ (P := fun p q : ℕ => p ≤ q) (In.prim Primrec.nat_le) hf hg

theorem inF_add {f g : α → ℕ} (hf : InF R f) (hg : InF R g) : InF R fun a => f a + g a :=
  InF.comp₂ (h := fun p q : ℕ => p + q) (InF.prim Primrec.nat_add) hf hg

theorem inF_mul {f g : α → ℕ} (hf : InF R f) (hg : InF R g) : InF R fun a => f a * g a :=
  InF.comp₂ (h := fun p q : ℕ => p * q) (InF.prim Primrec.nat_mul) hf hg

theorem inF_pow {f g : α → ℕ} (hf : InF R f) (hg : InF R g) : InF R fun a => f a ^ g a :=
  InF.comp₂ (h := fun p q : ℕ => p ^ q) (InF.prim primrec_pow) hf hg

/-- Membership in a member of `R`. -/
theorem in_set {A : Set ℕ} (hA : A ∈ R) {f : α → ℕ} (hf : InF R f) : In R fun a => f a ∈ A :=
  In.compF (P := fun n => n ∈ A) (in_mem.2 hA) hf

/-- Membership in the sets of a sequence that belongs to `R`. -/
theorem in_seq {F : ℕ → Set ℕ} (hF : InS R F) {f g : α → ℕ} (hf : InF R f) (hg : InF R g) :
    In R fun a => g a ∈ F (f a) :=
  In.compF (P := fun p : ℕ × ℕ => p.2 ∈ F p.1) hF (InF.pair hf hg)

end

theorem primrecRel_mem_list : PrimrecRel fun (v : ℕ) (l : List ℕ) => v ∈ l :=
  ((PrimrecRel.exists_mem_list (Primrec.eq (α := ℕ))).comp Primrec.snd Primrec.fst).of_eq
    fun p => by simp

/-- The tactic `prim` proves that a function or a relation is primitive recursive if it is composed
of constants, the projections of pairs, arithmetical operations, the relations `=`, `<`, `≤`, and
simple operations on lists. Other files add more functions to this list. -/
syntax "prim" : tactic

macro_rules
  | `(tactic| prim) => `(tactic| with_reducible first
    | exact primrec_id
    | exact Primrec.const _
    | exact Primrec.fst
    | exact Primrec.snd
    | (refine Primrec.eq.comp ?_ ?_ <;> prim)
    | (refine Primrec.nat_lt.comp ?_ ?_ <;> prim)
    | (refine Primrec.nat_le.comp ?_ ?_ <;> prim)
    | (refine primrecRel_mem_list.comp ?_ ?_ <;> prim)
    | (refine Primrec.fst.comp ?_; prim)
    | (refine Primrec.snd.comp ?_; prim)
    | (refine Primrec.pair ?_ ?_ <;> prim)
    | (refine Primrec.succ.comp ?_; prim)
    | (refine Primrec.nat_add.comp ?_ ?_ <;> prim)
    | (refine Primrec.nat_mul.comp ?_ ?_ <;> prim)
    | (refine primrec_pow.comp ?_ ?_ <;> prim)
    | (refine Primrec.list_length.comp ?_; prim)
    | (refine Primrec.list_concat.comp ?_ ?_ <;> prim)
    | (refine (Primrec.list_getD 0).comp ?_ ?_ <;> prim))

/-- One step of the tactic `belongs`. Other files add more steps. -/
syntax "belongs_step" : tactic

macro_rules
  | `(tactic| belongs_step) => `(tactic| first
    | with_reducible assumption
    | exact In.prim (by prim)
    | exact InF.prim (by prim)
    | with_reducible refine In.and ?_ ?_
    | with_reducible refine In.or ?_ ?_
    | with_reducible refine In.iff ?_ ?_
    | with_reducible refine In.not ?_
    | with_reducible refine In.ex ?_
    | with_reducible refine In.imp ?_ ?_
    | with_reducible refine In.all ?_
    | with_reducible refine in_eq ?_ ?_
    | with_reducible refine in_lt ?_ ?_
    | with_reducible refine in_le ?_ ?_
    | with_reducible refine inF_add ?_ ?_
    | with_reducible refine inF_mul ?_ ?_
    | with_reducible refine inF_pow ?_ ?_
    | (with_reducible refine in_set ?_ ?_; with_reducible assumption)
    | (with_reducible refine in_seq ?_ ?_ ?_; with_reducible assumption)
    | (with_reducible refine In.comp₂ ?_ ?_ ?_; with_reducible assumption)
    | (with_reducible refine InF.comp ?_ ?_; with_reducible assumption)
    | (with_reducible refine InF.comp₂ ?_ ?_ ?_; with_reducible assumption))

/-- The tactic `belongs` proves that a relation or a function belongs to the family `R`. The
relation may be composed, by connectives and quantifiers, of equations and inequalities between
functions, of members of `R`, and of relations and sequences of sets for which a hypothesis of the
context says that they belong to `R`. The functions may be composed of `+`, `*`, `^`, of other
primitive recursive functions (see the tactic `prim`), and of functions for which there is such a
hypothesis. -/
macro "belongs" : tactic => `(tactic| repeat' belongs_step)

example {A : Set ℕ} (hA : A ∈ R) {f : ℕ → ℕ} (hf : InF R f) : In R fun p : ℕ × List ℕ =>
    ∀ i, i < p.2.length → ∃ n, f (p.2.getD i 0 + n) ∈ A ∧ p.1 ≤ f n := by
  belongs

end P0027
