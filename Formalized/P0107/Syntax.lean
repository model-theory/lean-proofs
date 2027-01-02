module

public import Formalized.Vendor.VaughtTransfer.DiagramTypes

/-! Universally closed schemas and totality axioms have local subformulas. -/

@[expose] public section

set_option maxHeartbeats 2000000

open Transfer Transfer.Normal
namespace P0107.Syntax

variable {R : ℕ → Type} {n : ℕ}

/-- An assertion about a relation table and a tuple. -/
abbrev Pred (R : ℕ → Type) (n : ℕ) := Table R ℕ → (Fin n → ℕ) → Prop

/-- The two tables coincide on the substructure induced by the tuple. -/
def OnTuple (M N : Table R ℕ) {m : ℕ} (x : Fin m → ℕ) : Prop :=
  ∀ k (r : R k) (v : Fin k → Fin m), M k r (x ∘ v) ↔ N k r (x ∘ v)

/-- All evaluations of a formula on the tuple agree between the tables. -/
def Local (M N : Table R ℕ) {m : ℕ} (x : Fin m → ℕ) (p : Formula R n) : Prop :=
  ∀ v : Fin n → Fin m, p.eval M (x ∘ v) ↔ p.eval N (x ∘ v)

/-- Locality holds for each subformula, including the formula itself. -/
def Stable (M N : Table R ℕ) {m : ℕ} (x : Fin m → ℕ) (p : Formula R n) : Prop :=
  ∀ k (q : Formula R k), (⟨k,q⟩ : Σ j, Formula R j) ∈ p.sub → Local M N x q

/-- The induced relation table determines every subformula on the tuple. -/
def Rigid (p : Formula R n) : Prop :=
  ∀ (M N : Table R ℕ) {m : ℕ} (x : Fin m → ℕ), OnTuple M N x → Stable M N x p

/-- The induced table determines subformulas whenever the formula holds globally. -/
def Good (p : Formula R n) : Prop :=
  ∀ (M N : Table R ℕ) {m : ℕ} (x : Fin m → ℕ), OnTuple M N x →
    (∀ v, p.eval M v) → (∀ v, p.eval N v) → Stable M N x p

/-- A predicate represented by a rigid infinitary formula. -/
def QF (P : Pred R n) : Prop :=
  ∃ p : Formula R n, Rigid p ∧ ∀ M v, p.eval M v ↔ P M v

/-- A predicate represented by a formula with the required locality on its models. -/
def Schema (P : Pred R n) : Prop :=
  ∃ p : Formula R n, Good p ∧ ∀ M v, p.eval M v ↔ P M v

variable {P Q : Pred R n}

theorem qf_eq (a b : Fin n) : QF (R := R) (fun _ v => v a = v b) := by
  refine ⟨.eq a b, ?_, fun _ _ => Iff.rfl⟩
  intro M N m x h k q hq
  obtain ⟨⟩ := (show (⟨k,q⟩ : Σ j, Formula R j) = ⟨n,.eq a b⟩ from hq)
  exact fun _ => Iff.rfl

theorem qf_rel {k : ℕ} (r : R k) (a : Fin k → Fin n) :
    QF (fun M v => M k r (v ∘ a)) := by
  refine ⟨.rel r a, ?_, fun _ _ => Iff.rfl⟩
  intro M N m x h k' q hq
  obtain ⟨⟩ := (show (⟨k',q⟩ : Σ j, Formula R j) = ⟨n,.rel r a⟩ from hq)
  exact fun v => h _ r (v ∘ a)

private theorem Stable.neg {M N : Table R ℕ} {m : ℕ} {x : Fin m → ℕ} {p : Formula R n}
    (h : Stable M N x p) : Stable M N x (.neg p) := by
  intro k q hq
  rw [Formula.sub, Set.mem_insert_iff] at hq
  rcases hq with hq | hq
  · cases hq
    exact fun v => not_congr (h n p p.self_mem v)
  · exact h _ _ hq

private theorem Stable.conj {M N : Table R ℕ} {m : ℕ} {x : Fin m → ℕ}
    {p : ℕ → Formula R n} (h : ∀ i, Stable M N x (p i)) : Stable M N x (.conj p) := by
  intro k q hq
  rw [Formula.sub, Set.mem_insert_iff] at hq
  rcases hq with hq | hq
  · cases hq
    exact fun v => forall_congr' fun i => h i n (p i) (p i).self_mem v
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hq
    exact h i _ _ hi

private theorem Stable.ex {M N : Table R ℕ} {m : ℕ} {x : Fin m → ℕ}
    {p : Formula R (n+1)} (h : Stable M N x p)
    (he : Local M N x (.ex p)) : Stable M N x (.ex p) := by
  intro k q hq
  rw [Formula.sub, Set.mem_insert_iff] at hq
  rcases hq with hq | hq
  · cases hq
    exact he
  · exact h _ _ hq

theorem QF.neg (h : QF P) : QF (fun M v => ¬ P M v) := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨.neg p, fun M N _ x hx => (hp M N x hx).neg, fun M v => not_congr (he M v)⟩

theorem qf_conj {A : ℕ → Pred R n} (h : ∀ i, QF (A i)) :
    QF (fun M v => ∀ i, A i M v) := by
  choose p hp he using h
  exact ⟨.conj p, fun M N _ x hx => Stable.conj (fun i => hp i M N x hx),
    fun M v => forall_congr' fun i => he i M v⟩

theorem QF.and (h : QF P) (h' : QF Q) : QF (fun M v => P M v ∧ Q M v) := by
  let A : ℕ → Pred R n := fun i => if i = 0 then P else Q
  have ha (i) : QF (A i) := by unfold A; split <;> assumption
  obtain ⟨p,hp,he⟩ := qf_conj ha
  refine ⟨p,hp,fun M v => (he M v).trans ?_⟩
  constructor
  · intro h
    exact ⟨by simpa [A] using h 0,by simpa [A] using h 1⟩
  · intro h i
    unfold A
    split
    · exact h.1
    · exact h.2

theorem QF.imp (h : QF P) (h' : QF Q) : QF (fun M v => P M v → Q M v) := by
  simpa only [not_and, not_not] using (h.and h'.neg).neg

theorem QF.iff (h : QF P) (h' : QF Q) : QF (fun M v => P M v ↔ Q M v) := by
  simpa only [iff_def] using (h.imp h').and (h'.imp h)

theorem qf_some {A : ℕ → Pred R n} (h : ∀ i, QF (A i)) :
    QF (fun M v => ∃ i, A i M v) := by
  simpa only [← not_exists,not_not] using (qf_conj (A := fun i M v => ¬ A i M v)
    (fun i => (h i).neg)).neg

theorem QF.toSchema (h : QF P) : Schema P := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p,fun M N _ x hx _ _ => hp M N x hx,he⟩

theorem schema_conj {A : ℕ → Pred R n} (h : ∀ i, Schema (A i)) :
    Schema (fun M v => ∀ i, A i M v) := by
  choose p hp he using h
  exact ⟨.conj p, fun M N _ x hx hm hn =>
    Stable.conj (fun i => hp i M N x hx (fun v => hm v i) (fun v => hn v i)),
    fun M v => forall_congr' fun i => he i M v⟩

theorem Schema.and (h : Schema P) (h' : Schema Q) :
    Schema (fun M v => P M v ∧ Q M v) := by
  let A : ℕ → Pred R n := fun i => if i = 0 then P else Q
  have ha (i) : Schema (A i) := by unfold A; split <;> assumption
  obtain ⟨p,hp,he⟩ := schema_conj ha
  refine ⟨p,hp,fun M v => (he M v).trans ?_⟩
  constructor
  · intro h
    exact ⟨by simpa [A] using h 0,by simpa [A] using h 1⟩
  · intro h i
    unfold A
    split
    · exact h.1
    · exact h.2

theorem QF.witness {A : Pred R (n+1)} (h : QF A) :
    Schema (fun M v => ∃ a, A M (Fin.cons a v)) := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨.ex p,fun M N _ x hx hm hn => (hp M N x hx).ex (fun v =>
    iff_of_true (hm _) (hn _)),fun M v => exists_congr fun a => he M (Fin.cons a v)⟩

theorem Schema.all {A : Pred R (n+1)} (h : Schema A) :
    Schema (fun M v => ∀ a, A M (Fin.cons a v)) := by
  obtain ⟨p,hp,he⟩ := h
  have eq (M : Table R ℕ) (v : Fin n → ℕ) :
      (Formula.neg (.ex (.neg p))).eval M v ↔ ∀ a, p.eval M (Fin.cons a v) := by
    simp only [Formula.eval,not_exists,not_not]
  refine ⟨.neg (.ex (.neg p)),?_,fun M v => (eq M v).trans
    (forall_congr' fun a => he M (Fin.cons a v))⟩
  intro M N m x hx hm hn
  have aux (M : Table R ℕ) (h : ∀ v, (Formula.neg (.ex (.neg p))).eval M v) :
      ∀ w, p.eval M w := by
    intro w
    simpa only [Fin.cons_self_tail] using (eq M (Fin.tail w)).mp (h _) (w 0)
  exact ((hp M N x hx (aux M hm) (aux N hn)).neg.ex
    (fun v => iff_of_false (hm _) (hn _))).neg

theorem schema_index {I : Type} [Countable I] [Nonempty I] {A : I → Pred R n}
    (h : ∀ i, Schema (A i)) : Schema (fun M v => ∀ i, A i M v) := by
  obtain ⟨f,hf⟩ := exists_surjective_nat I
  obtain ⟨p,hp,he⟩ := schema_conj (A := fun i => A (f i)) fun i => h (f i)
  exact ⟨p,hp,fun M v => (he M v).trans (hf.forall (p := fun i => A i M v)).symm⟩

theorem qf_or {I : Type} [Countable I] [Nonempty I] {A : I → Pred R n}
    (h : ∀ i, QF (A i)) : QF (fun M v => ∃ i, A i M v) := by
  obtain ⟨f,hf⟩ := exists_surjective_nat I
  obtain ⟨p,hp,he⟩ := qf_some (A := fun i => A (f i)) fun i => h (f i)
  exact ⟨p,hp,fun M v => (he M v).trans (hf.exists (p := fun i => A i M v)).symm⟩

theorem Schema.congr (h : Schema P) (e : ∀ M v, P M v ↔ Q M v) : Schema Q := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p,hp,fun M v => (he M v).trans (e M v)⟩

end P0107.Syntax
