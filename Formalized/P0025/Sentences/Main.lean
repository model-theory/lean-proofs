module

public import Formalized.P0025.Dichotomy.Main
public import Formalized.P0025.Sentences.Overspill
import Formalized.P0025.Cert

/-!
# P0025: one true `∀E₁` sentence gives initial segments that satisfy Peano arithmetic

By `P0025.exists_tab`, there is a table of every length `l` in `ℕ`, and by
`P0025.hasPASegment_of_tab`, a table of nonstandard length in a model of `PA⁻` gives a nonstandard
initial segment that satisfies Peano arithmetic. So we need tables of nonstandard length. The
condition that `a`, `b` are a table of length `l` is a bounded universal formula. We first replace
it by the existence of a certificate (`P0025.TabCert`). Then "there are a table of length `l` and a
certificate for it" is expressed by the solvability of an equation `Q(l, y) = 0`, and the overspill
of `Formalized.P0025.Sentences.Overspill` gives a solution for a nonstandard `l`.

* `P0025.tau` is the sentence, and `P0025.tau_mem` says that it belongs to `∀E₁(ℕ)`.
* `P0025.hasPASegment_of_tau`: every nonstandard model of `PA⁻` in which it is true has a
  nonstandard initial segment that satisfies Peano arithmetic.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u

namespace P0025

open Question

/-! ### From formulas to equations -/

/-- A bounded existential formula in the variables `k` and `v` is expressed in `ℕ` by the
solvability of an equation `Q(k, y) = 0`, where the values of the variables `v` are among the
numbers `y`. The solution is bounded by a term. -/
theorem exists_evalAt_of_fml {γ : Type} [Fintype γ] {φ : Fml (Option γ)} (hφ : φ.sg true) :
    ∃ (r : ℕ) (e : γ → Fin r) (Q : MvPolynomial (Option (Fin r)) ℤ) (t : Trm (Option γ)),
      (∀ k y, evalAt Q k y = 0 → φ.Holds (push k (y ∘ e))) ∧
      ∀ (k : ℕ) (v : γ → ℕ), φ.Holds (push k v) →
        ∃ y : Fin r → ℕ, y ∘ e = v ∧ evalAt Q k y = 0 ∧ ∀ j, y j ≤ t.val (push k v) := by
  obtain ⟨β, _, p, N, d, h₁, h₂⟩ := bdioph_of_fml hφ
  obtain ⟨P, hP⟩ := exists_mvPolynomial p
  obtain ⟨t, ht⟩ := exists_trm_polyBound (α := Option γ) (N + 1) (d + 1)
  let ε := Fintype.equivFin (γ ⊕ β)
  let σ : Option γ ⊕ β → Option (Fin (Fintype.card (γ ⊕ β))) :=
    Sum.elim (Option.map (ε ∘ Sum.inl)) (some ∘ ε ∘ Sum.inr)
  have key (k : ℕ) (y : Fin (Fintype.card (γ ⊕ β)) → ℕ) : evalAt (MvPolynomial.rename σ P) k y =
      p (Sum.elim (push k (y ∘ ε ∘ Sum.inl)) (y ∘ ε ∘ Sum.inr)) := by
    rw [evalAt, MvPolynomial.eval_rename, ← hP]
    refine congrArg (MvPolynomial.eval · P) (funext fun i => ?_)
    rcases i with (_ | i) | i <;> rfl
  refine ⟨_, ε ∘ Sum.inl, MvPolynomial.rename σ P, t, fun k y h => ?_, fun k v h => ?_⟩
  · rw [key] at h
    exact h₁ _ _ h
  · obtain ⟨w, hw, hw'⟩ := h₂ _ h
    have hy (x : γ ⊕ β) : (Sum.elim v w ∘ ε.symm) (ε x) = Sum.elim v w x := by simp
    refine ⟨Sum.elim v w ∘ ε.symm, funext fun i => hy (.inl i), ?_, fun j => ?_⟩
    · have h₀ : Sum.elim (push k ((Sum.elim v w ∘ ε.symm) ∘ ε ∘ Sum.inl))
          ((Sum.elim v w ∘ ε.symm) ∘ ε ∘ Sum.inr) = Sum.elim (push k v) w := by
        funext i
        rcases i with (_ | i) | i
        exacts [rfl, hy (.inl i), hy (.inr i)]
      rw [key, h₀]
      exact hw'
    · rw [ht]
      obtain ⟨x, rfl⟩ := ε.surjective j
      rw [hy]
      have h₀ := polyBound_mono (N := 1) (N' := N + 1) (d := 1) (d' := d + 1) (by omega) (by omega)
        (push k v)
      rcases x with i | i
      · exact (le_polyBound (push k v) (some i)).trans h₀
      · exact (hw i).trans (polyBound_mono (Nat.le_succ N) (Nat.le_succ d) _)

/-! ### Certificates for tables -/

/-- A bounded existential formula `C(l, a, b, z)` which says that some certificate below `z` shows
that `a`, `b` are a table of length `l`. -/
structure TabCert where
  /-- The formula. -/
  C : Fml (Fin 4)
  sg : C.sg true
  sound (l a b z : ℕ) : C.Holds ![l, a, b, z] → Tab l a b
  total (l : ℕ) : ∃ a b z, C.Holds ![l, a, b, z]

theorem nonempty_tabCert : Nonempty TabCert := by
  -- the variables are the number `k` of the triple, and `l`, `a`, `b`
  let V : Fml (Option (Fin 3)) := .and (.eq (.var none) (.add (.mul
      (.add (.var (some 0)) (.add (.mul (.add (.var (some 1)) (.var (some 2)))
        (.add (.var (some 1)) (.var (some 2)))) (.var (some 1))))
      (.add (.var (some 0)) (.add (.mul (.add (.var (some 1)) (.var (some 2)))
        (.add (.var (some 1)) (.var (some 2)))) (.var (some 1))))) (.var (some 0))))
    (.not (tabFml.map some))
  have hV (k l a b : ℕ) : V.Holds (push k ![l, a, b]) ↔ k = pr l (pr a b) ∧ ¬ Tab l a b :=
    and_congr Iff.rfl (not_congr ((tabFml.holds_map _ _).trans (holds_tabFml _)))
  obtain ⟨r, e, Q, t, h₁, h₂⟩ := exists_evalAt_of_fml (φ := V) (by
    simp [V, Fml.sg, Fml.sg_map, sg_tabFml])
  obtain ⟨Cert, s, hC, hC₁, hC₂⟩ := exists_noZeroCert Q
  obtain ⟨φ, hφ, hφ'⟩ := exists_fml_of_bdioph hC
  have hφ'' (x m k : ℕ) : φ.Holds ![x, m, k] ↔ Cert x m k := hφ' _
  -- the bound variables `m` and `k`
  let C : Fml (Fin 4) := .bex (.var 3) (.bex (.var (some 3)) (.and
    (.eq (.var none) (.add (.mul (.add (.var (some (some 0))) (.add (.mul
      (.add (.var (some (some 1))) (.var (some (some 2))))
      (.add (.var (some (some 1))) (.var (some (some 2))))) (.var (some (some 1)))))
      (.add (.var (some (some 0))) (.add (.mul
      (.add (.var (some (some 1))) (.var (some (some 2))))
      (.add (.var (some (some 1))) (.var (some (some 2))))) (.var (some (some 1))))))
      (.var (some (some 0)))))
    (.and (.le (t.map fun o => o.elim none ![some (some 0), some (some 1), some (some 2)])
      (.var (some none))) (φ.map ![some (some 3), some none, none]))))
  have hC' (l a b z : ℕ) : C.Holds ![l, a, b, z] ↔ ∃ m ≤ z, ∃ k ≤ z, k = pr l (pr a b) ∧
      t.val (push k ![l, a, b]) ≤ m ∧ Cert z m k := by
    refine exists_congr fun m => and_congr_right fun _ => exists_congr fun k =>
      and_congr_right fun _ => and_congr Iff.rfl (and_congr ?_ ?_)
    · simp only [Fml.Holds, Trm.val_map]
      refine iff_of_eq (congrArg (t.val · ≤ m) (funext fun o => ?_))
      cases o with
      | none => rfl
      | some i => fin_cases i <;> rfl
    · rw [Fml.holds_map, ← hφ'']
      refine iff_of_eq (congrArg φ.Holds (funext fun i => ?_))
      fin_cases i <;> rfl
  refine ⟨⟨C, by simp [C, Fml.sg, Fml.sg_map, hφ], fun l a b z h => ?_, fun l => ?_⟩⟩
  · obtain ⟨m, _, k, _, hk, hm, hcert⟩ := (hC' l a b z).1 h
    by_contra hT
    obtain ⟨y, _, hy, hy'⟩ := h₂ k ![l, a, b] ((hV k l a b).2 ⟨hk, hT⟩)
    exact hC₁ z m k hcert y (fun j => (hy' j).trans hm) hy
  · obtain ⟨a, b, _, hT⟩ := exists_tab l
    let k := pr l (pr a b)
    let m := t.val (push k ![l, a, b])
    refine ⟨a, b, m + k + tower s (m + k + s), (hC' _ _ _ _).2 ⟨m, by omega, k, by omega, rfl,
      le_rfl, hC₂ _ m k (by omega) fun y _ hy => ?_⟩⟩
    have h := h₁ k y hy
    have hv : y ∘ e = ![y (e 0), y (e 1), y (e 2)] := by funext i; fin_cases i <;> rfl
    rw [hv] at h
    obtain ⟨h₃, h₄⟩ := (hV _ _ _ _).1 h
    obtain ⟨h₅, h₆⟩ := pr_inj h₃
    obtain ⟨h₇, h₈⟩ := pr_inj h₆
    exact h₄ (h₅ ▸ h₇ ▸ h₈ ▸ hT)

/-! ### The sentence -/

/-- The formulas from which the sentence is built: a formula for certificates, an equation
`Q(l, y) = 0` that is solvable for every `l` and whose solutions contain a table of length `l` and a
certificate, and the formulas for the overspill. -/
structure TauData where
  /-- Certificates for tables. -/
  T : TabCert
  /-- The number of the unknowns. -/
  r : ℕ
  /-- The places of `a`, `b` and `z` among the unknowns. -/
  e : Fin 3 → Fin r
  /-- The equation. -/
  Q : MvPolynomial (Option (Fin r)) ℤ
  solvable (l : ℕ) : ∃ y : Fin r → ℕ, evalAt Q l y = 0
  sound (l : ℕ) (y : Fin r → ℕ) : evalAt Q l y = 0 → T.C.Holds ![l, y (e 0), y (e 1), y (e 2)]
  /-- The formulas for the overspill. -/
  D : Over.Data Q

theorem nonempty_tauData : Nonempty TauData := by
  obtain ⟨T⟩ := nonempty_tabCert
  let φ : Fml (Option (Fin 3)) := T.C.map ![none, some 0, some 1, some 2]
  have hφ (l : ℕ) (v : Fin 3 → ℕ) : φ.Holds (push l v) ↔ T.C.Holds ![l, v 0, v 1, v 2] := by
    rw [Fml.holds_map]
    refine iff_of_eq (congrArg T.C.Holds (funext fun i => ?_))
    fin_cases i <;> rfl
  obtain ⟨r, e, Q, t, h₁, h₂⟩ := exists_evalAt_of_fml (φ := φ) (by rw [Fml.sg_map]; exact T.sg)
  have hQ (l : ℕ) : ∃ y : Fin r → ℕ, evalAt Q l y = 0 := by
    obtain ⟨a, b, z, h⟩ := T.total l
    obtain ⟨y, _, hy, _⟩ := h₂ l ![a, b, z] ((hφ _ _).2 h)
    exact ⟨y, hy⟩
  exact ⟨⟨T, r, e, Q, hQ, fun l y hy => (hφ _ _).1 (h₁ l y hy), (Over.nonempty_data hQ).some⟩⟩

namespace TauData

variable (A : TauData)

/-- A solution of the equation contains a table and a certificate. -/
def factLink : Fact :=
  .ofImp A.D.E (A.T.C.map ![none, some (A.e 0), some (A.e 1), some (A.e 2)]) A.D.sgE
    (by rw [Fml.sg_map]; exact A.T.sg)
    (by
      intro v hv
      have h₁ : v = push (v none) fun j => v (some j) := by funext o; cases o <;> rfl
      rw [h₁, A.D.E_iff] at hv
      refine (A.T.C.holds_map _ _).2 ?_
      convert A.sound _ _ hv using 1
      funext i; fin_cases i <;> rfl)

/-- The certificates for tables are correct. -/
noncomputable def factTab : Fact :=
  .ofFalse (.and A.T.C (.not (tabFml.map ![0, 1, 2])))
    (by simp [Fml.sg, Fml.sg_map, sg_tabFml, A.T.sg])
    (by
      rintro v ⟨h₁, h₂⟩
      have h₃ : v = ![v 0, v 1, v 2, v 3] := by funext i; fin_cases i <;> rfl
      rw [h₃] at h₁
      exact h₂ ((tabFml.holds_map _ _).2 ((holds_tabFml _).2 (A.T.sound _ _ _ _ h₁))))

end TauData

/-- The formula which says that `a` can be divided by `(i + 1) b + 1` with a remainder. The
variables are `a`, `b` and `i`. -/
noncomputable def remFml : Fml (Fin 3) :=
  (show Defn (Fin 3) fun _ _ v => ∃ r ≤ v 0, Lk (v 0) (v 1) (v 2) r by
    dsimp only [Lk]
    reify).fml

theorem holds_remFml {M : Type u} [PAMinus M] (v : Fin 3 → M) :
    remFml.Holds v ↔ ∃ r ≤ v 0, Lk (v 0) (v 1) (v 2) r := Iff.rfl

/-- Division with remainder is possible. -/
noncomputable def factRem : Fact where
  β := Fin 3
  fin := inferInstance
  θ := remFml
  sg := rfl
  nat v := (holds_remFml v).2 ⟨_, Nat.mod_le _ _, lk_iff.2 rfl⟩

theorem div_of_factRem {M : Type u} [PAMinus M] (h : factRem.Holds M) (l a b : M) : Div l a b :=
  ⟨fun i _ => h ![a, b, 4 * i + 3], fun e _ y _ c _ s _ => h ![a, b, 4 * cell e y c + s]⟩

/-- The formulas from which the sentence is built. -/
noncomputable def tauData : TauData := nonempty_tauData.some

/-- The true statement that is expressed by the sentence `P0025.tau`. -/
noncomputable def tauFact : Fact :=
  tauData.D.fact.and (tauData.factLink.and (tauData.factTab.and factRem))

/-- **The sentence `τ`.** This is one fixed sentence of the language `{0, S, +, ·, <}`. -/
noncomputable def tau : lang.Sentence := tauFact.sentence

/-- The sentence `τ` is a true `∀E₁` sentence. -/
theorem tau_mem : tau ∈ Question.trueForallE₁ := tauFact.sentence_mem

/-- **One sentence is enough.** Every nonstandard model of `PA⁻` in which the sentence `τ` is true
has a nonstandard initial segment that satisfies Peano arithmetic. The sentence `P0025.tau` does not
depend on the model. -/
theorem hasPASegment_of_tau (M : Type u) [s : lang.Structure M] (hM : IsModelPAMinus M)
    (hτ : M ⊨ tau) (h : IsNonstandard M) : HasPASegment M := by
  obtain ⟨i, rfl⟩ := exists_paMinus hM
  obtain ⟨x, hx⟩ := (isNonstandard_iff M).1 h
  obtain ⟨h₁, h'⟩ := Fact.holds_and.1 (Fact.models_sentence.1 hτ)
  obtain ⟨h₂, h''⟩ := Fact.holds_and.1 h'
  obtain ⟨h₃, h₄⟩ := Fact.holds_and.1 h''
  obtain ⟨l, hl, y, hy⟩ := tauData.D.exists_nonstandard tauData.solvable h₁ hx
  have hC := (Fact.holds_ofImp _ _ _).1 h₂ _ hy
  have hT := (Fact.holds_ofFalse _ _).1 h₃ _ ∘ And.intro ((Fml.holds_map _ _ _).1 hC)
  have hT := (holds_tabFml _).1 ((tabFml.holds_map _ _).1 (not_not.1 hT))
  exact hasPASegment_of_tab hl (div_of_factRem h₄ _ _ _) hT

end P0025
