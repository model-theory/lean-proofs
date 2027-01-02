module

public import Formalized.P0025.Dichotomy.Translate
public import Mathlib.Order.Filter.FilterProduct
public import PaperLib.Computability.Primrec.Code

/-!
# P0025: primitive recursive functions modulo an ultrafilter

Let `𝒰` be an ultrafilter on `ℕ` that contains all cofinite sets. The primitive recursive functions
modulo `𝒰` form a nonstandard model of `PA⁻` (`P0025.PrimPower`, `P0025.primPowerPAMinus`), which is
a substructure of the ultrapower of `ℕ`. We show that it is a model of the theory `∀E₁(ℕ)`
(`P0025.models_primPower`). Indeed, if `∀ x, ∃ y ≤ t(x), θ(x, y)` is a true sentence with a
quantifier-free formula `θ`, and if the elements `x` are given by primitive recursive functions
`f(n)`, then the greatest `y ≤ t(f(n))` with `θ(f(n), y)` is a primitive recursive function of `n`.

The function with the number `a` in a fixed enumeration of the primitive recursive functions is
`P0025.prim a`. The relation `P0025.prim a ≤ P0025.prim b` modulo `𝒰`, as a set of pairs `(a, b)`,
determines the model. So it is enough to know this set in order to compute the operations of the
model.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Filter

namespace P0025

open Question

/-! ### Primitive recursive functions -/

/-- The primitive recursive function with the number `a`. -/
def prim (a n : ℕ) : ℕ := (Nat.Primrec.Code.ofNatCode a).eval n

theorem computable₂_prim : Computable₂ prim := by
  have h : prim = Nat.Primrec.Code.evalNat :=
    funext fun a => funext fun n => (Nat.Primrec.Code.evalNat_apply a n).symm
  rw [h]
  exact Nat.Primrec.Code.computable₂_evalNat

theorem primrec_prim (a : ℕ) : Primrec (prim a) := Nat.Primrec.Code.primrec_eval _

theorem exists_prim_eq {f : ℕ → ℕ} (hf : Primrec f) : ∃ a, prim a = f := by
  obtain ⟨c, hc⟩ := Nat.Primrec.Code.exists_code_primrec.1 hf
  refine ⟨Nat.Primrec.Code.encodeCode c, ?_⟩
  funext n
  rw [prim, Nat.Primrec.Code.ofNatCode_encodeCode, hc]

/-- The number of the function `G(f(n), g(n))` can be computed from the numbers of `f` and `g`. -/
theorem exists_primrec₂_op {G : ℕ → ℕ → ℕ} (hG : Primrec₂ G) :
    ∃ F : ℕ → ℕ → ℕ, Primrec₂ F ∧ ∀ a b n, prim (F a b) n = G (prim a n) (prim b n) := by
  obtain ⟨c, hc⟩ := Nat.Primrec.Code.exists_code_primrec.1
    (hG.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
  have h₁ (d : Nat.Primrec.Code) : Encodable.encode d = Nat.Primrec.Code.encodeCode d :=
    congrFun Nat.Primrec.Code.encode_eq_encodeCode d
  refine ⟨fun a b => Encodable.encode (Nat.Primrec.Code.comp c (.pair (Denumerable.ofNat _ a)
    (Denumerable.ofNat _ b))), ?_, fun a b n => ?_⟩
  · exact Primrec.encode.comp (Nat.Primrec.Code.primrec₂_comp.comp (Primrec.const c)
      (Nat.Primrec.Code.primrec₂_pair.comp ((Primrec.ofNat _).comp Primrec.fst)
        ((Primrec.ofNat _).comp Primrec.snd)))
  · simp only [prim, h₁, Nat.Primrec.Code.ofNatCode_encodeCode, Nat.Primrec.Code.eval_comp, hc,
      Nat.Primrec.Code.eval_pair, Nat.unpair_pair, Nat.Primrec.Code.ofNat_eq_ofNatCode]

/-- The truth of a bounded formula is a primitive recursive property of the values of the
variables. -/
theorem primrec_val {α β : Type} [Primcodable β] (t : Trm α) {f : α → β → ℕ}
    (hf : ∀ i, Primrec (f i)) : Primrec fun b => t.val fun i => f i b := by
  induction t with
  | var i => exact hf i
  | zero => exact Primrec.const 0
  | one => exact Primrec.const 1
  | num k => exact Primrec.const _
  | add s t hs ht => exact Primrec.nat_add.comp hs ht
  | mul s t hs ht => exact Primrec.nat_mul.comp hs ht

theorem primrecPred_holds {α : Type} (φ : Fml α) : ∀ {β : Type} [Primcodable β] {f : α → β → ℕ},
    (∀ i, Primrec (f i)) → PrimrecPred fun b => φ.Holds fun i => f i b := by
  have key {α β : Type} [Primcodable β] {f : α → β → ℕ} (hf : ∀ i, Primrec (f i)) {t : Trm α}
      {R : ℕ × β → Prop} (hR : PrimrecPred R) :
      PrimrecPred fun b => ∃ x ≤ t.val fun i => f i b, R (x, b) := by
    have h₁ : PrimrecRel fun (x : ℕ) (b : β) => R (x, b) := hR
    have h₂ : PrimrecPred fun b : β =>
        ∃ x ∈ List.range (Nat.succ (t.val fun i => f i b)), R (x, b) :=
      PrimrecRel.comp (R := fun (l : List ℕ) (b : β) => ∃ x ∈ l, R (x, b)) h₁.exists_mem_list
        (Primrec.list_range.comp (Primrec.succ.comp (primrec_val t hf))) Primrec.id
    refine h₂.of_eq fun b => ?_
    simp only [List.mem_range, Nat.lt_succ_iff]
  have hpush {α β : Type} [Primcodable β] {f : α → β → ℕ} (hf : ∀ i, Primrec (f i))
      (o : Option α) : Primrec fun q : ℕ × β => (push q.1 fun i => f i q.2) o := by
    cases o with
    | none => exact Primrec.fst
    | some i => exact (hf i).comp Primrec.snd
  induction φ with
  | eq s t => exact fun hf => Primrec.eq.comp (primrec_val s hf) (primrec_val t hf)
  | le s t => exact fun hf => Primrec.nat_le.comp (primrec_val s hf) (primrec_val t hf)
  | lt s t => exact fun hf => Primrec.nat_lt.comp (primrec_val s hf) (primrec_val t hf)
  | not φ h => exact fun hf => (h hf).not
  | and φ ψ h h' => exact fun hf => (h hf).and (h' hf)
  | or φ ψ h h' => exact fun hf => (h hf).or (h' hf)
  | imp φ ψ h h' =>
    exact fun hf => ((h hf).not.or (h' hf)).of_eq fun b => imp_iff_not_or.symm
  | bex t φ h =>
    intro β _ f hf
    exact key hf (h (hpush hf))
  | ball t φ h =>
    intro β _ f hf
    refine (key hf (t := t) (h (hpush hf)).not).not.of_eq fun b => ?_
    simp only [Fml.Holds]
    push Not
    rfl

/-- **Witnesses.** If the variables of the formula `∃ y ≤ t, φ` are given by primitive recursive
functions of `n`, then so is a witness `y`, whenever there is one. -/
theorem exists_prim_witness {α : Type} (t : Trm α) (φ : Fml (Option α)) (a : α → ℕ) :
    ∃ c, ∀ n, (∃ y ≤ t.val fun i => prim (a i) n, φ.Holds (push y fun i => prim (a i) n)) →
      prim c n ≤ (t.val fun i => prim (a i) n) ∧
        φ.Holds (push (prim c n) fun i => prim (a i) n) := by
  classical
  have h₁ : PrimrecRel fun (n y : ℕ) => φ.Holds (push y fun i => prim (a i) n) := by
    have h₂ := primrecPred_holds φ (β := ℕ × ℕ)
      (f := fun o q => (push q.2 fun i => prim (a i) q.1) o) fun o => by
        cases o with
        | none => exact Primrec.snd
        | some i => exact (primrec_prim (a i)).comp Primrec.fst
    exact h₂
  obtain ⟨c, hc⟩ := exists_prim_eq (Primrec.nat_findGreatest
    (primrec_val t fun i => primrec_prim (a i)) h₁)
  refine ⟨c, fun n ⟨y, hy, hφ⟩ => ?_⟩
  simp only [hc]
  exact ⟨Nat.findGreatest_le _,
    Nat.findGreatest_spec (P := fun y => φ.Holds (push y fun i => prim (a i) n)) hy hφ⟩

/-! ### The model -/

/-- The primitive recursive functions modulo the ultrafilter `𝒰`, as a subset of the ultrapower of
`ℕ`. -/
def PrimPower (𝒰 : Ultrafilter ℕ) : Subsemiring (Germ (𝒰 : Filter ℕ) ℕ) where
  carrier := Set.range fun a => ((prim a : ℕ → ℕ) : Germ (𝒰 : Filter ℕ) ℕ)
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    obtain ⟨F, -, hF⟩ := exists_primrec₂_op Primrec.nat_mul
    exact ⟨F a b, congrArg Germ.ofFun (funext (hF a b))⟩
  one_mem' := by
    obtain ⟨a, ha⟩ := exists_prim_eq (Primrec.const 1)
    exact ⟨a, congrArg Germ.ofFun ha⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    obtain ⟨F, -, hF⟩ := exists_primrec₂_op Primrec.nat_add
    exact ⟨F a b, congrArg Germ.ofFun (funext (hF a b))⟩
  zero_mem' := by
    obtain ⟨a, ha⟩ := exists_prim_eq (Primrec.const 0)
    exact ⟨a, congrArg Germ.ofFun ha⟩

variable (𝒰 : Ultrafilter ℕ)

/-- The element of the model that is given by the function with the number `a`. -/
def primClass (a : ℕ) : PrimPower 𝒰 := ⟨((prim a : ℕ → ℕ) : Germ (𝒰 : Filter ℕ) ℕ), a, rfl⟩

theorem primClass_surjective : Function.Surjective (primClass 𝒰) := by
  rintro ⟨_, a, rfl⟩
  exact ⟨a, rfl⟩

theorem primClass_le_iff {a b : ℕ} :
    primClass 𝒰 a ≤ primClass 𝒰 b ↔ ∀ᶠ n in 𝒰, prim a n ≤ prim b n := Iff.rfl

theorem primClass_lt_iff {a b : ℕ} :
    primClass 𝒰 a < primClass 𝒰 b ↔ ∀ᶠ n in 𝒰, prim a n < prim b n := Germ.coe_lt

theorem primClass_eq_iff {a b : ℕ} :
    primClass 𝒰 a = primClass 𝒰 b ↔ ∀ᶠ n in 𝒰, prim a n = prim b n :=
  Subtype.ext_iff.trans Germ.coe_eq

/-- The primitive recursive functions modulo `𝒰` are a model of `PA⁻`. -/
noncomputable instance primPowerPAMinus : PAMinus (PrimPower 𝒰) where
  exists_add_of_le {x y} h := by
    obtain ⟨a, rfl⟩ := primClass_surjective 𝒰 x
    obtain ⟨b, rfl⟩ := primClass_surjective 𝒰 y
    obtain ⟨F, -, hF⟩ := exists_primrec₂_op Primrec.nat_sub
    refine ⟨primClass 𝒰 (F b a), Subtype.ext (Germ.coe_eq.2 ?_)⟩
    filter_upwards [(primClass_le_iff 𝒰).1 h] with n hn
    change prim b n = prim a n + prim (F b a) n
    rw [hF, Nat.add_sub_cancel' hn]
  le_self_add x y := by
    obtain ⟨a, rfl⟩ := primClass_surjective 𝒰 x
    obtain ⟨b, rfl⟩ := primClass_surjective 𝒰 y
    exact Germ.coe_le.2 (Eventually.of_forall fun n => Nat.le_add_right _ _)
  le_add_self x y := by
    obtain ⟨a, rfl⟩ := primClass_surjective 𝒰 x
    obtain ⟨b, rfl⟩ := primClass_surjective 𝒰 y
    exact Germ.coe_le.2 (Eventually.of_forall fun n => Nat.le_add_left _ _)
  one_le_of_pos' x h := by
    obtain ⟨a, rfl⟩ := primClass_surjective 𝒰 x
    have h₁ : ∀ᶠ n in 𝒰, 0 < prim a n := Germ.coe_pos.1 h
    exact Germ.coe_le.2 h₁

/-! ### Formulas -/

theorem val_primClass {α : Type} (t : Trm α) (a : α → ℕ) :
    ((t.val fun i => primClass 𝒰 (a i) : PrimPower 𝒰) : Germ (𝒰 : Filter ℕ) ℕ) =
      ((fun n => t.val fun i => prim (a i) n : ℕ → ℕ) : Germ (𝒰 : Filter ℕ) ℕ) := by
  induction t with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | num k =>
    simp only [Trm.val]
    induction k with
    | zero =>
      rw [Nat.cast_zero, Subsemiring.coe_zero]
      rfl
    | succ k ih =>
      rw [Nat.cast_succ, Subsemiring.coe_add, ih, Subsemiring.coe_one]
      rfl
  | add s t hs ht =>
    simp only [Trm.val, Subsemiring.coe_add, hs, ht]
    rfl
  | mul s t hs ht =>
    simp only [Trm.val, Subsemiring.coe_mul, hs, ht]
    rfl

/-- A bounded existential formula that is true in `ℕ` for almost all values of the functions is true
in the model. For bounded universal formulas the converse is true. -/
theorem holds_primClass {α : Type} (φ : Fml α) : ∀ a : α → ℕ,
    (φ.sg true → (∀ᶠ n in 𝒰, φ.Holds fun i => prim (a i) n) →
      φ.Holds fun i => primClass 𝒰 (a i)) ∧
    (φ.sg false → (φ.Holds fun i => primClass 𝒰 (a i)) →
      ∀ᶠ n in 𝒰, φ.Holds fun i => prim (a i) n) := by
  have hpush {α : Type} (a : α → ℕ) (c : ℕ) :
      (push (primClass 𝒰 c) fun i => primClass 𝒰 (a i)) =
        fun o => primClass 𝒰 ((push c a) o) := by
    funext o; cases o <;> rfl
  have hpush' {α : Type} (a : α → ℕ) (c n : ℕ) :
      (push (prim c n) fun i => prim (a i) n) = fun o => prim ((push c a) o) n := by
    funext o; cases o <;> rfl
  have hle {α : Type} (t : Trm α) (a : α → ℕ) (c : ℕ) :
      primClass 𝒰 c ≤ (t.val fun i => primClass 𝒰 (a i)) ↔
        ∀ᶠ n in 𝒰, prim c n ≤ t.val fun i => prim (a i) n := by
    rw [← Subtype.coe_le_coe, val_primClass]
    exact Germ.coe_le
  -- atomic formulas and their negations
  have hatom {P Q : Prop} (h : P ↔ Q) (b b' : Prop) : (b → Q → P) ∧ (b' → P → Q) :=
    ⟨fun _ => h.2, fun _ => h.1⟩
  induction φ with
  | eq s t =>
    refine fun a => hatom ?_ _ _
    simp only [Fml.Holds, Subtype.ext_iff, val_primClass]
    exact Germ.coe_eq
  | le s t =>
    refine fun a => hatom ?_ _ _
    simp only [Fml.Holds, ← Subtype.coe_le_coe, val_primClass]
    exact Germ.coe_le
  | lt s t =>
    refine fun a => hatom ?_ _ _
    simp only [Fml.Holds, ← Subtype.coe_lt_coe, val_primClass]
    exact Germ.coe_lt
  | not φ h =>
    refine fun a => ⟨fun hs h₁ h₂ => ?_, fun hs h₁ => ?_⟩
    · obtain ⟨n, hn, hn'⟩ := (h₁.and ((h a).2 hs h₂)).exists
      exact hn hn'
    · exact Ultrafilter.eventually_not.2 fun h₂ => h₁ ((h a).1 hs h₂)
  | and φ ψ h h' =>
    simp only [Fml.sg, Bool.and_eq_true]
    exact fun a => ⟨fun hs h₁ => ⟨(h a).1 hs.1 (h₁.mono fun _ h => h.1),
      (h' a).1 hs.2 (h₁.mono fun _ h => h.2)⟩,
      fun hs h₁ => ((h a).2 hs.1 h₁.1).and ((h' a).2 hs.2 h₁.2)⟩
  | or φ ψ h h' =>
    simp only [Fml.sg, Bool.and_eq_true]
    refine fun a => ⟨fun hs h₁ => ?_, fun hs h₁ => ?_⟩
    · exact (Ultrafilter.eventually_or.1 h₁).imp ((h a).1 hs.1) ((h' a).1 hs.2)
    · exact h₁.elim (fun h₂ => ((h a).2 hs.1 h₂).mono fun _ => Or.inl)
        fun h₂ => ((h' a).2 hs.2 h₂).mono fun _ => Or.inr
  | imp φ ψ h h' =>
    simp only [Fml.sg, Bool.and_eq_true]
    refine fun a => ⟨fun hs h₁ h₂ => ?_, fun hs h₁ => ?_⟩
    · exact (h' a).1 hs.2 ((h₁.and ((h a).2 hs.1 h₂)).mono fun _ h => h.1 h.2)
    · refine Ultrafilter.eventually_imp.2 fun h₂ => (h' a).2 hs.2 (h₁ ((h a).1 hs.1 h₂))
  | bex t φ h =>
    refine fun a => ⟨fun hs h₁ => ?_, fun hs => by simp [Fml.sg] at hs⟩
    obtain ⟨c, hc⟩ := exists_prim_witness t φ a
    refine ⟨primClass 𝒰 c, (hle t a c).2 (h₁.mono fun n hn => (hc n hn).1), ?_⟩
    rw [hpush]
    refine (h _).1 (by simpa [Fml.sg] using hs) (h₁.mono fun n hn => ?_)
    rw [← hpush']
    exact (hc n hn).2
  | ball t φ h =>
    refine fun a => ⟨fun hs => by simp [Fml.sg] at hs, fun hs h₁ => ?_⟩
    obtain ⟨c, hc⟩ := exists_prim_witness t (.not φ) a
    by_contra h₂
    have h₃ : ∀ᶠ n in 𝒰, ∃ y ≤ t.val fun i => prim (a i) n,
        ¬ φ.Holds (push y fun i => prim (a i) n) := by
      refine (Ultrafilter.eventually_not.2 h₂).mono fun n hn => ?_
      simp only [Fml.Holds] at hn
      push Not at hn
      exact hn
    have h₄ := h₁ (primClass 𝒰 c) ((hle t a c).2 (h₃.mono fun n hn => (hc n hn).1))
    rw [hpush] at h₄
    obtain ⟨n, hn, hn'⟩ := (((h _).2 (by simpa [Fml.sg] using hs) h₄).and h₃).exists
    rw [← hpush'] at hn
    exact (hc n hn').2 hn

end P0025
