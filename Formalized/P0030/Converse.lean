module

public import Formalized.P0030.ArithScott
public import Formalized.P0030.StandardSystem
public import Formalized.P0030.KnightNadel.Step
public import TauCeti.Computability.Primrec.Bitwise
public import TauCeti.Computability.SingleOracle.BitString

/-!
# P0030: every standard system is a Scott set

Let `M` be a nonstandard model of Peano arithmetic. We prove the well-known fact that the standard
system of `M` is a Scott set (`P0030.isScottSet_standardSystem`). The sets in the standard system
are the sets `{n : ℕ | n ∈ a}` with `a` in `M`, and for every definable property `P` the set
`{n : ℕ | P n}` belongs to it.

* **Turing reducibility** (`P0030.mem_standardSystem_of_turingReducible`). Let `B` be computable
  relative to `A = {n : ℕ | n ∈ a}`. A computation uses only a finite part of `A`. So there are
  computable relations `R₁` and `R₀` such that `n` belongs to `B` if and only if there is a number
  `w` that codes a finite part of `A` and satisfies `R₁ n w`, and `n` does not belong to `B` if and
  only if the same is true with `R₀`. There are definable relations of `M` that agree with `R₁` and
  `R₀` on the natural numbers. We compare the witnesses: `n` belongs to `B` if and only if in `M`
  there is a witness `w` for `R₁` such that there is no smaller witness for `R₀`.
* **Paths** (`P0030.exists_path_mem_standardSystem`). Let `T` be an infinite binary tree in the
  standard system. For every natural number `n` there is an element `p` of `M` such that for all
  `s ≤ n` the first `s` binary digits of `p` form a sequence in `T`. By overspill there is such a
  `p` for some nonstandard `n`. The binary digits of this `p` at the positions in `ℕ` form an
  infinite path.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TauCeti.Oracle.Single.Code (bitAnswers)

namespace P0030

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-! ### Computable properties of natural numbers -/

/-- For every computable property of natural numbers there is a property of the elements of `M` that
is definable without parameters and agrees with it on the natural numbers. -/
theorem exists_defPred_of_computablePred (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {p : ℕ → Prop} (hp : ComputablePred p) :
    ∃ P : M → Prop, (DefPred fun v : Fin 1 → M ↦ P (v 0)) ∧ ∀ n : ℕ, P n ↔ p n := by
  refine ⟨fun x ↦ M ⊧/![x] (codeOfComputablePred p), ⟨codeOfComputablePred p, fun v ↦ ?_⟩,
    fun n ↦ ?_⟩
  · exact iff_of_eq (congrArg (fun w ↦ M ⊧/w (codeOfComputablePred p))
      (funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl))
  · by_cases h : p n
    · have h₁ := models_of_provable (M := M) inferInstance
        (codeOfComputablePred_provable (T := 𝗣𝗔) hp h)
      simpa [models_iff, h] using h₁
    · have h₁ := models_of_provable (M := M) inferInstance
        (codeOfComputablePred_provable_neg (T := 𝗣𝗔) hp h)
      simpa [models_iff, h] using h₁

/-- For natural numbers, `m ∈ u` says that the binary digit of `u` at the position `m` is `1`. -/
theorem natCast_mem_natCast (m u : ℕ) : (m : M) ∈ (u : M) ↔ u.testBit m = true := by
  rw [← mem_absolute, Bootstrapping.mem_iff_mem_bitIndices, Nat.mem_bitIndices]

/-! ### Turing reducibility -/

/-- The list of the first `s` binary digits of the number `u`. -/
def bits (u s : ℕ) : List Bool := (List.range s).map u.testBit

theorem primrec_bits : Primrec₂ bits :=
  Primrec.list_map (Primrec.list_range.comp Primrec.snd)
    (Primrec.nat_testBit.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂

theorem bits_ofBits (τ : List Bool) : bits (ofBits τ) τ.length = τ := by
  refine List.ext_getElem (by simp [bits]) fun i h₁ h₂ ↦ ?_
  simp [bits, testBit_ofBits, List.getD_eq_getElem?_getD, h₂]

theorem extendsBits_bits {A : Set ℕ} {u s : ℕ} :
    A.ExtendsBits (bits u s) ↔ ∀ m < s, (u.testBit m = true ↔ m ∈ A) := by
  simp only [Set.extendsBits_iff_getElem, bits, List.length_map, List.length_range,
    List.getElem_map, List.getElem_range]
  exact forall₂_congr fun m _ ↦ iff_comm

open TauCeti.Oracle.Single Code in
/-- The program `c` has the output `i` at the input `n` after at most `k` steps, if the first `s`
questions to the oracle are answered by the binary digits of `u`. Here `x` is the code of these
numbers. -/
def Run (c : Code) (i x : ℕ) : Prop :=
  (evaln (bitAnswers (bits x.unpair.2.unpair.1 x.unpair.2.unpair.2.unpair.1))
    x.unpair.2.unpair.2.unpair.2 c x.unpair.1).map Halt.output = some i

open TauCeti.Oracle.Single Code in
theorem computablePred_run (c : Code) (i : ℕ) : ComputablePred (Run c i) := by
  have h₁ : Primrec fun x : ℕ ↦ x.unpair.2 := Primrec.snd.comp Primrec.unpair
  have h₂ : Primrec fun x : ℕ ↦ x.unpair.1 := Primrec.fst.comp Primrec.unpair
  have h₃ : Primrec fun x : ℕ ↦ x.unpair.2.unpair.2 := h₁.comp h₁
  have h₄ : Primrec fun x : ℕ ↦ bits x.unpair.2.unpair.1 x.unpair.2.unpair.2.unpair.1 :=
    primrec_bits.comp (h₂.comp h₁) (h₂.comp h₃)
  have h₅ := primrec_evaln_bitAnswers.comp
    (h₄.pair ((h₁.comp h₃).pair ((Primrec.const c).pair h₂)))
  exact (Primrec.eq.comp (Primrec.option_map h₅ (Halt.primrec_output.comp Primrec.snd).to₂)
    (Primrec.const (some i))).computablePred

theorem one_mem_charFun {B : Set ℕ} {n : ℕ} : 1 ∈ charFun B n ↔ n ∈ B := by
  by_cases h : n ∈ B <;> simp [charFun, h]

theorem zero_mem_charFun {B : Set ℕ} {n : ℕ} : 0 ∈ charFun B n ↔ n ∉ B := by
  by_cases h : n ∈ B <;> simp [charFun, h]

open TauCeti.Oracle.Single.Code in
/-- **Turing reducibility.** Let `A` be a set in the standard system of the nonstandard model `M`,
and let `B` be Turing reducible to `A`. Then `B` belongs to the standard system, too. -/
theorem mem_standardSystem_of_turingReducible {e : M} (he : IsNonstandardElement e) {A B : Set ℕ}
    (hA : A ∈ P0027.standardSystem M) (h : TuringReducible (charFun B) (charFun A)) :
    B ∈ P0027.standardSystem M := by
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨c, hc⟩ := turingReducible_iff_exists_code.mp h
  rw [charFun_eq_oracle] at hc
  -- the numbers `w` that code a finite part of the set of the natural numbers in `a`
  let Ok (w : ℕ) : Prop := ∀ m < w.unpair.2.unpair.1, (w.unpair.1.testBit m = true ↔ (m : M) ∈ a)
  have key (n i : ℕ) : i ∈ charFun B n ↔ ∃ w, Ok w ∧ Run c i (Nat.pair n w) := by
    rw [← hc]
    constructor
    · intro hi
      obtain ⟨δ, k, d, hδ, hd, rfl⟩ :=
        exists_append_evaln_bitAnswers_of_mem_eval_oracle (Set.extendsBits_nil _) hi
      rw [List.nil_append] at hδ hd
      refine ⟨Nat.pair (ofBits δ) (Nat.pair δ.length k), ?_, ?_⟩
      · intro m hm
        simp only [Nat.unpair_pair] at hm ⊢
        exact extendsBits_bits.mp ((bits_ofBits δ).symm ▸ hδ) m hm
      · simp [Run, bits_ofBits, hd]
    · rintro ⟨w, hw, hr⟩
      simp only [Run, Nat.unpair_pair, Option.map_eq_some_iff] at hr
      obtain ⟨d, hd, rfl⟩ := hr
      exact mem_eval_oracle_of_evaln_bitAnswers (extendsBits_bits.mpr hw) hd
  -- the same in the model
  obtain ⟨R₁, hR₁, hR₁'⟩ := exists_defPred_of_computablePred M (computablePred_run c 1)
  obtain ⟨R₀, hR₀, hR₀'⟩ := exists_defPred_of_computablePred M (computablePred_run c 0)
  let Ok' (w a : M) : Prop := ∀ m < π₁ (π₂ w), (m ∈ π₁ w ↔ m ∈ a)
  have hOk (w : ℕ) : Ok' w a ↔ Ok w := by
    have hw : (w : M) =
        ⟪(w.unpair.1 : M), ⟪(w.unpair.2.unpair.1 : M), (w.unpair.2.unpair.2 : M)⟫⟫ := by
      rw [← coe_pair_eq_pair_coe, Nat.pair_unpair, ← coe_pair_eq_pair_coe, Nat.pair_unpair]
    simp only [Ok']
    rw [hw, pi₂_pair, pi₁_pair, pi₁_pair]
    constructor
    · intro h m hm
      rw [← natCast_mem_natCast (M := M)]
      exact h m (by exact_mod_cast hm)
    · intro h m hm
      obtain ⟨m, rfl⟩ := eq_nat_of_lt_nat hm
      rw [natCast_mem_natCast]
      exact h m (by exact_mod_cast hm)
  have h₁ (n w : ℕ) : Ok' w a ∧ R₁ ⟪(n : M), (w : M)⟫ ↔ Ok w ∧ Run c 1 (Nat.pair n w) := by
    rw [hOk, ← coe_pair_eq_pair_coe, hR₁']
  have h₀ (n w : ℕ) : Ok' w a ∧ R₀ ⟪(n : M), (w : M)⟫ ↔ Ok w ∧ Run c 0 (Nat.pair n w) := by
    rw [hOk, ← coe_pair_eq_pair_coe, hR₀']
  have hD : DefPred fun v : Fin 2 → M ↦ ∃ w, (Ok' w (v 1) ∧ R₁ ⟪v 0, w⟫) ∧
      ∀ w' < w, ¬(Ok' w' (v 1) ∧ R₀ ⟪v 0, w'⟫) := by
    show_definable [Ok', hR₁.app₁, hR₀.app₁]
  convert setOf_mem_standardSystem he (hD.predicate ![a]) using 1
  ext n
  change n ∈ B ↔ ∃ w, (Ok' w a ∧ R₁ ⟪(n : M), w⟫) ∧ ∀ w' < w, ¬(Ok' w' a ∧ R₀ ⟪(n : M), w'⟫)
  constructor
  · intro hn
    obtain ⟨w, hw⟩ := (key n 1).mp (one_mem_charFun.mpr hn)
    refine ⟨w, (h₁ n w).mpr hw, fun w' hw' h ↦ ?_⟩
    obtain ⟨w', rfl⟩ := eq_nat_of_lt_nat hw'
    exact zero_mem_charFun.mp ((key n 0).mpr ⟨w', (h₀ n w').mp h⟩) hn
  · rintro ⟨w, hw, hw'⟩
    by_contra hn
    obtain ⟨w₀, hw₀⟩ := (key n 0).mp (zero_mem_charFun.mpr hn)
    obtain ⟨w, rfl⟩ := eq_nat_of_le_nat (not_lt.mp fun h ↦ hw' w₀ h ((h₀ n w₀).mpr hw₀))
    exact hn (one_mem_charFun.mp ((key n 1).mpr ⟨w, (h₁ n w).mp hw⟩))

/-! ### Joins -/

/-- The standard system of a nonstandard model is closed under joins. -/
theorem join_mem_standardSystem {e : M} (he : IsNonstandardElement e) {A B : Set ℕ}
    (hA : A ∈ P0027.standardSystem M) (hB : B ∈ P0027.standardSystem M) :
    join A B ∈ P0027.standardSystem M := by
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨b, rfl⟩ := hB
  have hD : DefPred fun v : Fin 3 → M ↦ ∃ l, (v 0 = 2 * l ∧ l ∈ v 1) ∨
      (v 0 = 2 * l + 1 ∧ l ∈ v 2) := by
    show_definable
  exact trace_joinRel (fun m _ ↦ m ∈ a) (fun m _ ↦ m ∈ b) (0 : M) ▸
    setOf_mem_standardSystem he (hD.predicate ![a, b])

/-! ### Paths through binary trees -/

/-- **Paths.** If the standard system of the nonstandard model `M` contains the infinite binary
tree `T`, then it contains an infinite path through `T`. -/
theorem exists_path_mem_standardSystem {e : M} (he : IsNonstandardElement e) {T : Set (List Bool)}
    (hT : Encodable.encode '' T ∈ P0027.standardSystem M) (hinf : T.Infinite)
    (hpre : ∀ σ τ : List Bool, σ <+: τ → τ ∈ T → σ ∈ T) :
    ∃ f : ℕ → Bool, {n | f n = true} ∈ P0027.standardSystem M ∧
      ∀ n, (List.range n).map f ∈ T := by
  classical
  -- the pairs `(u, s)` such that the first `s` digits of `u` belong to `T`
  have h₁ : {x : ℕ | bits x.unpair.1 x.unpair.2 ∈ T} ∈ P0027.standardSystem M := by
    have h₂ : Computable fun x : ℕ ↦ Encodable.encode (bits x.unpair.1 x.unpair.2) :=
      (Primrec.encode.comp (primrec_bits.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.snd.comp Primrec.unpair))).to_comp
    have h₃ := Set.oracle_preimage_turingReducible (Encodable.encode '' T) h₂
    rw [← charFun_eq_oracle, ← charFun_eq_oracle] at h₃
    convert mem_standardSystem_of_turingReducible he hT h₃ using 1
    exact Set.ext fun x ↦ (Encodable.encode_injective.mem_set_image (s := T)
      (a := bits x.unpair.1 x.unpair.2)).symm
  obtain ⟨t, ht⟩ := h₁
  have ht' (u s : ℕ) : ⟪(u : M), (s : M)⟫ ∈ t ↔ bits u s ∈ T := by
    have h := Set.ext_iff.mp ht (Nat.pair u s)
    simpa [coe_pair_eq_pair_coe] using h.symm
  have hexp (s : ℕ) : Exp.exp (s : M) = ((2 ^ s : ℕ) : M) := by
    induction s with
    | zero => simp
    | succ s ih => rw [Nat.cast_succ, exp_succ, ih, pow_succ', Nat.cast_mul, Nat.cast_ofNat]
  have hP : DefPred fun v : Fin 2 → M ↦ ∃ p : M, ∀ s ≤ v 0, ∃ u < Exp.exp s,
      (∀ m < s, (m ∈ u ↔ m ∈ p)) ∧ ⟪u, s⟫ ∈ v 1 := by
    show_definable
  obtain ⟨c, -, hc, p, hp⟩ := hP.exists_nonstandard ![t] he fun n ↦ by
    obtain ⟨ρ, hρ, hρT⟩ := isLarge_nil hinf n
    refine ⟨(ofBits ρ : ℕ), fun s hs ↦ ?_⟩
    obtain ⟨s, rfl⟩ := eq_nat_of_le_nat hs
    have hs' : s ≤ n := Nat.cast_le.mp (show (s : M) ≤ n from hs)
    refine ⟨(ofBits ρ % 2 ^ s : ℕ), ?_, fun m hm ↦ ?_, (ht' _ _).mpr (hpre _ _ ?_ hρT)⟩
    · rw [hexp]
      exact_mod_cast Nat.mod_lt _ (Nat.two_pow_pos s)
    · obtain ⟨m, rfl⟩ := eq_nat_of_lt_nat hm
      have hm' : m < s := by exact_mod_cast hm
      rw [natCast_mem_natCast, natCast_mem_natCast]
      simp [Nat.testBit_mod_two_pow, hm']
    · rw [List.nil_append, show bits (ofBits ρ % 2 ^ s) s = ρ.take s from ?_]
      · exact List.take_prefix s ρ
      · refine List.ext_getElem (by simp [bits, hs'.trans hρ]) fun i h₁ h₂ ↦ ?_
        have h₃ : i < s := by simpa [bits] using h₁
        simp [bits, Nat.testBit_mod_two_pow, h₃, testBit_ofBits, List.getD_eq_getElem?_getD,
          h₃.trans_le (hs'.trans hρ)]
  refine ⟨fun n ↦ decide ((n : M) ∈ p), ⟨p, by simp⟩, fun n ↦ ?_⟩
  obtain ⟨u, hu, h₂, h₃⟩ := hp n (hc n).le
  change u < Exp.exp (n : M) at hu
  rw [hexp] at hu
  obtain ⟨u, rfl⟩ := eq_nat_of_lt_nat hu
  convert (ht' u n).mp h₃ using 1
  refine List.map_congr_left fun m hm ↦ ?_
  have h₄ := h₂ m (by exact_mod_cast List.mem_range.mp hm)
  rw [natCast_mem_natCast] at h₄
  simp [← h₄]

/-! ### The theorem -/

/-- The standard system of a nonstandard model is a Scott set, for models in the sense of the
library Foundation. -/
theorem isScottSet_standardSystem' {e : M} (he : IsNonstandardElement e) :
    IsScottSet (P0027.standardSystem M) where
  nonempty := ⟨_, 0, rfl⟩
  join_mem _ hA _ hB := join_mem_standardSystem he hA hB
  mem_of_turingReducible _ hA _ h := mem_standardSystem_of_turingReducible he hA h
  exists_path _ hT hinf hpre := exists_path_mem_standardSystem he hT hinf hpre

/-- **Every standard system is a Scott set.** -/
theorem isScottSet_standardSystem (M : Type*) [PA.Model M] (hn : PA.IsNonstandard M) :
    IsScottSet (PA.standardSystem M) := by
  have := PA.models_peano M
  obtain ⟨e, he⟩ := hn
  rw [standardSystem_eq M ⟨e, he⟩]
  exact isScottSet_standardSystem' ((PA.isNonstandardElement_iff e).mpr he)

end P0030
