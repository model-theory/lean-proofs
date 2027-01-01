module

public import Formalized.P0027.Saturation
public import Formalized.P0030.KnightNadel.Computable
public import Mathlib.Computability.Primrec.List

/-!
# P0030: one more set in the standard system

Let `V` be a countably saturated model of Peano arithmetic, let `X` be a Scott set, and let `K` be a
countable nonstandard elementary submodel of `V` whose standard system is contained in `X`. For
every `A ∈ X` there is an element `c` of `V` such that `A` belongs to the standard system of the
submodel `K(c)`, and this standard system is again contained in `X` (`P0030.exists_hull`).

For a relation `Q` on `V` that is definable over `K` and an element `a` we call the set of all
natural numbers `m` with `Q m a` the *trace* of `Q` at `a`. The standard system of `K(c)` consists
of the traces at `c`. The main step is `P0030.exists_trace_mem`: if the trace of `Q` at `a` belongs
to `X` and `P` is another relation, then there is an element `b` such that `Q` has the same trace at
`b` as at `a`, and the trace of `P` at `b` belongs to `X`, too. For the proof we look at the initial
segments of the traces of `P` at all elements `b` at which `Q` has the right trace up to a finite
number. They form an infinite binary tree, and this tree is computable from the trace of `Q` at `a`
and from a set in the standard system of `K`. So `X` contains a path. Since `V` is saturated, this
path is the trace of `P` at some element `b`.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0030

open P0027

/-! ### Codes of finite sequences -/

/-- The number whose binary digits are the entries of the list `τ`. -/
def ofBits (τ : List Bool) : ℕ := τ.foldr Nat.bit 0

theorem testBit_ofBits (τ : List Bool) (i : ℕ) : (ofBits τ).testBit i = τ.getD i false := by
  induction τ generalizing i with
  | nil => simp [ofBits]
  | cons b τ ih =>
    cases i with
    | zero => exact Nat.testBit_bit_zero ..
    | succ i => exact (Nat.testBit_bit_succ ..).trans (ih i)

theorem primrec_ofBits : Primrec ofBits := by
  have h : Primrec fun p : List Bool × Bool × ℕ ↦ Nat.bit p.2.1 p.2.2 :=
    (Primrec.cond (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_double_succ.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.nat_double.comp (Primrec.snd.comp Primrec.snd))).of_eq fun p ↦ by
        cases h : p.2.1 <;> simp
  exact Primrec.list_foldr (f := fun τ : List Bool ↦ τ) (g := fun _ ↦ 0)
    (h := fun _ p ↦ Nat.bit p.1 p.2) Primrec.id (Primrec.const 0) h.to₂

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {K : Submodel V} {X : Set (Set ℕ)}

theorem natCast_mem_ofBits (τ : List Bool) (i : ℕ) :
    (i : V) ∈ ((ofBits τ : ℕ) : V) ↔ τ.getD i false = true := by
  rw [← mem_absolute, mem_iff_mem_bitIndices, Nat.mem_bitIndices, testBit_ofBits]

/-! ### Traces -/

/-- The set of the natural numbers `m` with the property `Q m a`. -/
def trace (Q : V → V → Prop) (a : V) : Set ℕ := {m | Q m a}

theorem mem_trace {Q : V → V → Prop} {a : V} {m : ℕ} : m ∈ trace Q a ↔ Q m a := Iff.rfl

/-- If the trace of `Q` at `a` belongs to the Scott set `X`, then there is an element `b` at which
`Q` has the same trace, such that the trace of `P` at `b` also belongs to `X`. -/
theorem exists_trace_mem (hV : CountablySaturated V) (hX : IsScottSet X)
    (hn : ∃ t ∈ K, IsNonstandardElement t) (hKX : K.standardSystem ⊆ X) {Q P : V → V → Prop}
    (hQ : PredOver K fun v : Fin 2 → V ↦ Q (v 0) (v 1))
    (hP : PredOver K fun v : Fin 2 → V ↦ P (v 0) (v 1)) {a : V} (ha : trace Q a ∈ X) :
    ∃ b, trace Q b = trace Q a ∧ trace P b ∈ X := by
  classical
  obtain ⟨t, ht, htn⟩ := hn
  -- the triples of a length and two codes of sequences that occur as initial segments
  let D (x : V) : Prop := ∃ b, ∀ m < π₁ x, (Q m b ↔ m ∈ π₁ (π₂ x)) ∧ (P m b ↔ m ∈ π₂ (π₂ x))
  have hQ' {k : ℕ} {f g : (Fin k → V) → V} (hf : FunOver K f) (hg : FunOver K g) :
      PredOver K fun v ↦ Q (f v) (g v) :=
    hQ.comp (F := fun v ↦ ![f v, g v]) (.vecCons hf (.vecCons hg .vecEmpty))
  have hP' {k : ℕ} {f g : (Fin k → V) → V} (hf : FunOver K f) (hg : FunOver K g) :
      PredOver K fun v ↦ P (f v) (g v) :=
    hP.comp (F := fun v ↦ ![f v, g v]) (.vecCons hf (.vecCons hg .vecEmpty))
  obtain ⟨B, hB, hB'⟩ := PredOver.exists_code (K := K) (P := D) (by
    show_over [D, hQ', hP']) ht
  have hBX : {n : ℕ | (n : V) ∈ B} ∈ X := hKX ⟨B, hB, rfl⟩
  -- the tree of the initial segments
  let T (τ : List Bool) : Prop := ∃ b, ∀ m : ℕ, m < τ.length →
    (Q m b ↔ m ∈ trace Q a) ∧ (P m b ↔ τ.getD m false = true)
  let z (n : ℕ) : List Bool := (List.range n).map fun i ↦ decide (i ∈ trace Q a)
  have hz {m n : ℕ} (hm : m < n) : (z n).getD m false = true ↔ m ∈ trace Q a := by
    simp [z, List.getD_eq_getElem?_getD, hm]
  have hT (τ : List Bool) :
      Nat.pair τ.length (Nat.pair (ofBits (z τ.length)) (ofBits τ)) ∈ {n : ℕ | (n : V) ∈ B} ↔
        T τ := by
    refine (hB' _).trans ((and_iff_right (htn _)).trans ?_)
    rw [coe_pair_eq_pair_coe, coe_pair_eq_pair_coe]
    simp only [D, pi₁_pair, pi₂_pair]
    refine exists_congr fun b ↦ ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
    · have h₁ := h m (by exact_mod_cast hm)
      rwa [natCast_mem_ofBits, natCast_mem_ofBits, hz hm] at h₁
    · obtain ⟨m, rfl⟩ := eq_nat_of_lt_nat hm
      have hm' : m < τ.length := by exact_mod_cast hm
      rw [natCast_mem_ofBits, natCast_mem_ofBits, hz hm']
      exact h m hm'
  have hTX : CompIn X fun τ ↦ decide (T τ) := by
    have h₁ : CompIn X fun τ : List Bool ↦
        Nat.pair τ.length (Nat.pair (ofBits (z τ.length)) (ofBits τ)) := by
      have h₂ : CompIn X fun p : ℕ × ℕ × ℕ ↦ Nat.pair p.1 (Nat.pair p.2.1 p.2.2) :=
        hX.compIn (Primrec₂.natPair.comp Primrec.fst (Primrec₂.natPair.comp
          (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).to_comp
      have h₃ : CompIn X fun τ : List Bool ↦ τ.length := hX.compIn Primrec.list_length.to_comp
      have h₄ : CompIn X ofBits := hX.compIn primrec_ofBits.to_comp
      have h₅ : CompIn X z := IsScottSet.list_range_map (hX.mem_iff_compIn.mp ha)
      exact hX.comp h₂ (hX.pair h₃ (hX.pair (hX.comp h₄ (hX.comp h₅ h₃)) h₄))
    exact (hX.comp (hX.mem_iff_compIn.mp hBX) h₁).of_eq fun τ ↦ decide_eq_decide.mpr (hT τ)
  obtain ⟨Y, hY, hYT⟩ := hX.exists_path_of_compIn hTX (fun n ↦ by
      refine ⟨(List.range n).map fun i : ℕ ↦ decide (P i a), by simp, a, fun m hm ↦ ⟨Iff.rfl, ?_⟩⟩
      replace hm : m < n := by simpa using hm
      simp [List.getD_eq_getElem?_getD, hm]) fun σ τ hστ ⟨b, hb⟩ ↦ by
    obtain ⟨ρ, rfl⟩ := hστ
    refine ⟨b, fun m hm ↦ ?_⟩
    have h₁ := hb m (hm.trans_le (by simp))
    rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left hm,
      ← List.getD_eq_getElem?_getD] at h₁
  -- an element with these traces
  obtain ⟨b, hb⟩ := hV.exists_forall
    (P := fun (m : ℕ) b ↦ (Q m b ↔ m ∈ trace Q a) ∧ (P m b ↔ m ∈ Y)) (fun m ↦
      .and (.iff ((hQ' (.natCast m) (.proj 0)).mono le_top) (.const _))
        (.iff ((hP' (.natCast m) (.proj 0)).mono le_top) (.const _))) fun s ↦ by
    obtain ⟨b, hb⟩ := hYT (s.sup id + 1)
    refine ⟨b, fun m hm ↦ ?_⟩
    have h₁ : m < s.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)
    have h₂ := hb m (by simpa using h₁)
    simpa [List.getD_eq_getElem?_getD, h₁] using h₂
  refine ⟨b, Set.ext fun m ↦ (hb m).1, ?_⟩
  rwa [show trace P b = Y from Set.ext fun m ↦ (hb m).2]

/-! ### The new element -/

/-- Two relations as one relation: the numbers `2 l` belong to the first one, and the numbers
`2 l + 1` to the second one. -/
def joinRel (Q P : V → V → Prop) (m x : V) : Prop :=
  ∃ l, (m = 2 * l ∧ Q l x) ∨ (m = 2 * l + 1 ∧ P l x)

theorem joinRel_natCast {Q P : V → V → Prop} {x : V} {n : ℕ} : joinRel Q P n x ↔
    ∃ l : ℕ, (n = 2 * l ∧ Q l x) ∨ (n = 2 * l + 1 ∧ P l x) := by
  constructor
  · rintro ⟨l, h⟩
    obtain ⟨l, rfl⟩ : ∃ l' : ℕ, l = l' := by
      refine eq_nat_of_le_nat (n := n) ?_
      have h₁ : l ≤ 2 * l := le_mul_of_one_le_left (by simp) one_le_two
      rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      exacts [h₁, h₁.trans le_self_add]
    exact ⟨l, h.imp (And.imp_left fun h ↦ by exact_mod_cast h)
      (And.imp_left fun h ↦ by exact_mod_cast h)⟩
  · rintro ⟨l, h⟩
    exact ⟨l, h.imp (And.imp_left fun h ↦ by exact_mod_cast h)
      (And.imp_left fun h ↦ by exact_mod_cast h)⟩

theorem two_mul_mem_trace_joinRel {Q P : V → V → Prop} {x : V} {m : ℕ} :
    2 * m ∈ trace (joinRel Q P) x ↔ m ∈ trace Q x := by
  refine joinRel_natCast.trans ⟨?_, fun h ↦ ⟨m, .inl ⟨rfl, h⟩⟩⟩
  rintro ⟨l, ⟨h, h'⟩ | ⟨h, h'⟩⟩
  · obtain rfl : m = l := by omega
    exact h'
  · omega

theorem two_mul_add_one_mem_trace_joinRel {Q P : V → V → Prop} {x : V} {m : ℕ} :
    2 * m + 1 ∈ trace (joinRel Q P) x ↔ m ∈ trace P x := by
  refine joinRel_natCast.trans ⟨?_, fun h ↦ ⟨m, .inr ⟨rfl, h⟩⟩⟩
  rintro ⟨l, ⟨h, h'⟩ | ⟨h, h'⟩⟩
  · omega
  · obtain rfl : m = l := by omega
    exact h'

theorem trace_joinRel (Q P : V → V → Prop) (x : V) :
    trace (joinRel Q P) x = join (trace Q x) (trace P x) := by
  ext n
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · rw [two_mul_mem_trace_joinRel, join_eq, Set.two_mul_mem_join]
  · rw [two_mul_add_one_mem_trace_joinRel, join_eq, Set.two_mul_add_one_mem_join]

/-- **One more set.** Let `X` be a Scott set that contains the standard system of the countable
nonstandard submodel `K`, and let `A ∈ X`. Then there is an element `c` such that `A` belongs to the
standard system of `K(c)`, and this standard system is contained in `X`. -/
theorem exists_hull (hV : CountablySaturated V) (hX : IsScottSet X) (hK : (K : Set V).Countable)
    (hn : ∃ t ∈ K, IsNonstandardElement t) (hKX : K.standardSystem ⊆ X) {A : Set ℕ} (hA : A ∈ X) :
    ∃ c, A ∈ (K.hull c).standardSystem ∧ (K.hull c).standardSystem ⊆ X := by
  classical
  -- an element of the large model that codes `A`
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : V, ∀ m : ℕ, (m : V) ∈ a₀ ↔ m ∈ A :=
    hV.exists_forall (P := fun (m : ℕ) (x : V) ↦ ((m : V) ∈ x ↔ m ∈ A))
      (fun m ↦ .iff (by show_over) (.const _)) fun s ↦ by
    refine ⟨(ofBits ((List.range (s.sup id + 1)).map fun i ↦ decide (i ∈ A)) : ℕ), fun m hm ↦ ?_⟩
    have h₁ : m < s.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)
    rw [natCast_mem_ofBits]
    simp [List.getD_eq_getElem?_getD, h₁]
  -- a list of all relations that are definable over `K`
  obtain ⟨P, hP⟩ := (countable_predOver (k := 2) hK).exists_eq_range ⟨_, PredOver.const True⟩
  have hPK (k : ℕ) : PredOver K (P k) := (hP ▸ ⟨k, rfl⟩ : P k ∈ {R | PredOver K R})
  -- the sequence of relations and elements
  let S := {p : (V → V → Prop) × V //
    PredOver K (fun v : Fin 2 → V ↦ p.1 (v 0) (v 1)) ∧ trace p.1 p.2 ∈ X}
  have hstep (k : ℕ) (p : S) : ∃ q : S, q.1.1 = joinRel p.1.1 (fun m x ↦ P k ![m, x]) ∧
      trace p.1.1 q.1.2 = trace p.1.1 p.1.2 := by
    have h₀ {l : ℕ} {f g : (Fin l → V) → V} (hf : FunOver K f) (hg : FunOver K g) :
        PredOver K fun v ↦ p.1.1 (f v) (g v) :=
      p.2.1.comp (F := fun v ↦ ![f v, g v]) (.vecCons hf (.vecCons hg .vecEmpty))
    have h₁ {l : ℕ} {f g : (Fin l → V) → V} (hf : FunOver K f) (hg : FunOver K g) :
        PredOver K fun v ↦ P k ![f v, g v] :=
      (hPK k).comp (F := fun v ↦ ![f v, g v]) (.vecCons hf (.vecCons hg .vecEmpty))
    obtain ⟨b, hb, hb'⟩ := exists_trace_mem hV hX hn hKX (P := fun m x ↦ P k ![m, x]) p.2.1
      (h₁ (.proj 0) (.proj 1)) p.2.2
    refine ⟨⟨(joinRel p.1.1 _, b), ?_, ?_⟩, rfl, hb⟩
    · change PredOver K fun v : Fin 2 → V ↦ ∃ l, (v 0 = 2 * l ∧ p.1.1 l (v 1)) ∨
        (v 0 = 2 * l + 1 ∧ P k ![l, v 1])
      show_over [h₀, h₁]
    · change trace (joinRel _ _) b ∈ X
      rw [trace_joinRel, hb]
      exact hX.join_mem _ p.2.2 _ hb'
  choose next h₁ h₂ using hstep
  let s (k : ℕ) : S := k.rec ⟨(fun m x ↦ m ∈ x, a₀), by
    change PredOver K fun v : Fin 2 → V ↦ v 0 ∈ v 1
    show_over, by
    rwa [show trace (fun m x : V ↦ m ∈ x) a₀ = A from Set.ext ha₀]⟩ next
  have hs (k : ℕ) : s (k + 1) = next k (s k) := rfl
  let Q (k : ℕ) : V → V → Prop := (s k).1.1
  let a (k : ℕ) : V := (s k).1.2
  have hQ (k : ℕ) : Q (k + 1) = joinRel (Q k) (fun m x ↦ P k ![m, x]) := h₁ k (s k)
  have ha (k : ℕ) : trace (Q k) (a (k + 1)) = trace (Q k) (a k) := h₂ k (s k)
  have hdown {k : ℕ} {x : V} (h : trace (Q (k + 1)) x = trace (Q (k + 1)) (a (k + 1))) :
      trace (Q k) x = trace (Q k) (a k) := by
    rw [← ha k]
    ext m
    rw [hQ] at h
    rw [← two_mul_mem_trace_joinRel, h, two_mul_mem_trace_joinRel]
  have hdown' {j k : ℕ} (hjk : j ≤ k) {x : V} (h : trace (Q k) x = trace (Q k) (a k)) :
      trace (Q j) x = trace (Q j) (a j) := by
    induction k, hjk using Nat.le_induction with
    | base => exact h
    | succ k _ ih => exact ih (hdown h)
  -- the new element
  obtain ⟨c, hc⟩ := hV.exists_forall
    (P := fun (p : ℕ × ℕ) x ↦ (Q p.1 p.2 x ↔ p.2 ∈ trace (Q p.1) (a p.1))) (fun p ↦
      .iff (((s p.1).2.1.comp (F := fun v : Fin 1 → V ↦ ![(p.2 : V), v 0])
        (.vecCons (.natCast _) (.vecCons (.proj 0) .vecEmpty))).mono le_top) (.const _)) fun t ↦ by
    refine ⟨a (t.sup Prod.fst), fun p hp ↦ ?_⟩
    exact Set.ext_iff.mp (hdown' (Finset.le_sup (f := Prod.fst) hp) rfl) p.2
  have hc' (k : ℕ) : trace (Q k) c = trace (Q k) (a k) := Set.ext fun m ↦ hc (k, m)
  refine ⟨c, ⟨c, K.self_mem_hull c, ?_⟩, ?_⟩
  · have h := hc' 0
    change trace (fun m x : V ↦ m ∈ x) c = trace (fun m x : V ↦ m ∈ x) a₀ at h
    exact (Set.ext ha₀ : trace (fun m x : V ↦ m ∈ x) a₀ = A).symm.trans h.symm
  · rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    obtain ⟨k, hk⟩ : (fun v : Fin 2 → V ↦ v 0 ∈ g (v 1)) ∈ Set.range P := hP ▸ (by
      have h : FunOver K fun v : Fin 2 → V ↦ g (v 1) :=
        hg.comp (F := fun v : Fin 2 → V ↦ ![v 1]) (.vecCons (.proj 1) .vecEmpty)
      exact PredOver.app₂ (P := fun x y ↦ x ∈ y) (by show_definable) (.proj 0) h)
    have h₃ : trace (Q (k + 1)) c ∈ X := hc' (k + 1) ▸ (s (k + 1)).2.2
    have h₄ : CompIn X fun n : ℕ ↦ 2 * n + 1 := hX.compIn Primrec.nat_double_succ.to_comp
    refine hX.mem_iff_compIn.mpr ((hX.comp (hX.mem_iff_compIn.mp h₃) h₄).of_eq fun n ↦ ?_)
    rw [decide_eq_decide, hQ, two_mul_add_one_mem_trace_joinRel, mem_trace, hk]
    rfl

end P0030
