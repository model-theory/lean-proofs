module

public import Formalized.Common.GenericJets.Defs
import TauCeti.Data.Set.Lattice

/-!
# Internal sets of hyperreal numbers

A set `S` of families `v : β → ℝ*` is *internal* if there are sets `R n` of families of real numbers
such that `v ∈ S` if and only if `v n ∈ R n` for almost all `n`, where `v` is the class of the
sequence `v n`. In the same way one defines internal functions with values in `ℝ*`. If `β` is
infinite, then the definition makes sense only for sets for which the choice of the representatives
does not matter; all sets that are defined by conditions on finitely many coordinates are of this
kind.

Internal sets are closed under the Boolean operations, projections and substitutions. So the sets
that are defined by formulas with arbitrary internal functions and relations are internal. In this
way internal sets are used in place of first-order formulas over the real numbers.

Three facts are used about internal sets.

* Countably many internal sets with the finite intersection property have a common element
  (`IsInternal.exists_mem_of_countable`). So an internal set that is countable is finite
  (`IsInternal.finite_of_countable`).
* On the way from a point `u` to the right one can determine where an internal set of hyperreal
  numbers ends (`exists_first_exit_right`), and in the same way to the left.
* Bounded internal sets are compact in the following sense: if `e` is a limit of first coordinates
  of points of the set, then it is the first coordinate of a limit point (`exists_limit_point`).
-/

@[expose] public section

open Filter Set

noncomputable section

namespace GenericJets

variable {β γ ι : Type*}

/-- Internal sets of families of hyperreal numbers. -/
def IsInternal (S : Set (β → ℝ*)) : Prop :=
  ∃ R : ℕ → Set (β → ℝ), ∀ u : β → ℕ → ℝ,
    (fun b => Hyperreal.ofSeq (u b)) ∈ S ↔ ∀ᶠ n in hyperfilter ℕ, (fun b => u b n) ∈ R n

/-- Internal functions on families of hyperreal numbers. -/
def IsInternalFun (g : (β → ℝ*) → ℝ*) : Prop :=
  ∃ G : ℕ → (β → ℝ) → ℝ, ∀ u : β → ℕ → ℝ,
    g (fun b => Hyperreal.ofSeq (u b)) = Hyperreal.ofSeq fun n => G n fun b => u b n

/-! ### Internal functions -/

theorem isInternalFun_const (a : ℝ*) : IsInternalFun fun _ : β → ℝ* => a := by
  obtain ⟨s, rfl⟩ := Hyperreal.ofSeq_surjective a
  exact ⟨fun n _ => s n, fun _ => rfl⟩

theorem isInternalFun_apply (b : β) : IsInternalFun fun v : β → ℝ* => v b :=
  ⟨fun _ x => x b, fun _ => rfl⟩

theorem IsInternalFun.add {g g' : (β → ℝ*) → ℝ*} (hg : IsInternalFun g) (hg' : IsInternalFun g') :
    IsInternalFun fun v => g v + g' v := by
  obtain ⟨G, hG⟩ := hg
  obtain ⟨G', hG'⟩ := hg'
  exact ⟨fun n x => G n x + G' n x, fun u => congrArg₂ (· + ·) (hG u) (hG' u)⟩

theorem IsInternalFun.sub {g g' : (β → ℝ*) → ℝ*} (hg : IsInternalFun g) (hg' : IsInternalFun g') :
    IsInternalFun fun v => g v - g' v := by
  obtain ⟨G, hG⟩ := hg
  obtain ⟨G', hG'⟩ := hg'
  exact ⟨fun n x => G n x - G' n x, fun u => congrArg₂ (· - ·) (hG u) (hG' u)⟩

theorem IsInternalFun.mul {g g' : (β → ℝ*) → ℝ*} (hg : IsInternalFun g) (hg' : IsInternalFun g') :
    IsInternalFun fun v => g v * g' v := by
  obtain ⟨G, hG⟩ := hg
  obtain ⟨G', hG'⟩ := hg'
  exact ⟨fun n x => G n x * G' n x, fun u => congrArg₂ (· * ·) (hG u) (hG' u)⟩

theorem IsInternalFun.zpow {g : (β → ℝ*) → ℝ*} (hg : IsInternalFun g) (k : ℤ) :
    IsInternalFun fun v => g v ^ k := by
  obtain ⟨G, hG⟩ := hg
  exact ⟨fun n x => G n x ^ k, fun u => congrArg (· ^ k) (hG u)⟩

theorem IsInternalFun.abs {g : (β → ℝ*) → ℝ*} (hg : IsInternalFun g) :
    IsInternalFun fun v => |g v| := by
  obtain ⟨G, hG⟩ := hg
  exact ⟨fun n x => |G n x|, fun u => congrArg (|·|) (hG u)⟩

theorem IsInternalFun.star {g : (β → ℝ*) → ℝ*} (hg : IsInternalFun g) (f : ℝ → ℝ) :
    IsInternalFun fun v => GenericJets.star f (g v) := by
  obtain ⟨G, hG⟩ := hg
  exact ⟨fun n x => f (G n x), fun u => congrArg (GenericJets.star f) (hG u)⟩

/-- Polynomials with hyperreal coefficients in internal functions are internal. -/
theorem IsInternalFun.eval₂ {k V : Type*} [CommRing k] (φ : k →+* ℝ*) {g : V → (β → ℝ*) → ℝ*}
    (hg : ∀ w, IsInternalFun (g w)) (G : MvPolynomial V k) :
    IsInternalFun fun v => MvPolynomial.eval₂Hom φ (fun w => g w v) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simpa using isInternalFun_const (φ a)
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p w hp => simpa only [map_mul, MvPolynomial.eval₂Hom_X'] using hp.mul (hg w)

/-! ### Internal sets -/

theorem IsInternalFun.setOf_eq {g g' : (β → ℝ*) → ℝ*} (hg : IsInternalFun g)
    (hg' : IsInternalFun g') : IsInternal {v | g v = g' v} := by
  obtain ⟨G, hG⟩ := hg
  obtain ⟨G', hG'⟩ := hg'
  refine ⟨fun n => {x | G n x = G' n x}, fun u => ?_⟩
  rw [mem_ofPred_eq, hG, hG']
  exact Germ.coe_eq

theorem IsInternalFun.setOf_lt {g g' : (β → ℝ*) → ℝ*} (hg : IsInternalFun g)
    (hg' : IsInternalFun g') : IsInternal {v | g v < g' v} := by
  obtain ⟨G, hG⟩ := hg
  obtain ⟨G', hG'⟩ := hg'
  refine ⟨fun n => {x | G n x < G' n x}, fun u => ?_⟩
  rw [mem_ofPred_eq, hG, hG']
  exact Hyperreal.ofSeq_lt_ofSeq

theorem IsInternal.compl {S : Set (β → ℝ*)} (hS : IsInternal S) : IsInternal Sᶜ := by
  obtain ⟨R, hR⟩ := hS
  exact ⟨fun n => (R n)ᶜ, fun u => (not_congr (hR u)).trans Ultrafilter.eventually_not.symm⟩

theorem IsInternal.inter {S T : Set (β → ℝ*)} (hS : IsInternal S) (hT : IsInternal T) :
    IsInternal (S ∩ T) := by
  obtain ⟨R, hR⟩ := hS
  obtain ⟨Q, hQ⟩ := hT
  exact ⟨fun n => R n ∩ Q n, fun u => (and_congr (hR u) (hQ u)).trans eventually_and.symm⟩

theorem IsInternal.union {S T : Set (β → ℝ*)} (hS : IsInternal S) (hT : IsInternal T) :
    IsInternal (S ∪ T) := by
  obtain ⟨R, hR⟩ := hS
  obtain ⟨Q, hQ⟩ := hT
  exact ⟨fun n => R n ∪ Q n, fun u => (or_congr (hR u) (hQ u)).trans
    Ultrafilter.eventually_or.symm⟩

theorem isInternal_iInter [Finite ι] {S : ι → Set (β → ℝ*)} (hS : ∀ i, IsInternal (S i)) :
    IsInternal (⋂ i, S i) := by
  choose R hR using hS
  refine ⟨fun n => ⋂ i, R i n, fun u => ?_⟩
  simp only [mem_iInter, hR, eventually_all]

/-- A condition `p` that does not depend on the family. -/
theorem IsInternal.imp {S : Set (β → ℝ*)} (hS : IsInternal S) (p : Prop) :
    IsInternal {v | p → v ∈ S} := by
  by_cases h : p
  · convert hS using 1
    exact Set.ext fun v => ⟨fun h1 => h1 h, fun h1 _ => h1⟩
  · convert hS.union hS.compl using 1
    exact Set.ext fun v => ⟨fun _ => em _, fun _ h1 => absurd h1 h⟩

/-- Substitution of internal functions. -/
theorem IsInternal.preimage {S : Set (γ → ℝ*)} (hS : IsInternal S) {g : γ → (β → ℝ*) → ℝ*}
    (hg : ∀ d, IsInternalFun (g d)) : IsInternal {v : β → ℝ* | (fun d => g d v) ∈ S} := by
  obtain ⟨R, hR⟩ := hS
  choose G hG using hg
  refine ⟨fun n => {x | (fun d => G d n x) ∈ R n}, fun u => ?_⟩
  simp only [mem_ofPred_eq, hG, hR]

/-- Projections of internal sets are internal. -/
theorem IsInternal.exists {S : Set (β ⊕ γ → ℝ*)} (hS : IsInternal S) :
    IsInternal {v : β → ℝ* | ∃ w : γ → ℝ*, Sum.elim v w ∈ S} := by
  obtain ⟨R, hR⟩ := hS
  have key (u : β → ℕ → ℝ) (y : γ → ℕ → ℝ) :
      Sum.elim (fun b => Hyperreal.ofSeq (u b)) (fun c => Hyperreal.ofSeq (y c)) ∈ S ↔
        ∀ᶠ n in hyperfilter ℕ, Sum.elim (fun b => u b n) (fun c => y c n) ∈ R n := by
    have h (n : ℕ) : Sum.elim (fun b => u b n) (fun c => y c n) = fun i => Sum.elim u y i n :=
      funext fun i => by cases i <;> rfl
    simp only [h, ← hR]
    exact iff_of_eq (congrArg (· ∈ S) (funext fun i => by cases i <;> rfl))
  refine ⟨fun n => {x | ∃ z, Sum.elim x z ∈ R n}, fun u => ⟨fun ⟨w, hw⟩ => ?_, fun h => ?_⟩⟩
  · choose y hy using fun c => Hyperreal.ofSeq_surjective (w c)
    obtain rfl : (fun c => Hyperreal.ofSeq (y c)) = w := funext hy
    exact ((key u y).1 hw).mono fun n hn => ⟨_, hn⟩
  · obtain ⟨y, hy⟩ := Eventually.choice h
    exact ⟨_, (key u fun c n => y n c).2 hy⟩

/-! ### Saturation -/

/-- Countable saturation: countably many internal sets such that any finitely many of them have a
common element have a common element. -/
theorem IsInternal.exists_mem_of_countable [Countable ι] {S : ι → Set (β → ℝ*)}
    (hS : ∀ i, IsInternal (S i)) (h : ∀ s : Finset ι, ∃ v, ∀ i ∈ s, v ∈ S i) :
    ∃ v, ∀ i, v ∈ S i := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, fun i => hι.elim i⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  choose R hR using hS
  -- For all `k ≤ n`: if `R (e 0) n, …, R (e k) n` have a common element, then `y n ∈ R (e k) n`.
  obtain ⟨y, hy⟩ := TauCeti.exists_forall_of_antitone (J := fun k : ℕ => Ici k)
    (fun _ _ h => Ici_subset_Ici.2 h)
    (eq_empty_iff_forall_notMem.2 fun n hn => (Nat.lt_succ_self n).not_ge (mem_iInter.1 hn (n + 1)))
    (Y := fun _ => β → ℝ) fun k n x => x ∈ R (e k) n
  refine ⟨fun b => Hyperreal.ofSeq fun n => y n b, he.forall.2 fun k => (hR _ _).2 ?_⟩
  have h1 : ∀ᶠ n in hyperfilter ℕ, ∃ x, ∀ j ≤ k, x ∈ R (e j) n := by
    obtain ⟨v, hv⟩ := h ((Finset.range (k + 1)).image e)
    choose u hu using fun b => Hyperreal.ofSeq_surjective (v b)
    obtain rfl : (fun b => Hyperreal.ofSeq (u b)) = v := funext hu
    have h2 : ∀ j ∈ Iic k, ∀ᶠ n in hyperfilter ℕ, (fun b => u b n) ∈ R (e j) n := fun j hj =>
      (hR _ _).1 (hv _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_le hj))))
    exact ((eventually_all_finite (finite_Iic k)).2 h2).mono fun n hn => ⟨_, hn⟩
  exact (h1.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop k))).mono fun n hn =>
    hy k n hn.2 hn.1

/-- A countable internal set of finite tuples is finite. -/
theorem IsInternal.finite_of_countable [Finite β] {S : Set (β → ℝ*)} (hS : IsInternal S)
    (h : S.Countable) : S.Finite := by
  classical
  by_contra hinf
  have := h.to_subtype
  -- The sets `S` and `{v | v ≠ s}`, for `s ∈ S`, have no common element. But any finitely many of
  -- them have one, because `S` is infinite.
  let K : Option S → Set (β → ℝ*) := fun o => o.elim S fun s => {s.1}ᶜ
  have hK (o : Option S) : IsInternal (K o) := by
    cases o with
    | none => exact hS
    | some s =>
      have h1 : ({s.1} : Set (β → ℝ*)) = ⋂ b, {v | v b = s.1 b} := by
        ext v
        simp [funext_iff]
      change IsInternal ({s.1}ᶜ)
      rw [h1]
      exact (isInternal_iInter fun b =>
        (isInternalFun_apply b).setOf_eq (isInternalFun_const _)).compl
  obtain ⟨v, hv⟩ := IsInternal.exists_mem_of_countable hK fun t => by
    obtain ⟨v, hvS, hv⟩ := Set.Infinite.exists_notMem_finset hinf
      (t.eraseNone.image Subtype.val)
    refine ⟨v, fun o ho => ?_⟩
    cases o with
    | none => exact hvS
    | some s => exact fun h1 => hv (Finset.mem_image.2 ⟨s, Finset.mem_eraseNone.2 ho, h1.symm⟩)
  exact hv (some ⟨v, hv none⟩) rfl

/-! ### Internal sets of numbers -/

/-- An internal set of numbers, described by sequences of real numbers. -/
theorem IsInternal.exists_ofSeq_mem_iff {E : Set ℝ*}
    (hE : IsInternal {v : Unit → ℝ* | v () ∈ E}) :
    ∃ A : ℕ → Set ℝ, ∀ s : ℕ → ℝ, Hyperreal.ofSeq s ∈ E ↔ ∀ᶠ n in hyperfilter ℕ, s n ∈ A n := by
  obtain ⟨R, hR⟩ := hE
  exact ⟨fun n => {x | (fun _ => x) ∈ R n}, fun s => hR fun _ => s⟩

/-- The first point to the right of `a` where a set `A` of real numbers ends. -/
theorem exists_first_exit_right_real {A : Set ℝ} {a b : ℝ} (hab : a ≤ b) (hb : b ∉ A) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ (∀ s, a ≤ s → s < t → s ∈ A) ∧
      ∀ δ > 0, ∃ s, t ≤ s ∧ s < t + δ ∧ s ∉ A := by
  have hbdd : BddBelow {s | a ≤ s ∧ s ∉ A} := ⟨a, fun s hs => hs.1⟩
  have hne : {s | a ≤ s ∧ s ∉ A}.Nonempty := ⟨b, hab, hb⟩
  refine ⟨sInf {s | a ≤ s ∧ s ∉ A}, le_csInf hne fun s hs => hs.1, csInf_le hbdd ⟨hab, hb⟩,
    fun s has hs => ?_, fun δ hδ => ?_⟩
  · by_contra h
    exact (csInf_le hbdd ⟨has, h⟩).not_gt hs
  · obtain ⟨s, hs, hsδ⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hδ)
    exact ⟨s, csInf_le hbdd hs, hsδ, hs.2⟩

/-- The first point to the right of `u` where the internal set `E` ends. -/
theorem exists_first_exit_right {E : Set ℝ*} (hE : IsInternal {v : Unit → ℝ* | v () ∈ E})
    {u w : ℝ*} (huw : u ≤ w) (hw : w ∉ E) :
    ∃ t, u ≤ t ∧ t ≤ w ∧ (∀ s, u ≤ s → s < t → s ∈ E) ∧
      ∀ δ > 0, ∃ s, t ≤ s ∧ s < t + δ ∧ s ∉ E := by
  obtain ⟨A, hA⟩ := hE.exists_ofSeq_mem_iff
  obtain ⟨a, rfl⟩ := Hyperreal.ofSeq_surjective u
  obtain ⟨b, rfl⟩ := Hyperreal.ofSeq_surjective w
  rw [hA, ← Ultrafilter.eventually_not] at hw
  obtain ⟨t, ht⟩ := Eventually.choice (((Hyperreal.ofSeq_le_ofSeq.1 huw).and hw).mono
    fun n hn => exists_first_exit_right_real hn.1 hn.2)
  refine ⟨Hyperreal.ofSeq t, Hyperreal.ofSeq_le_ofSeq.2 (ht.mono fun n hn => hn.1),
    Hyperreal.ofSeq_le_ofSeq.2 (ht.mono fun n hn => hn.2.1), fun s h1 h2 => ?_, fun δ hδ => ?_⟩
  · obtain ⟨s, rfl⟩ := Hyperreal.ofSeq_surjective s
    exact (hA s).2 ((ht.and ((Hyperreal.ofSeq_le_ofSeq.1 h1).and
      (Hyperreal.ofSeq_lt_ofSeq.1 h2))).mono fun n hn => hn.1.2.2.1 _ hn.2.1 hn.2.2)
  · obtain ⟨d, rfl⟩ := Hyperreal.ofSeq_surjective δ
    obtain ⟨s, hs⟩ := Eventually.choice ((ht.and (Germ.coe_pos.1 hδ)).mono
      fun n hn => hn.1.2.2.2 _ hn.2)
    refine ⟨Hyperreal.ofSeq s, Hyperreal.ofSeq_le_ofSeq.2 (hs.mono fun n hn => hn.1),
      Hyperreal.ofSeq_lt_ofSeq.2 (hs.mono fun n hn => hn.2.1), ?_⟩
    rw [hA, ← Ultrafilter.eventually_not]
    exact hs.mono fun n hn => hn.2.2

/-- The first point to the left of `u` where the internal set `E` ends. -/
theorem exists_first_exit_left {E : Set ℝ*} (hE : IsInternal {v : Unit → ℝ* | v () ∈ E})
    {u w : ℝ*} (hwu : w ≤ u) (hw : w ∉ E) :
    ∃ t, w ≤ t ∧ t ≤ u ∧ (∀ s, t < s → s ≤ u → s ∈ E) ∧
      ∀ δ > 0, ∃ s, t - δ < s ∧ s ≤ t ∧ s ∉ E := by
  have hE' : IsInternal {v : Unit → ℝ* | v () ∈ {x | -x ∈ E}} := by
    simpa only [zero_sub, mem_ofPred_eq] using hE.preimage (g := fun _ v => 0 - v ()) fun _ =>
      (isInternalFun_const 0).sub (isInternalFun_apply ())
  obtain ⟨t, h1, h2, h3, h4⟩ := exists_first_exit_right hE' (neg_le_neg hwu)
    (show ¬ - -w ∈ E by rwa [neg_neg])
  refine ⟨-t, le_neg.1 h2, neg_le.1 h1, fun s hs hsu => ?_, fun δ hδ => ?_⟩
  · simpa using h3 (-s) (neg_le_neg hsu) (neg_lt.1 hs)
  · obtain ⟨s, hs1, hs2, hs3⟩ := h4 δ hδ
    exact ⟨-s, by linarith, by linarith, hs3⟩

/-- Let `A` be a set of pairs `(X, q)`, where `X` is a real number and `q` lies in a fixed box in
`ℝⁿ`. If `e` is a limit of the first coordinates `X`, then some `(e, q₀)` is a limit of points of
`A`. -/
theorem exists_limit_point_real {n : ℕ} {A : Set (Option (Fin n) → ℝ)} {lo hi : Fin n → ℝ}
    (hbox : ∀ x ∈ A, ∀ l, lo l ≤ x (some l) ∧ x (some l) ≤ hi l) {e : ℝ}
    (he : ∀ δ > 0, ∃ x ∈ A, |x none - e| < δ) :
    ∃ q₀ : Fin n → ℝ, (∀ l, lo l ≤ q₀ l ∧ q₀ l ≤ hi l) ∧
      ∀ δ > 0, ∃ x ∈ A, |x none - e| < δ ∧ ∀ l, |x (some l) - q₀ l| < δ := by
  choose x hxA hxe using fun k : ℕ => he (1 / (k + 1)) Nat.one_div_pos_of_nat
  obtain ⟨q₀, hq₀, φ, hφ, hlim⟩ := (isCompact_Icc (a := lo) (b := hi)).tendsto_subseq
    (x := fun k l => x k (some l))
    fun k => ⟨fun l => (hbox _ (hxA k) l).1, fun l => (hbox _ (hxA k) l).2⟩
  refine ⟨q₀, fun l => ⟨hq₀.1 l, hq₀.2 l⟩, fun δ hδ => ?_⟩
  have h1 : ∀ᶠ k in atTop, ∀ l, |x (φ k) (some l) - q₀ l| < δ := eventually_all.2 fun l =>
    (tendsto_pi_nhds.1 hlim l).eventually (Metric.ball_mem_nhds _ hδ)
  have h2 : ∀ᶠ k in atTop, 1 / ((φ k : ℝ) + 1) < δ :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hδ)
  obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
  exact ⟨x (φ k), hxA _, (hxe _).trans hk2, hk1⟩

/-- Let `S` be an internal set of pairs `(X, q)`, where `q` lies in a fixed box. If `e` is a limit
of the first coordinates `X`, then some `(e, q₀)` is a limit of points of `S`. -/
theorem exists_limit_point {n : ℕ} {S : Set (Option (Fin n) → ℝ*)} (hS : IsInternal S)
    {lo hi : Fin n → ℝ*} (hbox : ∀ v ∈ S, ∀ l, lo l ≤ v (some l) ∧ v (some l) ≤ hi l) {e : ℝ*}
    (he : ∀ δ > 0, ∃ v ∈ S, |v none - e| < δ) :
    ∃ q₀ : Fin n → ℝ*, (∀ l, lo l ≤ q₀ l ∧ q₀ l ≤ hi l) ∧
      ∀ δ > 0, ∃ v ∈ S, |v none - e| < δ ∧ ∀ l, |v (some l) - q₀ l| < δ := by
  obtain ⟨R, hR⟩ := hS
  obtain ⟨e, rfl⟩ := Hyperreal.ofSeq_surjective e
  choose a ha using fun l => Hyperreal.ofSeq_surjective (lo l)
  choose b hb using fun l => Hyperreal.ofSeq_surjective (hi l)
  obtain rfl : (fun l => Hyperreal.ofSeq (a l)) = lo := funext ha
  obtain rfl : (fun l => Hyperreal.ofSeq (b l)) = hi := funext hb
  -- The part of `R m` in the box number `m`.
  let A (m : ℕ) : Set (Option (Fin n) → ℝ) :=
    {x | x ∈ R m ∧ ∀ l, a l m ≤ x (some l) ∧ x (some l) ≤ b l m}
  have hA (u : Option (Fin n) → ℕ → ℝ) : (fun i => Hyperreal.ofSeq (u i)) ∈ S ↔
      ∀ᶠ m in hyperfilter ℕ, (fun i => u i m) ∈ A m := by
    simp only [A, mem_ofPred_eq, eventually_and, eventually_all, ← hR,
      ← Hyperreal.ofSeq_le_ofSeq]
    exact ⟨fun h => ⟨h, hbox _ h⟩, fun h => h.1⟩
  have hgood : ∀ᶠ m in hyperfilter ℕ, ∀ δ > 0, ∃ x ∈ A m, |x none - e m| < δ := by
    by_contra h
    rw [← Ultrafilter.eventually_not] at h
    push Not at h
    obtain ⟨d, hd⟩ := Eventually.choice h
    obtain ⟨v, hvS, hv⟩ := he (Hyperreal.ofSeq d) (Germ.coe_pos.2 (hd.mono fun m hm => hm.1))
    choose u hu using fun i => Hyperreal.ofSeq_surjective (v i)
    obtain rfl : (fun i => Hyperreal.ofSeq (u i)) = v := funext hu
    obtain ⟨m, h1, h2, h3⟩ :=
      (hd.and (((hA u).1 hvS).and (Hyperreal.ofSeq_lt_ofSeq.1 hv))).exists
    exact (h1.2 _ h2).not_gt h3
  obtain ⟨q, hq⟩ := Eventually.choice
    (hgood.mono fun m hm => exists_limit_point_real (A := A m) (fun x hx => hx.2) hm)
  refine ⟨fun l => Hyperreal.ofSeq fun m => q m l, fun l =>
    ⟨Hyperreal.ofSeq_le_ofSeq.2 (hq.mono fun m hm => (hm.1 l).1),
      Hyperreal.ofSeq_le_ofSeq.2 (hq.mono fun m hm => (hm.1 l).2)⟩, fun δ hδ => ?_⟩
  obtain ⟨d, rfl⟩ := Hyperreal.ofSeq_surjective δ
  obtain ⟨y, hy⟩ := Eventually.choice ((hq.and (Germ.coe_pos.1 hδ)).mono
    fun m hm => hm.1.2 _ hm.2)
  exact ⟨fun i => Hyperreal.ofSeq fun m => y m i, (hA _).2 (hy.mono fun m hm => hm.1),
    Hyperreal.ofSeq_lt_ofSeq.2 (hy.mono fun m hm => hm.2.1),
    fun l => Hyperreal.ofSeq_lt_ofSeq.2 (hy.mono fun m hm => hm.2.2 l)⟩

end GenericJets
