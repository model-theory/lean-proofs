module

public import Formalized.P0092.Main.Candidate
public import Formalized.P0092.Step

/-!
# P0092: splitting all leaves of an internal stage

Let `S` be a good internal stage, and let `σ` be an internal function whose values are at most
`n ^ 2`. By `P0092.exists_split_all` some good extension of `S` splits all leaves by `σ`. We show
that there is also an internal extension with this property
(`P0092.Main.exists_split_internal`).

We keep the finite set of the new leaves, the map to the leaves of `S`, and the set of the leaves
that have the width of the leaf above them. The endpoints, the lengths and the other widths are
taken from a candidate, that is, from a finite list of numbers which are at most `n ^ 2`. The new
set of tuples consists of *all* tuples in the new box that satisfy the two conditions
(`P0092.Main.Keep`). For the numbers of the given extension this set contains the given set of
tuples, and so its density is large. Hence the best candidate has a large density as well, and there
is an internal sequence of best candidates (`P0092.Main.exists_best`).
-/

@[expose] public section

open Filter Finset

namespace P0092.Main

set_option linter.concreteInstances false

variable [Models] {m : ℕ}

/-- The box of all tuples whose entries lie in the intervals of the candidate `z`. -/
noncomputable def zbox (E' : Finset ℕ) (z : List ℕ) : Finset (ℕ →₀ ℕ) :=
  E'.finsupp fun c => Ico (zlo z c) (zlo z c + zlen z c)

omit [Models] in
theorem card_zbox (E' : Finset ℕ) (z : List ℕ) : #(zbox E' z) = ∏ c ∈ E', zlen z c := by
  simp [zbox, card_finsupp]

/-- The two conditions on a tuple `x`: the condition on sections, and the condition on splitting for
all leaves `e` and all choices `f` of different leaves for the other variables of `σ`. -/
def Keep (S : Stage) (E' : Finset ℕ) (π : ℕ → ℕ) (σ : ℕ → ℕ → (Fin m → ℕ) → ℕ) (n : ℕ)
    (z : List ℕ) (x : ℕ →₀ ℕ) : Prop :=
  SectAt S E' π n x ∧ ∀ e ∈ S.E, ∀ f : Fin m → ℕ, (∀ l, f l ∈ E' ∧ π (f l) ≠ e) →
    Function.Injective (π ∘ f) → SplitAt S E' π σ n z e f x

variable {S : Stage} {E' D : Finset ℕ} {π : ℕ → ℕ} {J : ℕ} {σ : ℕ → ℕ → (Fin m → ℕ) → ℕ}

theorem internal_keep (hS : S.Good) (hI : IsInternal S) (hπ : ∀ c ∈ E', π c ∈ S.E)
    (hσ : IntFun fun n (l : List ℕ) => σ n (l.getD 0 0) fun i => l.getD (i + 1) 0)
    (hb : ∀ᶠ n in 𝒰, ∀ t v, t < n ^ 2 → (∀ i, v i < n ^ 2) → σ n t v ≤ n ^ 2) :
    Internal fun n (p : List ℕ × List ℕ) => Valid S E' D π J n p.1 ∧ fs p.2 ∈ zbox E' p.1 ∧
      Keep S E' π σ n p.1 (fs p.2) := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, ∀ i ∈ E', i < M :=
    ⟨E'.sup id + 1, fun i hi => Nat.lt_succ_of_le (le_sup (f := id) hi)⟩
  have h₁ : IntFun fun _ (p : List ℕ × List ℕ) => p.1 := intFun_of_computable (by comput)
  have h₂ : IntFun fun _ (p : List ℕ × List ℕ) => p.2 := intFun_of_computable (by comput)
  let F : ℕ → Finset (Fin m → ℕ) := fun e =>
    {f ∈ Fintype.piFinset fun _ : Fin m => E' | (∀ l, π (f l) ≠ e) ∧ Function.Injective (π ∘ f)}
  have hF : ∀ e f, f ∈ F e ↔ (∀ l, f l ∈ E' ∧ π (f l) ≠ e) ∧ Function.Injective (π ∘ f) := by
    intro e f
    simp only [F, mem_filter, Fintype.mem_piFinset, forall_and, and_assoc]
  refine (((internal_valid (D := D) (J := J) hI hπ).comp_intFun h₁).and
    ((internal_mem_finsupp E' (fun c _ => h₁.zlo c) (fun c _ => (h₁.zlo c).add (h₁.zlen c))
      h₂).and ((internal_sectAt hI E' π h₂).and (Internal.forall_finset S.E fun e he =>
        Internal.forall_finset (F e) fun f _ =>
          internal_splitB (E' := E') (π := π) hI he hσ M f)))).congr ?_
  filter_upwards [(eventually_all_finset S.E).2 hS.le, hb] with n hn hbn ⟨z, l⟩
  refine and_congr_right fun hz => and_congr_right fun hl => and_congr_right fun _ => ?_
  have hlt : ∀ c ∈ E', fs l c < n ^ 2 := fun c hc =>
    (mem_Ico.1 ((mem_finsupp_iff.1 hl).2 c hc)).2.trans_le (hz c hc).2.1
  refine forall_congr' fun e => forall_congr' fun he => forall_congr' fun f => ?_
  rw [hF, and_imp]
  refine forall_congr' fun hf => forall_congr' fun _ => (splitAt_iff hM (hn e he) ?_ ?_).symm
  · rintro c hc rfl
    exact (hz c hc).2.2.2.1
  · exact fun c hc => hbn _ _ (hlt c hc) fun l => hlt _ (hf l).1

/-- A list of numbers from three functions: `lo`, `len` and `W` give the entries that belong to the
leaves in `E'`, and the other entries are `0`. -/
def candidate (E' : Finset ℕ) (M : ℕ) (lo len W : ℕ → ℕ) : List ℕ :=
  (List.range (3 * M)).map fun j => if j / 3 ∈ E' then
    (if j % 3 = 0 then lo (j / 3) else if j % 3 = 1 then len (j / 3) else W (j / 3)) else 0

omit [Models] in
theorem candidate_apply {M : ℕ} {lo len W : ℕ → ℕ} {c : ℕ} (hc : c ∈ E') (hM : c < M) :
    zlo (candidate E' M lo len W) c = lo c ∧ zlen (candidate E' M lo len W) c = len c ∧
      zwid (candidate E' M lo len W) c = W c := by
  have h₀ : 3 * c < 3 * M := by omega
  have h₁ : 3 * c + 1 < 3 * M := by omega
  have h₂ : 3 * c + 2 < 3 * M := by omega
  have h₃ : (3 * c + 1) / 3 = c := by omega
  have h₄ : (3 * c + 2) / 3 = c := by omega
  have h₅ : (3 * c + 1) % 3 = 1 := by omega
  have h₆ : (3 * c + 2) % 3 = 2 := by omega
  simp [zlo, zlen, zwid, candidate, List.getD, h₀, h₁, h₂, h₃, h₄, h₅, h₆, hc]

omit [Models] in
theorem candidate_mem {M N : ℕ} {lo len W : ℕ → ℕ} (hN : 0 < N)
    (h : ∀ c ∈ E', lo c < N ∧ len c < N ∧ W c < N) :
    candidate E' M lo len W ∈ tuples N (3 * M) := by
  refine mem_tuples.2 ⟨by simp [candidate], fun a ha => ?_⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
  split_ifs with h₁ h₂ h₃
  exacts [(h _ h₁).1, (h _ h₁).2.1, (h _ h₁).2.2, hN]

omit [Models] in
/-- The condition on the gap between the length `L` and the width `W` of a leaf, with real powers
and with natural numbers. -/
theorem rpow_mul_le_iff {n W L J : ℕ} (hJ : J ≠ 0) :
    (n : ℝ) ^ (1 / J : ℝ) * W ≤ L ↔ n * W ^ J ≤ L ^ J := by
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) hJ, mul_pow, one_div,
    Real.rpow_inv_natCast_pow (by positivity) hJ]
  exact_mod_cast Iff.rfl

/-- There is an exponent `J` that works for the gaps of all leaves of a good stage. -/
theorem exists_exponent {S : Stage} (hS : S.Good) : ∃ J : ℕ, J ≠ 0 ∧
    ∀ᶠ n in 𝒰, ∀ c ∈ S.E, n * S.W c n ^ J ≤ S.len c n ^ J := by
  choose! ε hε hgap using hS.gap
  obtain ⟨J, hJ⟩ := exists_nat_gt (∑ c ∈ S.E, 1 / ε c)
  refine ⟨J + 1, J.succ_ne_zero, (eventually_all_finset S.E).2 fun c hc => ?_⟩
  have h₁ : 1 / ε c ≤ J :=
    (single_le_sum (fun c hc => (one_div_pos.2 (hε c hc)).le) hc).trans hJ.le
  have h₂ : 1 / ((J + 1 : ℕ) : ℝ) ≤ ε c := by
    rw [one_div_le (by positivity) (hε c hc)]
    push_cast
    linarith
  filter_upwards [hgap c hc, eventually_ge 1] with n hn h1
  refine (rpow_mul_le_iff J.succ_ne_zero).1 (le_trans ?_ hn)
  gcongr
  exact_mod_cast h1

/-- **Splitting all leaves internally.** Let `S` be a good internal stage, and let `σ` be an
internal function whose values are at most `n ^ 2`. Then `S` has a good internal extension with the
properties in `P0092.exists_split_all`: every leaf is split by `σ` for all choices of leaves for the
other variables of `σ` that lie below different leaves, and into at least two leaves with the same
width. -/
theorem exists_split_internal (hS : S.Good) (hI : IsInternal S)
    (hσ : IntFun fun n (l : List ℕ) => σ n (l.getD 0 0) fun i => l.getD (i + 1) 0)
    (hb : ∀ᶠ n in 𝒰, ∀ t v, t < n ^ 2 → (∀ i, v i < n ^ 2) → σ n t v ≤ n ^ 2) :
    ∃ (π : ℕ → ℕ) (S' : Stage), S'.Good ∧ IsInternal S' ∧ Ext S π S' ∧ ∀ e ∈ S.E,
      TwoWide S π S' e ∧ ∀ f : Fin m → ℕ, (∀ l, f l ∈ S'.E ∧ π (f l) ≠ e) →
        Function.Injective (π ∘ f) → Splits S π S' e σ f := by
  classical
  obtain ⟨π, S', hS', hx, hsp⟩ := exists_split_all hS σ
  obtain ⟨M, hM⟩ : ∃ M, ∀ i ∈ S'.E, i < M :=
    ⟨S'.E.sup id + 1, fun i hi => Nat.lt_succ_of_le (le_sup (f := id) hi)⟩
  obtain ⟨J, hJ0, hJ⟩ := exists_exponent hS'
  let D : Finset ℕ := {c ∈ S'.E | S'.W c = S.W (π c)}
  have hD : ∀ c ∈ S'.E, S'.W c = S.W (π c) → c ∈ D := fun c hc h => mem_filter.2 ⟨hc, h⟩
  let V : ℕ → List ℕ → Prop := Valid S S'.E D π J
  -- the candidate that comes from the given extension
  let z₀ : ℕ → List ℕ := fun n => candidate S'.E M (S'.lo · n) (S'.len · n) (S'.W · n)
  have hz₀ : ∀ n, ∀ c ∈ S'.E, zlo (z₀ n) c = S'.lo c n ∧ zlen (z₀ n) c = S'.len c n ∧
      zwid (z₀ n) c = S'.W c n := fun n c hc => candidate_apply hc (hM c hc)
  have hV₀ : ∀ᶠ n in 𝒰, z₀ n ∈ tuples (n ^ 2 + 1) (3 * M) ∧ V n (z₀ n) := by
    filter_upwards [(eventually_all_finset S'.E).2 hS'.pos, (eventually_all_finset S'.E).2 hS'.le,
      (eventually_all_finset S'.E).2 hS'.top, hJ, (eventually_all_finset S'.E).2 hx.lo_le,
      (eventually_all_finset S'.E).2 hx.hi_le] with n h₁ h₂ h₃ h₄ h₅ h₆
    have hnn : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
    refine ⟨candidate_mem (Nat.succ_pos _) fun c hc => ?_, fun c hc => ?_⟩
    · have h₇ : S'.lo c n + S'.len c n ≤ n ^ 2 := h₃ c hc
      have := h₂ c hc
      omega
    · obtain ⟨e₁, e₂, e₃⟩ := hz₀ n c hc
      rw [e₁, e₂, e₃]
      exact ⟨⟨h₁ c hc, h₂ c hc⟩, h₃ c hc, h₄ c hc, ⟨h₅ c hc, h₆ c hc⟩,
        fun h => congrFun (mem_filter.1 h).2 n⟩
  -- the number of the tuples that are kept, and the cardinality of the box
  let c : ℕ → List ℕ → ℕ := fun n z => (tuples (n ^ 2) M).countP fun l =>
    V n z ∧ fs l ∈ zbox S'.E z ∧ Keep S S'.E π σ n z (fs l)
  let w : ℕ → List ℕ → ℕ := fun _ z => ∏ c ∈ S'.E, zlen z c
  have hc : IntFun c := IntFun.countP
    (R := fun n z l => V n z ∧ fs l ∈ zbox S'.E z ∧ Keep S S'.E π σ n z (fs l))
    (internal_keep hS hI hx.maps hσ hb)
    ((intFun_index.pow (intFun_const 2)).tuples (intFun_const M))
  have hw : IntFun w := IntFun.prod S'.E fun c _ => intFun_id.zlen c
  have hcount : ∀ n z, 1 ≤ n → V n z →
      c n z = #{x ∈ zbox S'.E z | Keep S S'.E π σ n z x} := by
    intro n z hn hz
    rw [card_eq_countP (N := n ^ 2) (M := M) fun x hx => ?_]
    · refine List.countP_congr fun l _ => ?_
      simp [hz]
    · obtain ⟨hsupp, hmem⟩ := mem_finsupp_iff.1 (mem_filter.1 hx).1
      have h0 : ∀ i ∉ S'.E, x i = 0 := fun i hi =>
        Finsupp.notMem_support_iff.1 fun h => hi (hsupp h)
      refine ⟨fun i hi => h0 i fun h => absurd (hM i h) (not_lt.2 hi), fun i _ => ?_⟩
      by_cases hi : i ∈ S'.E
      · exact (mem_Ico.1 (hmem i hi)).2.trans_le (hz i hi).2.1
      · rw [h0 i hi]
        exact pow_pos hn 2
  have hw0 : ∀ᶠ n in 𝒰, ∀ z ∈ tuples (n ^ 2 + 1) (3 * M), V n z → 0 < w n z := by
    filter_upwards [eventually_ge 1] with n hn z _ hz
    refine prod_pos fun c hc => Nat.pos_of_ne_zero fun h => ?_
    have h₁ := (hz c hc).2.2.1
    rw [h, zero_pow hJ0] at h₁
    have h₂ : 0 < n * zwid z c ^ J := Nat.mul_pos hn (pow_pos (hz c hc).1.1 J)
    omega
  obtain ⟨q, hq, hbest⟩ := exists_best (L := fun n => tuples (n ^ 2 + 1) (3 * M))
    (((intFun_index.pow (intFun_const 2)).add (intFun_const 1)).tuples (intFun_const (3 * M)))
    (internal_valid hI hx.maps) hc hw hw0 (hV₀.mono fun n h => ⟨_, h⟩)
  have hqV : ∀ᶠ n in 𝒰, V n (q n) := hbest.mono fun n h => h.2.1
  -- the new stage
  let S₁ : Stage :=
    { E := S'.E
      lo := fun c n => zlo (q n) c
      len := fun c n => zlen (q n) c
      W := fun c => if c ∈ D then S.W (π c) else fun n => zwid (q n) c
      Γ := fun n => {x ∈ zbox S'.E (q n) | Keep S S'.E π σ n (q n) x} }
  have hWD : ∀ c ∈ D, S₁.W c = S.W (π c) := fun c hc => ite_eq_left hc
  have hWE : ∀ c ∈ S'.E, ∀ e, π c = e → S'.W c = S.W e → S₁.W c = S.W e := by
    rintro c hc e rfl h
    exact hWD c (hD c hc h)
  have hW₁ : ∀ᶠ n in 𝒰, ∀ c ∈ S'.E, S₁.W c n = zwid (q n) c := by
    filter_upwards [hqV] with n hn c hc
    by_cases h : c ∈ D
    · rw [hWD c h]
      exact ((hn c hc).2.2.2.2 h).symm
    · exact congrFun (ite_eq_right h) n
  -- its density is at least the density of the given extension
  have hsplit : ∀ᶠ n in 𝒰, ∀ e ∈ S.E, ∀ f ∈ Fintype.piFinset (fun _ : Fin m => S'.E),
      (∀ l, π (f l) ≠ e) → Function.Injective (π ∘ f) → ∀ φ : ℕ → ℕ, Monotone φ →
        φ (S.hi e n) ≤ φ (S.lo e n) + S.W e n → ∀ x ∈ S'.Γ n, ∃ c ∈ S'.E, π c = e ∧
          φ (S'.hi c n) ≤ φ (S'.lo c n) + S'.W c n ∧
            ¬ (φ (S'.lo c n) ≤ σ n (x c) (fun l => x (f l)) ∧
              σ n (x c) (fun l => x (f l)) < φ (S'.hi c n)) := by
    refine (eventually_all_finset _).2 fun e he => (eventually_all_finset _).2 fun f hf => ?_
    by_cases h₁ : (∀ l, π (f l) ≠ e) ∧ Function.Injective (π ∘ f)
    · exact ((hsp e he).2 f (fun l => ⟨Fintype.mem_piFinset.1 hf l, h₁.1 l⟩) h₁.2).mono
        fun n hn _ _ => hn
    · exact Eventually.of_forall fun n h₂ h₃ => absurd ⟨h₂, h₃⟩ h₁
  have hthick : Thick S₁.dens := by
    refine hS'.thick.mono ?_
    filter_upwards [hbest, hV₀, hw0, eventually_ge 1, hS'.sub, hx.sect, hsplit] with
      n hn hn₀ hwn h1 hsub hsect hspl
    have hbox₀ : zbox S'.E (z₀ n) = S'.box n := by
      ext x
      rw [zbox, Stage.box, mem_finsupp_iff, mem_finsupp_iff]
      refine and_congr_right fun _ => forall₂_congr fun c hc => ?_
      rw [(hz₀ n c hc).1, (hz₀ n c hc).2.1]
      rfl
    have hsubΓ : S'.Γ n ⊆ {x ∈ zbox S'.E (z₀ n) | Keep S S'.E π σ n (z₀ n) x} := by
      intro x hx'
      refine mem_filter.2 ⟨hbox₀ ▸ hsub hx', hsect x hx', fun e he f hf hinj φ hφ hus => ?_⟩
      obtain ⟨c, hc, hce, h₁, h₂⟩ := hspl e he f (Fintype.mem_piFinset.2 fun l => (hf l).1)
        (fun l => (hf l).2) hinj φ hφ hus x hx'
      refine ⟨c, hc, hce, ?_⟩
      rw [(hz₀ n c hc).1, (hz₀ n c hc).2.1, (hz₀ n c hc).2.2]
      exact ⟨h₁, h₂⟩
    have h₁ := hn.2.2 _ hn₀.1 hn₀.2
    have h₂ : (0 : ℝ) < w n (q n) := by exact_mod_cast hwn _ hn.1 hn.2.1
    have h₃ : (0 : ℝ) < w n (z₀ n) := by exact_mod_cast hwn _ hn₀.1 hn₀.2
    rw [hcount n _ h1 hn₀.2, hcount n _ h1 hn.2.1] at h₁
    have e₁ : #(S₁.box n) = w n (q n) := card_zbox _ _
    have e₂ : #(S'.box n) = w n (z₀ n) := hbox₀ ▸ card_zbox _ _
    rw [Stage.dens, Stage.dens, e₁, e₂, div_le_div_iff₀ h₃ h₂]
    calc (#(S'.Γ n) : ℝ) * w n (q n)
        ≤ #{x ∈ zbox S'.E (z₀ n) | Keep S S'.E π σ n (z₀ n) x} * w n (q n) := by gcongr
      _ ≤ _ := by exact_mod_cast h₁
  refine ⟨π, S₁, ⟨Eventually.of_forall fun n => filter_subset _ _, hthick, fun c hc => ?_,
    fun c hc => ?_, fun c hc => hqV.mono fun n h => (h c hc).2.1, fun c hc =>
    ⟨1 / J, by positivity, ?_⟩⟩, ⟨fun c _ => (intFun_id.zlo c).intSeq hq,
    fun c _ => (intFun_id.zlen c).intSeq hq, fun c hc => ?_, ?_⟩, ⟨hx.maps, fun e he => ?_,
    fun c hc => hqV.mono fun n h => (h c hc).2.2.2.1.1,
    fun c hc => hqV.mono fun n h => (h c hc).2.2.2.1.2,
    Eventually.of_forall fun n x hx' => (mem_filter.1 hx').2.1⟩, fun e he =>
    ⟨?_, fun f hf hinj => ?_⟩⟩
  · filter_upwards [hqV, hW₁] with n h₁ h₂
    rw [h₂ c hc]
    exact (h₁ c hc).1.1
  · filter_upwards [hqV, hW₁] with n h₁ h₂
    rw [h₂ c hc]
    exact (h₁ c hc).1.2
  · filter_upwards [hqV, hW₁] with n h₁ h₂
    rw [h₂ c hc]
    exact (rpow_mul_le_iff hJ0).2 (h₁ c hc).2.2.1
  · by_cases h : c ∈ D
    · rw [hWD c h]
      exact hI.W _ (hx.maps c hc)
    · have : S₁.W c = fun n => zwid (q n) c := ite_eq_right h
      rw [this]
      exact (intFun_id.zwid c).intSeq hq
  · refine ((internal_keep (D := D) (J := J) hS hI hx.maps hσ hb).comp_intFun
      (hq.intFun.pair intFun_id)).congr (hqV.mono fun n hn l => ?_)
    refine (and_iff_right hn).trans ?_
    simp [S₁]
  · obtain ⟨c, hc, hce, hW⟩ := hx.wide e he
    exact ⟨c, hc, hce, hWE c hc e hce hW⟩
  · obtain ⟨c, hc, c', hc', hne, hce, hce', hW, hW'⟩ := (hsp e he).1
    exact ⟨c, hc, c', hc', hne, hce, hce', hWE c hc e hce hW, hWE c' hc' e hce' hW'⟩
  · filter_upwards [hW₁] with n hn φ hφ hus x hx'
    obtain ⟨c, hc, hce, h₁, h₂⟩ := (mem_filter.1 hx').2.2 e he f hf hinj φ hφ hus
    refine ⟨c, hc, hce, ?_, h₂⟩
    rw [hn c hc]
    exact h₁

end P0092.Main
