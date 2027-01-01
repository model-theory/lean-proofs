module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Countable
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Extension of maps that preserve divisibility

Let `R` be an abelian torsion group. We consider isomorphisms between subgroups of `R` that preserve
divisibility in `R` by all natural numbers, given by their graphs (`OAG.PreservesDivisibility`). If
`R` has a weak saturation property (`OAG.DivisibilitySaturated`), then every isomorphism of this
kind between countable subgroups extends to every larger countable subgroup
(`OAG.PreservesDivisibility.exists_extension`).

The proof is the one that Kaplansky used for Ulm's theorem: one adjoins one element `x` with
`ℓ • x` in the domain at a time, `ℓ` a prime, and looks for an image such that the exponents of
`ℓ` are right in the whole coset of `x`.
-/

@[expose] public section

namespace OAG

variable {R : Type*} [AddCommGroup R]

/-- The subgroup `n R` of all multiples of `n` in the abelian group `R`. -/
def multiples (R : Type*) [AddCommGroup R] (n : ℕ) : AddSubgroup R :=
  (nsmulAddMonoidHom n : R →+ R).range

theorem mem_multiples {n : ℕ} {x : R} : x ∈ multiples R n ↔ ∃ y, n • y = x := Iff.rfl

theorem nsmul_mem_multiples (n : ℕ) (x : R) : n • x ∈ multiples R n := ⟨x, rfl⟩

@[simp]
theorem mem_multiples_zero {x : R} : x ∈ multiples R 0 ↔ x = 0 := by
  simp [mem_multiples, eq_comm]

@[simp]
theorem mem_multiples_one {x : R} : x ∈ multiples R 1 := ⟨x, one_nsmul x⟩

theorem multiples_le_of_dvd {m n : ℕ} (h : m ∣ n) : multiples R n ≤ multiples R m := by
  rintro _ ⟨y, rfl⟩
  obtain ⟨k, rfl⟩ := h
  exact ⟨k • y, by simp [mul_smul]⟩

/-- If `x` is divisible by `n`, then `m • x` is divisible by `m * n`. -/
theorem nsmul_mem_multiples_mul {m n : ℕ} {x : R} (hx : x ∈ multiples R n) :
    m • x ∈ multiples R (m * n) := by
  obtain ⟨y, hy⟩ := mem_multiples.1 hx
  exact mem_multiples.2 ⟨y, by rw [mul_smul, hy]⟩

/-- Division by a number that is prime to `n` does not leave `n R`. -/
theorem mem_multiples_of_isCoprime {n : ℕ} {k : ℤ} (h : IsCoprime k n) {x : R}
    (hx : k • x ∈ multiples R n) : x ∈ multiples R n := by
  obtain ⟨u, v, huv⟩ := h
  have : x = u • (k • x) + n • (v • x) := by
    rw [← natCast_zsmul, smul_smul, smul_smul, ← add_smul, mul_comm (n : ℤ) v, huv, one_smul]
  rw [this]
  exact add_mem (zsmul_mem hx u) (nsmul_mem_multiples n _)

theorem mem_multiples_mul_iff {m n : ℕ} (h : Nat.Coprime m n) {x : R} :
    x ∈ multiples R (m * n) ↔ x ∈ multiples R m ∧ x ∈ multiples R n := by
  refine ⟨fun hx => ⟨multiples_le_of_dvd (dvd_mul_right m n) hx,
    multiples_le_of_dvd (dvd_mul_left n m) hx⟩, ?_⟩
  rintro ⟨⟨y, rfl⟩, hx⟩
  obtain ⟨z, rfl⟩ := mem_multiples_of_isCoprime (Nat.isCoprime_iff_coprime.2 h)
    (by simpa using hx)
  exact ⟨z, by simp [mul_smul]⟩

/-! ### Partial isomorphisms that preserve divisibility -/

/-- The subgroup `Γ` of `R × R` is the graph of an isomorphism between subgroups of `R` that
**preserves divisibility** in `R` by all natural numbers. For `n = 0` the condition says that
the first component is `0` if and only if the second is. -/
def PreservesDivisibility (Γ : AddSubgroup (R × R)) : Prop :=
  ∀ p ∈ Γ, ∀ n : ℕ, p.1 ∈ multiples R n ↔ p.2 ∈ multiples R n

/-- The conditions `x ≠ s`, `x ∈ s + n R` and `x ∉ s + n R` on an element `x` of `R`. -/
inductive IsBasicCondition : Set R → Prop
  | ne (s : R) : IsBasicCondition {x | x ≠ s}
  | mem (n : ℕ) (s : R) : IsBasicCondition {x | x - s ∈ multiples R n}
  | notMem (n : ℕ) (s : R) : IsBasicCondition {x | x - s ∉ multiples R n}

/-- A weak form of `ℵ₁`-saturation: a countable set of conditions `x ≠ s`, `x ∈ s + n R` and
`x ∉ s + n R` on the solutions of one equation `m • x = r`, `m > 0`, has a common solution, if every
finite subset has one. -/
def DivisibilitySaturated (R : Type*) [AddCommGroup R] : Prop :=
  ∀ ⦃m : ℕ⦄, 0 < m → ∀ (r : R) (S : Set (Set R)), S.Countable → (∀ s ∈ S, IsBasicCondition s) →
    (∀ t ⊆ S, t.Finite → ∃ x, m • x = r ∧ ∀ s ∈ t, x ∈ s) → ∃ x, m • x = r ∧ ∀ s ∈ S, x ∈ s

theorem DivisibilitySaturated.exists_of_family (h : DivisibilitySaturated R) {m : ℕ} (hm : 0 < m)
    (r : R) {ι : Type*} [Countable ι] (S : ι → Set R) (hS : ∀ i, IsBasicCondition (S i))
    (hfin : ∀ t : Finset ι, ∃ x, m • x = r ∧ ∀ i ∈ t, x ∈ S i) :
    ∃ x, m • x = r ∧ ∀ i, x ∈ S i := by
  obtain ⟨x, hx, hxS⟩ := h hm r (Set.range S) (Set.countable_range S)
    (Set.forall_mem_range.2 hS) fun t ht htf => by
      obtain ⟨u, rfl⟩ := Set.subset_range_iff_exists_image_eq.1 ht
      obtain ⟨u', -, hu''⟩ := Set.exists_subset_bijOn u S
      have : u'.Finite := Set.Finite.of_finite_image (hu''.image_eq ▸ htf) hu''.injOn
      obtain ⟨x, hx, hx'⟩ := hfin this.toFinset
      refine ⟨x, hx, ?_⟩
      rw [← hu''.image_eq]
      rintro _ ⟨i, hi, rfl⟩
      exact hx' i (by simpa using hi)
  exact ⟨x, hx, fun i => hxS _ ⟨i, rfl⟩⟩

namespace PreservesDivisibility

variable {Γ : AddSubgroup (R × R)}

theorem fst_eq_zero_iff (h : PreservesDivisibility Γ) {p : R × R} (hp : p ∈ Γ) :
    p.1 = 0 ↔ p.2 = 0 := by
  simpa using h p hp 0

theorem swap (h : PreservesDivisibility Γ) :
    PreservesDivisibility (Γ.comap (AddMonoidHom.prod (.snd R R) (.fst R R))) :=
  fun p hp n => (h (p.2, p.1) hp n).symm

/-- The pair `(x, x')` can be adjoined to `Γ`, if the exponents of `ℓ` are right in the coset. -/
theorem sup_zmultiples (h : PreservesDivisibility Γ) {l : ℕ} (hl : l.Prime) {x x' : R}
    (hlx : l • (x, x') ∈ Γ) (hx : ∀ r, (x, r) ∉ Γ) (hx' : ∀ r, (r, x') ∉ Γ)
    (hxx' : ∀ q ∈ Γ, ∀ e : ℕ, x + q.1 ∈ multiples R (l ^ e) ↔ x' + q.2 ∈ multiples R (l ^ e)) :
    PreservesDivisibility (Γ ⊔ AddSubgroup.zmultiples (x, x')) := by
  intro p hp n
  obtain ⟨q, hq, _, ⟨k, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hp
  by_cases hk : (l : ℤ) ∣ k
  · -- the pair is in `Γ`
    obtain ⟨k, rfl⟩ := hk
    refine h _ (add_mem hq ?_) n
    have : ((l : ℤ) * k) • (x, x') = k • (l • (x, x')) := by
      rw [mul_comm, mul_smul, natCast_zsmul]
    simpa only [this] using zsmul_mem hlx k
  have hco : IsCoprime k l := ((Nat.prime_iff_prime_int.1 hl).coprime_iff_not_dvd.2 hk).symm
  obtain ⟨u, v, huv⟩ := hco
  -- a multiple of the pair is in `(x, x') + Γ`
  have key : u • (q + k • (x, x')) = (x, x') + (u • q - v • (l • (x, x'))) := by
    have : (x, x') = u • (k • (x, x')) + v • (l • (x, x')) := by
      rw [← natCast_zsmul, smul_smul, smul_smul, ← add_smul, huv, one_smul]
    nth_rw 2 [this]
    rw [smul_add]
    abel
  have hq₁ : u • q - v • (l • (x, x')) ∈ Γ := sub_mem (zsmul_mem hq u) (zsmul_mem hlx v)
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · -- neither component is `0`
    have h₁ : (q + k • (x, x')).1 ≠ 0 := fun h0 => by
      refine hx (-(u • q - v • (l • (x, x'))).2) ?_
      have := congrArg Prod.fst key
      simp only [Prod.smul_fst, h0, smul_zero, Prod.fst_add] at this
      convert neg_mem hq₁ using 1
      exact Prod.ext (eq_neg_of_add_eq_zero_left this.symm) rfl
    have h₂ : (q + k • (x, x')).2 ≠ 0 := fun h0 => by
      refine hx' (-(u • q - v • (l • (x, x'))).1) ?_
      have := congrArg Prod.snd key
      simp only [Prod.smul_snd, h0, smul_zero, Prod.snd_add] at this
      convert neg_mem hq₁ using 1
      exact Prod.ext rfl (eq_neg_of_add_eq_zero_left this.symm)
    simp only [mem_multiples_zero]
    exact iff_of_false h₁ h₂
  obtain ⟨e, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' l hl.ne_one
  have hln' : Nat.Coprime l n' := (Nat.Prime.coprime_iff_not_dvd hl).2 hn'
  have hul : IsCoprime u ((l ^ e : ℕ) : ℤ) := by
    push_cast
    exact IsCoprime.pow_right ⟨k, v, by linarith⟩
  -- divisibility by a number prime to `ℓ` can be tested on the multiple by `ℓ`
  have hl' {a : R} : a ∈ multiples R n' ↔ l • a ∈ multiples R n' :=
    ⟨fun ha => nsmul_mem ha l, fun ha => mem_multiples_of_isCoprime (k := l)
      (Nat.isCoprime_iff_coprime.2 hln') (by simpa using ha)⟩
  have hu {a : R} : a ∈ multiples R (l ^ e) ↔ u • a ∈ multiples R (l ^ e) :=
    ⟨fun ha => zsmul_mem ha u, fun ha => mem_multiples_of_isCoprime hul ha⟩
  have hlp : l • (q + k • (x, x')) ∈ Γ := by
    rw [smul_add, smul_comm]
    exact add_mem (nsmul_mem hq l) (zsmul_mem hlx k)
  rw [mem_multiples_mul_iff (hln'.pow_left e), mem_multiples_mul_iff (hln'.pow_left e), hl',
    hl' (a := Prod.snd _), hu, hu (a := Prod.snd _), ← Prod.smul_fst, ← Prod.smul_snd,
    ← Prod.smul_fst, ← Prod.smul_snd, h _ hlp n', key]
  exact and_congr_left fun _ => hxx' _ hq₁ e

/-- A counting argument. Let `V` and `N` be subgroups of `R`, and suppose that some element of `V`
is not congruent modulo `N` to a first component of `Γ`. Then some element of `V` is not congruent
modulo `N` to a second component of `Γ`. -/
theorem exists_notMem_of_exists_notMem {V N : AddSubgroup R}
    (hN : ∀ q ∈ Γ, q.1 ∈ N ↔ q.2 ∈ N)
    (hV : ∀ q ∈ Γ, ∀ t ∈ V, t - q.2 ∈ N → ∃ t' ∈ V, t' - q.1 ∈ N)
    (hsat : (∀ T : Finset Γ, ∃ t ∈ V, ∀ q ∈ T, t - q.1.2 ∉ N) →
      ∃ t ∈ V, ∀ q ∈ Γ, t - q.2 ∉ N)
    (hex : ∃ t ∈ V, ∀ q ∈ Γ, t - q.1 ∉ N) : ∃ t ∈ V, ∀ q ∈ Γ, t - q.2 ∉ N := by
  let Q := V ⧸ N.addSubgroupOf V
  have hQ (a b : V) : (a : Q) = b ↔ (a : R) - b ∈ N := by
    rw [eq_comm, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    simp [neg_add_eq_sub]
  rcases finite_or_infinite Q with hfin | hinf
  · -- an injective map from a finite set to itself is surjective
    by_contra! hcon
    choose! q hqΓ hq using hcon
    have hV' (c : Q) : ∃ t' : V, (t' : R) - (q c.out).1 ∈ N := by
      obtain ⟨t', ht', h⟩ := hV _ (hqΓ _ c.out.2) _ c.out.2 (hq _ c.out.2)
      exact ⟨⟨t', ht'⟩, h⟩
    choose g hg using hV'
    have hinj : Function.Injective fun c => (g c : Q) := by
      intro c c' hcc'
      have h₁ : ((q c.out).1 - (q c'.out).1 : R) ∈ N := by
        have := sub_mem ((hQ _ _).1 hcc') (sub_mem (hg c) (hg c'))
        convert this using 1
        abel
      have h₂ := (hN _ (sub_mem (hqΓ _ c.out.2) (hqΓ _ c'.out.2))).1 h₁
      have h₃ : (c.out : R) - c'.out ∈ N := by
        have := add_mem h₂ (sub_mem (hq _ c.out.2) (hq _ c'.out.2))
        convert this using 1
        simp only [Prod.snd_sub]
        abel
      simpa [Q] using (hQ _ _).2 h₃
    obtain ⟨t, htV, ht⟩ := hex
    obtain ⟨c, hc⟩ := Finite.surjective_of_injective hinj ((⟨t, htV⟩ : V) : Q)
    refine ht _ (hqΓ _ c.out.2) ?_
    have := sub_mem (hg c) ((hQ _ _).1 hc)
    convert this using 1
    simp
  · -- finitely many elements exclude only finitely many classes
    refine hsat fun T => ?_
    have hT : (⋃ q ∈ T, {c : Q | (c.out : R) - q.1.2 ∈ N}).Finite := by
      refine T.finite_toSet.biUnion fun q _ => Set.Subsingleton.finite fun c hc c' hc' => ?_
      have := (hQ c.out c'.out).2 (by simpa using sub_mem hc hc')
      simpa [Q] using this
    obtain ⟨c, hc⟩ := hT.exists_notMem
    refine ⟨c.out, c.out.2, fun q hq h => hc ?_⟩
    simp only [Set.mem_iUnion]
    exact ⟨q, hq, h⟩

/-! ### Adjoining one element -/

/-- `x'` is an admissible image of `x`: the hypotheses of `sup_zmultiples`. -/
private structure IsGoodImage (Γ : AddSubgroup (R × R)) (l : ℕ) (x x' : R) : Prop where
  smul_mem : l • (x, x') ∈ Γ
  notMem : ∀ r, (r, x') ∉ Γ
  iff : ∀ q ∈ Γ, ∀ e : ℕ, x + q.1 ∈ multiples R (l ^ e) ↔ x' + q.2 ∈ multiples R (l ^ e)

/-- It is enough to find an image for one element of the coset `x + Γ₁`. -/
private theorem IsGoodImage.of_add {l : ℕ} {x x' : R} {q₀ : R × R} (hq₀ : q₀ ∈ Γ)
    (h : IsGoodImage Γ l (x + q₀.1) x') : IsGoodImage Γ l x (x' - q₀.2) where
  smul_mem := by
    have := sub_mem h.smul_mem (nsmul_mem hq₀ l)
    rw [← nsmul_sub] at this
    convert this using 2
    ext <;> simp
  notMem r hr := by
    refine h.notMem (r + q₀.1) ?_
    convert add_mem hr hq₀ using 1
    ext <;> simp
  iff q hq e := by
    have := h.iff _ (sub_mem hq hq₀) e
    convert this using 2 <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> abel

private theorem pow_le {l e e' : ℕ} (h : e ≤ e') : multiples R (l ^ e') ≤ multiples R (l ^ e) :=
  multiples_le_of_dvd (pow_dvd_pow l h)

/-- The case in which the exponents of `ℓ` in the coset of `x` are not bounded, and no element of
the coset is divisible by all powers of `ℓ`. -/
private theorem exists_isGoodImage_of_unbounded (h : PreservesDivisibility Γ)
    (hR : DivisibilitySaturated R) {l : ℕ} (hl : 0 < l) {x c : R} (hc : (l • x, c) ∈ Γ)
    (h₁ : ∀ e : ℕ, ∃ q ∈ Γ, x + q.1 ∈ multiples R (l ^ e))
    (h₂ : ∀ q ∈ Γ, ∃ e : ℕ, x + q.1 ∉ multiples R (l ^ e)) : ∃ x', IsGoodImage Γ l x x' := by
  choose q hq hqx using h₁
  obtain ⟨x', hx', hx'q⟩ := hR.exists_of_family hl c
    (fun e : ℕ => {y : R | y - -(q e).2 ∈ multiples R (l ^ e)}) (fun e => .mem _ _) fun t => by
      -- a solution of finitely many conditions
      obtain ⟨E, hE⟩ := t.exists_le
      have h3 : (l • (x + (q E).1), c + l • (q E).2) ∈ Γ := by
        convert add_mem hc (nsmul_mem (hq E) l) using 1
        ext <;> simp
      obtain ⟨y', hy'⟩ := mem_multiples.1 <| (h _ h3 (l ^ (E + 1))).1 <| by
        rw [pow_succ']
        exact nsmul_mem_multiples_mul (hqx E)
      refine ⟨l ^ E • y' - (q E).2, ?_, fun e he => ?_⟩
      · rw [smul_sub, smul_smul, ← pow_succ', hy']
        simp
      · have h4 : (q E - q e).2 ∈ multiples R (l ^ e) := by
          refine (h _ (sub_mem (hq E) (hq e)) _).1 ?_
          convert sub_mem (pow_le (hE e he) (hqx E)) (hqx e) using 1
          simp
        change l ^ E • y' - (q E).2 - -(q e).2 ∈ multiples R (l ^ e)
        convert sub_mem (pow_le (hE e he) (nsmul_mem_multiples (l ^ E) y')) h4 using 1
        simp only [Prod.snd_sub]
        abel
  replace hx'q (e : ℕ) : x' + (q e).2 ∈ multiples R (l ^ e) := by simpa using hx'q e
  have key (p : R × R) (hp : p ∈ Γ) (e : ℕ) :
      x + p.1 ∈ multiples R (l ^ e) ↔ x' + p.2 ∈ multiples R (l ^ e) := by
    have h3 := h _ (sub_mem hp (hq e)) (l ^ e)
    have h4 : x + p.1 = (x + (q e).1) + (p - q e).1 := by simp
    have h5 : x' + p.2 = (x' + (q e).2) + (p - q e).2 := by simp
    rw [h4, h5, AddSubgroup.add_mem_cancel_left _ (hqx e),
      AddSubgroup.add_mem_cancel_left _ (hx'q e), h3]
  refine ⟨x', by simpa [hx'] using hc, fun r hr => ?_, key⟩
  obtain ⟨e, he⟩ := h₂ _ (neg_mem hr)
  exact he ((key _ (neg_mem hr) e).2 (by simp))

/-- The case in which `x` is divisible by all powers of `ℓ`. -/
private theorem exists_isGoodImage_of_forall (h : PreservesDivisibility Γ) [Countable Γ]
    (hR : DivisibilitySaturated R) {l : ℕ} (hl : 0 < l) {x c : R} (hc : (l • x, c) ∈ Γ)
    (hxΓ : ∀ r, (x, r) ∉ Γ) (hx : ∀ e : ℕ, x ∈ multiples R (l ^ e)) :
    ∃ x', IsGoodImage Γ l x x' := by
  -- all solutions of `ℓ x' = c` that are divisible by all powers of `ℓ` satisfy the last condition
  have key {x' : R} (hx' : ∀ e : ℕ, x' ∈ multiples R (l ^ e)) (q : R × R) (hq : q ∈ Γ) (e : ℕ) :
      x + q.1 ∈ multiples R (l ^ e) ↔ x' + q.2 ∈ multiples R (l ^ e) := by
    rw [AddSubgroup.add_mem_cancel_left _ (hx e), AddSubgroup.add_mem_cancel_left _ (hx' e),
      h q hq]
  obtain ⟨x₁, hx₁, hx₁'⟩ := hR.exists_of_family hl c
    (fun e : ℕ => {y : R | y - 0 ∈ multiples R (l ^ e)}) (fun e => .mem _ _) fun t => by
      obtain ⟨E, hE⟩ := t.exists_le
      obtain ⟨y', hy'⟩ := mem_multiples.1 <| (h _ hc (l ^ (E + 1))).1 <| by
        rw [pow_succ']
        exact nsmul_mem_multiples_mul (hx E)
      refine ⟨l ^ E • y', by rw [smul_smul, ← pow_succ', hy'], fun e he => ?_⟩
      simpa using pow_le (hE e he) (nsmul_mem_multiples (l ^ E) y')
  simp only [Set.mem_ofPred_eq, sub_zero] at hx₁'
  by_cases hx₁Γ : ∀ r, (r, x₁) ∉ Γ
  · exact ⟨x₁, by simpa [hx₁] using hc, hx₁Γ, key hx₁'⟩
  push Not at hx₁Γ
  obtain ⟨r, hr⟩ := hx₁Γ
  -- `V` is the group of the elements of order `ℓ` that are divisible by all powers of `ℓ`
  let V : AddSubgroup R := (nsmulAddMonoidHom l : R →+ R).ker ⊓ ⨅ e : ℕ, multiples R (l ^ e)
  have hV {t : R} : t ∈ V ↔ l • t = 0 ∧ ∀ e : ℕ, t ∈ multiples R (l ^ e) := by
    simp [V, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
  have hr' : l • x - l • r = 0 := by
    have h3 := sub_mem hc (nsmul_mem hr l)
    refine (h.fst_eq_zero_iff h3).2 ?_
    simp [hx₁]
  obtain ⟨t, ht, htΓ⟩ := exists_notMem_of_exists_notMem (Γ := Γ) (V := V) (N := ⊥)
    (fun q hq => by simpa using h.fst_eq_zero_iff hq)
    (fun q hq t ht htq => by
      rw [AddSubgroup.mem_bot, sub_eq_zero] at htq
      subst htq
      refine ⟨q.1, hV.2 ⟨?_, fun e => (h q hq _).2 ((hV.1 ht).2 e)⟩, by simp⟩
      exact (h.fst_eq_zero_iff (nsmul_mem hq l)).2 (hV.1 ht).1)
    (fun hT => by
      obtain ⟨t, ht, ht'⟩ := hR.exists_of_family hl 0
        (Sum.elim (fun e : ℕ => {y : R | y - 0 ∈ multiples R (l ^ e)})
          (fun q : Γ => {y : R | y ≠ q.1.2}))
        (Sum.forall.2 ⟨fun e => .mem _ _, fun q => .ne _⟩) fun T => by
          obtain ⟨t, ht, ht'⟩ := hT T.toRight
          refine ⟨t, (hV.1 ht).1, Sum.forall.2 ⟨fun e _ => ?_, fun q hq => ?_⟩⟩
          · simpa using (hV.1 ht).2 e
          · simpa [sub_eq_zero] using ht' q (by simpa using hq)
      rw [Sum.forall] at ht'
      refine ⟨t, hV.2 ⟨ht, fun e => by simpa using ht'.1 e⟩, fun q hq => ?_⟩
      simpa [sub_eq_zero] using ht'.2 ⟨q, hq⟩)
    ⟨x - r, hV.2 ⟨by rw [smul_sub, hr'], fun e => sub_mem (hx e) ((h _ hr _).2 (hx₁' e))⟩,
      fun q hq hq' => by
        rw [AddSubgroup.mem_bot, sub_eq_zero] at hq'
        refine hxΓ (q.2 + x₁) ?_
        convert add_mem hq hr using 1
        ext <;> simp [← hq']⟩
  refine ⟨x₁ + t, ?_, fun s hs => ?_, key fun e => add_mem (hx₁' e) ((hV.1 ht).2 e)⟩
  · simpa [hx₁, (hV.1 ht).1] using hc
  · refine htΓ _ (sub_mem hs hr) ?_
    simp

/-- The case in which `ℓ ^ e` is the largest power of `ℓ` that divides an element of the coset of
`x`, and it divides `x`. -/
private theorem exists_isGoodImage_of_max (h : PreservesDivisibility Γ) [Countable Γ]
    (hR : DivisibilitySaturated R) {l : ℕ} (hl : 0 < l) {x c : R} (hc : (l • x, c) ∈ Γ) {e : ℕ}
    (hx : x ∈ multiples R (l ^ e)) (hmax : ∀ q ∈ Γ, x + q.1 ∉ multiples R (l ^ (e + 1))) :
    ∃ x', IsGoodImage Γ l x x' := by
  -- it is enough to find an image with the right maximum
  have key {x' : R} (hx'c : l • x' = c) (hx' : x' ∈ multiples R (l ^ e))
      (hmax' : ∀ q ∈ Γ, x' + q.2 ∉ multiples R (l ^ (e + 1))) : IsGoodImage Γ l x x' := by
    refine ⟨by simpa [hx'c] using hc, fun r hr => ?_, fun q hq e' => ?_⟩
    · exact hmax' _ (neg_mem hr) (by simp)
    · rcases le_or_gt e' e with he | he
      · rw [AddSubgroup.add_mem_cancel_left _ (pow_le he hx),
          AddSubgroup.add_mem_cancel_left _ (pow_le he hx'), h q hq]
      · exact iff_of_false (fun h3 => hmax q hq (pow_le he h3)) fun h3 => hmax' q hq (pow_le he h3)
  obtain ⟨y, hy⟩ := mem_multiples.1 <| (h _ hc (l ^ (e + 1))).1 <| by
    rw [pow_succ']
    exact nsmul_mem_multiples_mul hx
  have hx₁ : l • l ^ e • y = c := by rw [smul_smul, ← pow_succ', hy]
  by_cases h0 : ∀ q ∈ Γ, l ^ e • y + q.2 ∉ multiples R (l ^ (e + 1))
  · exact ⟨_, key hx₁ (nsmul_mem_multiples _ y) h0⟩
  push Not at h0
  obtain ⟨q₀, hq₀, hyq₀⟩ := h0
  -- `V` is the group of the elements of order `ℓ` that are divisible by `ℓ ^ e`
  let V : AddSubgroup R := (nsmulAddMonoidHom l : R →+ R).ker ⊓ multiples R (l ^ e)
  have hV {t : R} : t ∈ V ↔ l • t = 0 ∧ t ∈ multiples R (l ^ e) := by
    simp [V, AddMonoidHom.mem_ker]
  have hle : multiples R (l ^ (e + 1)) ≤ multiples R (l ^ e) := pow_le e.le_succ
  -- an element that is divisible by `ℓ ^ e`, and whose multiple by `ℓ` is divisible by
  -- `ℓ ^ (e + 2)`, is congruent to an element of `V`
  have hVex {r : R} (hr : r ∈ multiples R (l ^ e)) (hr' : l • r ∈ multiples R (l ^ (e + 2))) :
      ∃ t ∈ V, t - r ∈ multiples R (l ^ (e + 1)) := by
    obtain ⟨z, hz⟩ := mem_multiples.1 hr'
    refine ⟨r - l ^ (e + 1) • z, hV.2 ⟨?_, sub_mem hr (hle (nsmul_mem_multiples _ z))⟩, ?_⟩
    · rw [smul_sub, smul_smul, ← pow_succ', hz, sub_self]
    · simpa using neg_mem (nsmul_mem_multiples (l ^ (e + 1)) z)
  have hlN {r : R} (hr : r ∈ multiples R (l ^ (e + 1))) : l • r ∈ multiples R (l ^ (e + 2)) := by
    rw [pow_succ']
    exact nsmul_mem_multiples_mul hr
  obtain ⟨t, ht, htΓ⟩ := exists_notMem_of_exists_notMem (Γ := Γ) (V := V)
    (N := multiples R (l ^ (e + 1))) (fun q hq => h q hq _)
    (fun q hq t ht htq => by
      have h3 : q.2 ∈ multiples R (l ^ e) := by
        simpa using sub_mem (hV.1 ht).2 (hle htq)
      have h4 : l • q.2 ∈ multiples R (l ^ (e + 2)) := by
        simpa [smul_sub, (hV.1 ht).1] using neg_mem (hlN htq)
      exact hVex ((h q hq _).2 h3) ((h _ (nsmul_mem hq l) _).2 h4))
    (fun hT => by
      obtain ⟨t, ht, ht'⟩ := hR.exists_of_family hl 0
        (Sum.elim (fun _ : Unit => {y : R | y - 0 ∈ multiples R (l ^ e)})
          (fun q : Γ => {y : R | y - q.1.2 ∉ multiples R (l ^ (e + 1))}))
        (Sum.forall.2 ⟨fun _ => .mem _ _, fun q => .notMem _ _⟩) fun T => by
          obtain ⟨t, ht, ht'⟩ := hT T.toRight
          refine ⟨t, (hV.1 ht).1, Sum.forall.2 ⟨fun _ _ => ?_, fun q hq => ?_⟩⟩
          · simpa using (hV.1 ht).2
          · exact ht' q (by simpa using hq)
      rw [Sum.forall] at ht'
      exact ⟨t, hV.2 ⟨ht, by simpa using ht'.1 ()⟩, fun q hq => ht'.2 ⟨q, hq⟩⟩)
    (by
      have h3 : (x + q₀.1) ∈ multiples R (l ^ e) := by
        refine add_mem hx ((h _ hq₀ _).2 ?_)
        simpa using sub_mem (hle hyq₀) (nsmul_mem_multiples (l ^ e) y)
      have h4 : l • (x + q₀.1) ∈ multiples R (l ^ (e + 2)) := by
        have h5 : (l • (x + q₀.1), c + l • q₀.2) ∈ Γ := by
          convert add_mem hc (nsmul_mem hq₀ l) using 1
          ext <;> simp
        refine (h _ h5 _).2 ?_
        have := hlN hyq₀
        rwa [smul_add, hx₁] at this
      obtain ⟨t, ht, ht'⟩ := hVex h3 h4
      refine ⟨t, ht, fun q hq htq => hmax _ (sub_mem hq₀ hq) ?_⟩
      convert sub_mem htq ht' using 1
      simp only [Prod.fst_sub]
      abel)
  refine ⟨l ^ e • y + t, key ?_ (add_mem (nsmul_mem_multiples _ y) (hV.1 ht).2) fun q hq h3 => ?_⟩
  · rw [smul_add, hx₁, (hV.1 ht).1, add_zero]
  · refine htΓ _ (sub_mem hq₀ hq) ?_
    convert sub_mem h3 hyq₀ using 1
    simp only [Prod.snd_sub]
    abel

/-- An element `x` with `ℓ • x` in the domain can be adjoined, for a prime `ℓ`. -/
theorem exists_sup_of_prime (h : PreservesDivisibility Γ) [Countable Γ]
    (hR : DivisibilitySaturated R) {l : ℕ} (hl : l.Prime) {x c : R} (hc : (l • x, c) ∈ Γ) :
    ∃ x', PreservesDivisibility (Γ ⊔ AddSubgroup.zmultiples (x, x')) := by
  by_cases hxΓ : ∀ r, (x, r) ∉ Γ
  swap
  · push Not at hxΓ
    obtain ⟨r, hr⟩ := hxΓ
    exact ⟨r, by rwa [sup_of_le_left (by simpa using hr)]⟩
  suffices ∃ x', IsGoodImage Γ l x x' by
    obtain ⟨x', hx'⟩ := this
    exact ⟨x', h.sup_zmultiples hl hx'.smul_mem hxΓ hx'.notMem hx'.iff⟩
  -- the reduction to another element of the coset
  have hred {q : R × R} (hq : q ∈ Γ) :
      (l • (x + q.1), c + l • q.2) ∈ Γ ∧ ∀ r, (x + q.1, r) ∉ Γ := by
    refine ⟨?_, fun r hr => hxΓ (r - q.2) ?_⟩
    · convert add_mem hc (nsmul_mem hq l) using 1
      ext <;> simp
    · convert sub_mem hr hq using 1
      ext <;> simp
  by_cases h₁ : ∀ e : ℕ, ∃ q ∈ Γ, x + q.1 ∈ multiples R (l ^ e)
  · by_cases h₂ : ∀ q ∈ Γ, ∃ e : ℕ, x + q.1 ∉ multiples R (l ^ e)
    · exact h.exists_isGoodImage_of_unbounded hR hl.pos hc h₁ h₂
    · push Not at h₂
      obtain ⟨q, hq, hq'⟩ := h₂
      obtain ⟨x', hx'⟩ := h.exists_isGoodImage_of_forall hR hl.pos (hred hq).1 (hred hq).2 hq'
      exact ⟨_, hx'.of_add hq⟩
  · classical
    have h₁' : ∃ e : ℕ, ∀ q ∈ Γ, x + q.1 ∉ multiples R (l ^ e) := by simpa using h₁
    obtain ⟨e, he⟩ : ∃ e, Nat.find h₁' = e + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
      have := (Nat.find_eq_zero h₁').1 h0 0 (zero_mem _)
      simp at this
    have h3 := Nat.find_min h₁' (m := e) (by omega)
    push Not at h3
    obtain ⟨q, hq, hq'⟩ := h3
    obtain ⟨x', hx'⟩ := h.exists_isGoodImage_of_max hR hl.pos (hred hq).1 hq' fun q' hq'' => by
      have := Nat.find_spec h₁' _ (add_mem hq hq'')
      rw [he] at this
      convert this using 2
      simp only [Prod.fst_add]
      abel
    exact ⟨_, hx'.of_add hq⟩

/-! ### The extension theorem -/

/-- One element of a torsion group can be adjoined. -/
theorem exists_extension_singleton (h : PreservesDivisibility Γ) [Countable Γ]
    (hR : DivisibilitySaturated R) {n : ℕ} (hn : n ≠ 0) {x c : R} (hc : (n • x, c) ∈ Γ) :
    ∃ Γ' : AddSubgroup (R × R), Γ ≤ Γ' ∧ Countable Γ' ∧ PreservesDivisibility Γ' ∧
      ∃ x', (x, x') ∈ Γ' := by
  induction n using Nat.recOnMul generalizing Γ x c with
  | zero => exact absurd rfl hn
  | one => exact ⟨Γ, le_rfl, inferInstance, h, c, by simpa using hc⟩
  | prime l hl =>
    obtain ⟨x', hx'⟩ := h.exists_sup_of_prime hR hl hc
    refine ⟨_, le_sup_left, ?_, hx', x', ?_⟩
    · have : (Γ ⊔ AddSubgroup.zmultiples (x, x') : AddSubgroup (R × R)).carrier.Countable := by
        have h3 : ((Γ ⊔ AddSubgroup.zmultiples (x, x') : AddSubgroup (R × R)) : Set (R × R)) ⊆
            Set.range fun p : Γ × ℤ => p.1.1 + p.2 • (x, x') := by
          intro p hp
          obtain ⟨q, hq, _, ⟨k, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hp
          exact ⟨(⟨q, hq⟩, k), rfl⟩
        exact (Set.countable_range _).mono h3
      exact this.to_subtype
    · exact le_sup_right (a := Γ) (AddSubgroup.mem_zmultiples (x, x'))
  | mul a b iha ihb =>
    obtain ⟨Γ₁, hΓ₁, _, h₁, y, hy⟩ := iha h (left_ne_zero_of_mul hn) (x := b • x) (c := c)
      (by rwa [smul_smul])
    obtain ⟨Γ₂, hΓ₂, hc₂, h₂, x', hx'⟩ := ihb h₁ (right_ne_zero_of_mul hn) hy
    exact ⟨Γ₂, hΓ₁.trans hΓ₂, hc₂, h₂, x', hx'⟩

/-- **Extension of isomorphisms that preserve divisibility.** Let `R` be an abelian torsion group
with the property `DivisibilitySaturated`. Every isomorphism between countable subgroups of `R` that
preserves divisibility in `R` extends to one whose domain contains a given countable set. -/
theorem exists_extension (h : PreservesDivisibility Γ) [Countable Γ]
    (hR : DivisibilitySaturated R) (htor : ∀ x : R, ∃ n : ℕ, n ≠ 0 ∧ n • x = 0) {X : Set R}
    (hX : X.Countable) :
    ∃ Γ' : AddSubgroup (R × R), Γ ≤ Γ' ∧ Countable Γ' ∧ PreservesDivisibility Γ' ∧
      ∀ x ∈ X, ∃ x', (x, x') ∈ Γ' := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · exact ⟨Γ, le_rfl, inferInstance, h, by simp⟩
  obtain ⟨f, rfl⟩ := hX.exists_eq_range hne
  -- adjoin the elements one after another
  let P := {Γ' : AddSubgroup (R × R) // Countable Γ' ∧ PreservesDivisibility Γ'}
  have step (Γ' : P) (x : R) : ∃ Γ'' : P, Γ'.1 ≤ Γ''.1 ∧ ∃ x', (x, x') ∈ Γ''.1 := by
    obtain ⟨Γ', hc, h'⟩ := Γ'
    obtain ⟨n, hn, hnx⟩ := htor x
    obtain ⟨Γ'', hle, hc', h'', x', hx'⟩ :=
      h'.exists_extension_singleton hR hn (x := x) (c := 0) (by rw [hnx]; exact zero_mem Γ')
    exact ⟨⟨Γ'', hc', h''⟩, hle, x', hx'⟩
  choose next hnext hnext' using step
  let g : ℕ → P := fun n => Nat.rec ⟨Γ, inferInstance, h⟩ (fun i Γ' => next Γ' (f i)) n
  have hmono : Monotone fun n => (g n).1 := monotone_nat_of_le_succ fun n => hnext (g n) (f n)
  refine ⟨⨆ n, (g n).1, le_iSup (fun n => (g n).1) 0, ?_, ?_, ?_⟩
  · have : ((⨆ n, (g n).1 : AddSubgroup (R × R)) : Set (R × R)).Countable := by
      rw [AddSubgroup.coe_iSup_of_directed hmono.directed_le]
      refine Set.countable_iUnion fun n => ?_
      have := (g n).2.1
      exact Set.to_countable _
    exact this.to_subtype
  · intro p hp n
    obtain ⟨i, hi⟩ := (AddSubgroup.mem_iSup_of_directed hmono.directed_le).1 hp
    exact (g i).2.2 p hi n
  · rintro _ ⟨n, rfl⟩
    obtain ⟨x', hx'⟩ := hnext' (g n) (f n)
    exact ⟨x', le_iSup (fun n => (g n).1) (n + 1) hx'⟩

end PreservesDivisibility

end OAG
