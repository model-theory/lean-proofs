module

public import Formalized.P0102.PropertyU.VolumeTheory
public import Formalized.P0102.PropertyU.Volume

/-!
# A volume theory exists

Let `K` be a countable algebraically closed globally valued field with an element of positive
height and with condition (S), `R` a finitely generated `K`-algebra without zero divisors with
the field of fractions `F` of transcendence degree `d`, `ℓ` a global height on `F` that extends
the height of `K`, `B` a nonzero tuple of elements of `R` and `g ≠ 0` in `R`.

* `P0102.exists_volumeTheory`: there is a volume theory (`P0102.VolumeTheory`) with `N = d + 1`.

Construction. Let `b` be the tuple of the nonzero entries of `B`, and `h = z ⊗ b`, where `z` is a
tuple whose quotients generate `F` and that contains `1`: the nonzero generators of the
`K`-algebra `R` together with `1` (`P0102.EmbMetric.exists_isEmb`). A metric
(`P0102.EmbMetric K h`) is a pair of a tuple `a` (indexed by some `Fin m`) and a number `k ≥ 1`
such that `a` is an embedding tuple below `h ^ ⊗k`. Its height is `ℓ(a) / k`, its volume
`vol a / k ^ N`, its degree `Deg a / k ^ d`. The properties of a volume theory:

* `P0102.EmbMetric.degree_pos`, `P0102.EmbMetric.degree_le`: the degree is positive and at most
  `Deg h`, by `P0102.Deg_pos`, `P0102.Deg_le_of_below` and `P0102.Deg_tpow`.
* `P0102.EmbMetric.exists_volume_pos`: the metric `(h ⊗ c, 1)` for a constant tuple `c = (γ, 1)`
  with `ht γ > 0` has a positive volume, by `P0102.le_vol_tmul_const` and `P0102.Deg_pos`. It is
  below `h`, because the sections of `h ⊗ c` are those of `h` (`P0102.W_tmul_const`).
* `P0102.EmbMetric.exists_reembed`: `P0102.reembed` for `a` and `k s`, with `v₀` slightly less
  than `vol a` (`P0102.frequently_le_of_lt_vol`), gives a tuple `p` below `a ^ ⊗k'`; the new
  metric is `(p, k k')`.
* `P0102.EmbMetric.exists_move`: for `(a, k)` and `t = p / m` the new metric is
  `(a ^ ⊗m ⊗ b ^ ⊗(p k), k (m + p))`. Its height satisfies `(1 + t) ht A' = ht A + t ℓ(B)` by
  `P0102.GVFHeight.height_prod` and `P0102.GVFHeight.height_prod_pi`. The inequality is
  `P0102.exists_point_le_vol` for `a ^ ⊗m` and `b ^ ⊗(p k)`, divided by `(k m) ^ N`, with
  `Deg (a ^ ⊗m) = m ^ d Deg a` and `h(φ ∘ b ^ ⊗(p k)) = p k h(φ ∘ B)`.

The comparison of the sections of products and powers of tuples is a computation in the semiring
of the `K`-subspaces of `F`: the space `W K a n` is the `n`-th power of the space spanned by the
entries of `a` (`P0102.EmbMetric.W_eq_pow`). A tuple with any finite index set gives a metric
(`P0102.EmbMetric.exists_mk`), because the arithmetic Hilbert function does not change if the
entries are numbered in another way (`P0102.EmbMetric.secHeight_comp`).

For `d = 0` the same construction works: `F = K`, the Hilbert functions are `1`, and the volume
of a tuple is its height.
-/

@[expose] public noncomputable section

universe w

namespace P0102

/-- A metric below the metric of a fixed tuple `h` of elements of `F`: a tuple of elements of `F`
whose quotients generate `F`, and a denominator `k ≥ 1`, such that the metric of the tuple is
below `k` times the metric of `h`. It stands for the metric of the tuple divided by `k`. -/
structure EmbMetric (K : Type*) {F : Type*} [Field K] [Field F] [Algebra K F] {μ : Type*}
    (h : μ → F) where
  /-- The number of entries of the tuple. -/
  size : ℕ
  /-- The tuple. -/
  tuple : Fin size → F
  /-- The denominator. -/
  den : ℕ
  den_pos : 0 < den
  isEmb : IsEmb K tuple
  below : Below K tuple (tpow h den)

namespace EmbMetric

section Defs

variable {e : ℝ} {K : Type*} {F : Type*} [Field K] [Field F] [Algebra K F] {μ : Type*}
  {h : μ → F}

/-- The height of a metric, for a height `ℓ` on `F`. -/
def height (ℓ : GVFHeight e F) (A : EmbMetric K h) : ℝ := ℓ.height A.tuple / A.den

/-- The volume of a metric, for a height `H` on `K`. -/
def volume (H : GVFHeight e K) (A : EmbMetric K h) : ℝ :=
  vol H A.tuple / (A.den : ℝ) ^ (dimF K F + 1)

/-- The degree of a metric. -/
def degree (A : EmbMetric K h) : ℝ := Deg K A.tuple / (A.den : ℝ) ^ dimF K F

end Defs

/-! ### The spaces of sections -/

section Spaces

variable {K : Type*} {F : Type*} [Field K] [Field F] [Algebra K F] {ι κ : Type*}

/-- The space of the sections of degree `n` is the `n`-th power of the space spanned by the
entries of the tuple. -/
theorem W_eq_pow (a : ι → F) (n : ℕ) : W K a n = Submodule.span K (Set.range a) ^ n := by
  rw [W, Submodule.span_pow]
  congr 1
  ext x
  rw [Set.mem_pow]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨fun i => ⟨a (f i), f i, rfl⟩, List.prod_ofFn⟩
  · rintro ⟨f, rfl⟩
    choose g hg using fun i => (f i).2
    exact ⟨g, (Finset.prod_congr rfl fun i _ => hg i).trans List.prod_ofFn.symm⟩

/-- The sections do not change if entries are repeated. -/
theorem W_comp {g : κ → ι} (hg : Function.Surjective g) (a : ι → F) (n : ℕ) :
    W K (a ∘ g) n = W K a n := by
  rw [W_eq_pow, W_eq_pow, hg.range_comp]

open scoped Pointwise in
/-- The sections of a product of two tuples are the sums of products of sections. -/
theorem W_tmul (a : ι → F) (b : κ → F) (n : ℕ) :
    W K (tmul a b) n = W K a n * W K b n := by
  have h : Set.range (tmul a b) = Set.range a * Set.range b := by
    ext x
    simp [Set.mem_mul, tmul]
  rw [W_eq_pow, W_eq_pow, W_eq_pow, h, ← Submodule.span_mul_span, mul_pow]

/-- The sections of degree `m + n` are the sums of products of sections of the degrees `m` and
`n`. -/
theorem W_add (a : ι → F) (m n : ℕ) : W K a (m + n) = W K a m * W K a n := by
  rw [W_eq_pow, W_eq_pow, W_eq_pow, pow_add]

/-- If all sections of `a` are sections of `h`, then the metric of `a` is below the one of
`h`. -/
theorem below_of_le {a : ι → F} {h : κ → F} (hW : ∀ n, W K a n ≤ W K h n) : Below K a h :=
  ⟨1, one_pos, 1, one_ne_zero, fun k s hs => by rw [one_pow, one_mul]; exact hW _ hs⟩

/-- An embedding tuple remains one if entries are repeated. -/
theorem isEmb_comp [Nonempty κ] {g : κ → ι} (hg : Function.Surjective g) {a : ι → F}
    (ha : IsEmb K a) : IsEmb K (a ∘ g) := by
  refine ⟨‹_›, fun i => ha.2.1 (g i), ?_⟩
  rw [← ha.2.2]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Function.comp_apply]
  rw [hg.exists]
  exact exists_congr fun i => (hg.exists (p := fun j => x = a (g i) / a j)).symm

theorem ne_zero_of_isEmb {a : ι → F} (ha : IsEmb K a) : a ≠ 0 :=
  fun h0 => ha.1.elim fun i => ha.2.1 i (congrFun h0 i)

end Spaces

/-! ### Changing the index set -/

section Reindex

open Bigraded

variable {e : ℝ} {K : Type*} {F : Type*} [Field K] [Field F] [Algebra K F] {ι κ : Type*}
  [Finite ι] [Finite κ]

omit [Finite ι] [Finite κ] in
/-- A map of the index sets preserves the bidegrees of the monomials. -/
theorem weight_mapDomain (g : κ → ι) (m : κ ⊕ Empty →₀ ℕ) :
    Finsupp.weight (bw ι Empty) (m.mapDomain (Sum.map g id)) =
      Finsupp.weight (bw κ Empty) m := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun s c => c • bw ι Empty s) (fun _ => zero_smul _ _)
      (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun s _ => ?_
  rcases s with s | s <;> rfl

/-- The arithmetic Hilbert function does not change if entries are repeated: the map of the
index sets gives a surjective map of the monomials, and the space of the linear forms is the
pullback along this map. -/
theorem secHeight_comp (H : GVFHeight e K) {g : κ → ι} (hg : Function.Surjective g) (a : ι → F)
    (n : ℕ) : secHeight H (a ∘ g) n = secHeight H a n := by
  let G : Mon κ Empty n 0 → Mon ι Empty n 0 := fun m =>
    ⟨m.1.mapDomain (Sum.map g id), (weight_mapDomain g m.1).trans m.2⟩
  have hG : Function.Surjective G := by
    rintro ⟨m, hm⟩
    obtain ⟨m', rfl⟩ := Finsupp.mapDomain_surjective (M := ℕ)
      (Sum.map_surjective.2 ⟨hg, Function.surjective_id⟩ :
        Function.Surjective (Sum.map g (id : Empty → Empty))) m
    exact ⟨⟨m', (weight_mapDomain g m').symm.trans hm⟩, rfl⟩
  have hval (m : Mon κ Empty n 0) :
      monVal (a ∘ g) (Empty.elim : Empty → F) m.1 = monVal a Empty.elim (G m).1 := by
    rw [monVal, monVal, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _)]
    refine Finsupp.prod_congr fun s _ => ?_
    rcases s with s | s <;> rfl
  have hdual : dual (tupleIdeal K (a ∘ g) (Empty.elim : Empty → F)) n 0 =
      (dual (tupleIdeal K a (Empty.elim : Empty → F)) n 0).map (LinearMap.funLeft K K G) := by
    ext c
    rw [mem_dual_tupleIdeal_iff, Submodule.mem_map]
    constructor
    · rintro ⟨φ, hφ⟩
      exact ⟨fun m => φ (monVal a Empty.elim m.1), (mem_dual_tupleIdeal_iff _ _ _).2
        ⟨φ, fun _ => rfl⟩, funext fun m => ((hφ m).trans (congrArg φ (hval m))).symm⟩
    · rintro ⟨c', hc', rfl⟩
      obtain ⟨φ, hφ⟩ := (mem_dual_tupleIdeal_iff _ _ _).1 hc'
      exact ⟨φ, fun m => (hφ (G m)).trans (congrArg φ (hval m)).symm⟩
  rw [secHeight, secHeight, GVFHeight.pl, GVFHeight.pl, hdual,
    H.subHeight_map_funLeft_of_surjective hG]

/-- The volume does not change if entries are repeated. -/
theorem vol_comp (H : GVFHeight e K) {g : κ → ι} (hg : Function.Surjective g) (a : ι → F) :
    vol H (a ∘ g) = vol H a := by
  simp only [vol, secHeight_comp H hg]

/-- An embedding tuple with any finite index set and a denominator give a metric. -/
theorem exists_mk {μ : Type*} {h : μ → F} (H : GVFHeight e K) (ℓ : GVFHeight e F) {a : ι → F}
    (ha : IsEmb K a) {k : ℕ} (hk : 0 < k) (hb : Below K a (tpow h k)) :
    ∃ A : EmbMetric K h, A.height ℓ = ℓ.height a / k ∧
      A.volume H = vol H a / (k : ℝ) ^ (dimF K F + 1) := by
  let σ := (Finite.equivFin ι).symm
  have : Nonempty (Fin (Nat.card ι)) := ha.1.map σ.symm
  obtain ⟨m, hm, f, hf, hb⟩ := hb
  refine ⟨⟨Nat.card ι, a ∘ σ, k, hk, isEmb_comp σ.surjective ha, m, hm, f, hf, fun n s hs =>
    hb n s (W_comp (K := K) σ.surjective a (n * m) ▸ hs)⟩, ?_, ?_⟩
  · rw [height, ℓ.height_comp_equiv]
  · rw [volume, vol_comp H σ.surjective]

end Reindex

/-! ### The order of metrics -/

section Order

variable {K : Type*} {F : Type*} [Field K] [Field F] [Algebra K F] {ι κ μ ν : Type*}
  [Finite ι] [Finite κ] [Finite μ] [Finite ν]

/-- The order of metrics is compatible with sums. -/
theorem below_tmul {a : ι → F} {a' : κ → F} {b : μ → F} {b' : ν → F} (h : Below K a a')
    (h' : Below K b b') : Below K (tmul a b) (tmul a' b') := by
  have h1 : Below K (tmul a' b) (tmul b a') :=
    below_of_le fun n => by rw [W_tmul, W_tmul, mul_comm]
  have h2 : Below K (tmul b' a') (tmul a' b') :=
    below_of_le fun n => by rw [W_tmul, W_tmul, mul_comm]
  exact (h.tmul b).trans (h1.trans ((h'.tmul a').trans h2))

/-- If the metric of `a` is below `k` times the metric of `h`, then `m` times the metric of `a` is
below `k m` times the metric of `h`. -/
theorem below_tpow_tpow {a : ι → F} {h : κ → F} {k : ℕ} (hah : Below K a (tpow h k)) (m : ℕ) :
    Below K (tpow a m) (tpow h (k * m)) :=
  (hah.tpow m).trans (below_of_le fun n => by rw [W_tpow, W_tpow, W_tpow, mul_assoc])

/-- The sum of `m` times and `n` times the metric of `h` is below `m + n` times this metric. -/
theorem below_tmul_tpow (h : κ → F) (m n : ℕ) :
    Below K (tmul (tpow h m) (tpow h n)) (tpow h (m + n)) :=
  below_of_le fun k => by rw [W_tmul, W_tpow, W_tpow, W_tpow, add_mul, W_add]

omit [Finite ι] [Finite κ] in
/-- If `1` is an entry of `z`, then the metric of `b` is below the one of the products
`z i * b j`. -/
theorem below_tmul_self {z : ι → F} (hz : ∃ i, z i = 1) (b : κ → F) : Below K b (tmul z b) := by
  refine below_of_le fun n => ?_
  have h : (1 : Submodule K F) ≤ W K z n := by
    obtain ⟨i, hi⟩ := hz
    exact Submodule.one_le.2 (Submodule.subset_span ⟨fun _ => i, by simp [tpow, hi]⟩)
  rw [W_tmul]
  exact le_mul_of_one_le_left bot_le h

end Order

/-- The field of fractions of a finitely generated algebra has an embedding tuple that contains
`1`: the nonzero generators of the algebra together with `1`. -/
theorem exists_isEmb (K R : Type w) [Field K] [CommRing R] [IsDomain R] [Algebra K R]
    [Algebra.FiniteType K R] :
    ∃ (s : ℕ) (z : Fin s → FractionRing R), IsEmb K z ∧ ∃ i, z i = 1 := by
  classical
  obtain ⟨S, hS⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra K R).FG)
  let T : Finset R := insert 1 (S.erase 0)
  let z : T → FractionRing R := fun r => algebraMap R (FractionRing R) r.1
  have h1 : z ⟨1, Finset.mem_insert_self _ _⟩ = 1 := map_one _
  have hz : IsEmb K z := by
    refine ⟨⟨⟨1, Finset.mem_insert_self _ _⟩⟩, fun r => ?_, ?_⟩
    · have hr : r.1 ≠ 0 := by
        rcases Finset.mem_insert.1 r.2 with h | h
        · exact h ▸ one_ne_zero
        · exact Finset.ne_of_mem_erase h
      exact fun h => hr ((FaithfulSMul.algebraMap_eq_zero_iff R (FractionRing R)).1 h)
    · let E := IntermediateField.adjoin K {x : FractionRing R | ∃ i j, x = z i / z j}
      have hE (r : R) : algebraMap R (FractionRing R) r ∈ E := by
        have h : Algebra.adjoin K (S : Set R) ≤
            E.toSubalgebra.comap (IsScalarTower.toAlgHom K R (FractionRing R)) := by
          refine Algebra.adjoin_le fun r hr => ?_
          rcases eq_or_ne r 0 with rfl | h0
          · exact zero_mem _
          · have hrT : r ∈ T := Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h0, hr⟩)
            exact IntermediateField.subset_adjoin _ _
              ⟨⟨r, hrT⟩, ⟨1, Finset.mem_insert_self _ _⟩, by rw [h1, div_one]; rfl⟩
        exact h (hS ▸ Algebra.mem_top)
      refine eq_top_iff.2 fun x _ => ?_
      obtain ⟨r, s, -, rfl⟩ := IsFractionRing.div_surjective (A := R) x
      exact div_mem (hE r) (hE s)
  let σ := (Finite.equivFin T).symm
  have : Nonempty (Fin (Nat.card T)) := ⟨σ.symm ⟨1, Finset.mem_insert_self _ _⟩⟩
  exact ⟨Nat.card T, z ∘ σ, isEmb_comp σ.surjective hz, σ.symm ⟨1, Finset.mem_insert_self _ _⟩, by
    rw [Function.comp_apply, σ.apply_symm_apply, h1]⟩

/-! ### Height and degree of a metric -/

section Basic

variable {e : ℝ} {K : Type*} {F : Type*} [Field K] [Field F] [Algebra K F] {μ : Type*}
  {h : μ → F}

theorem height_nonneg (ℓ : GVFHeight e F) (A : EmbMetric K h) : 0 ≤ A.height ℓ :=
  div_nonneg (ℓ.height_nonneg (ne_zero_of_isEmb A.isEmb)) (Nat.cast_nonneg _)

theorem degree_pos (hF : Algebra.trdeg K F < Cardinal.aleph0) (A : EmbMetric K h) :
    0 < A.degree :=
  div_pos (Deg_pos hF A.isEmb) (pow_pos (Nat.cast_pos.2 A.den_pos) _)

/-- The degree of a metric below `h` is at most the degree of `h`. -/
theorem degree_le [Finite μ] (hF : Algebra.trdeg K F < Cardinal.aleph0) (A : EmbMetric K h) :
    A.degree ≤ Deg K h := by
  rw [degree, div_le_iff₀ (pow_pos (Nat.cast_pos.2 A.den_pos) _), mul_comm,
    ← Deg_tpow hF h A.den_pos]
  exact Deg_le_of_below hF A.below

end Basic

/-- The zero entries of a tuple do not count for the height. -/
theorem height_nonzero {e : ℝ} {E : Type*} [Field E] (G : GVFHeight e E) {R : Type*} [Zero R]
    {u : R → E} (hu : u 0 = 0) {n : ℕ} (B : Fin n → R) :
    G.height (fun j : {j // B j ≠ 0} => u (B j)) = G.height (fun i => u (B i)) :=
  G.height_comp_of_forall_eq_zero_or_mem_range Subtype.val (fun i => u (B i)) fun i =>
    or_iff_not_imp_left.2 fun h => ⟨⟨i, fun h0 => h (by rw [h0, hu])⟩, rfl⟩

/-- The computation at the end of `P0102.EmbMetric.exists_move`: the inequality of
`P0102.exists_point_le_vol`, divided by `(k m) ^ (d + 1)`. -/
theorem move_aux {d : ℕ} {c D β V δ k m p : ℝ} (hk : 0 < k) (hm : 0 < m) (hp : 0 < p)
    (h : c * (m ^ d * D) * (p * k * β) ≤ V + δ * (k * m) ^ (d + 1)) :
    c * (p / m) * (D / k ^ d) * β ≤
      (1 + p / m) ^ (d + 1) * (V / (k * (m + p)) ^ (d + 1)) + δ := by
  have h1 : c * (p / m) * (D / k ^ d) * β =
      c * (m ^ d * D) * (p * k * β) / (k * m) ^ (d + 1) := by
    rw [mul_pow, pow_succ, pow_succ]
    field_simp
  have h2 : (1 + p / m) ^ (d + 1) * (V / (k * (m + p)) ^ (d + 1)) =
      V / (k * m) ^ (d + 1) := by
    rw [show 1 + p / m = k * (m + p) / (k * m) by field_simp, div_pow]
    field_simp
  rw [h1, h2, div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
  exact h

/-! ### Positive volume, re-embedding and moving -/

section Main

variable {e : ℝ} {K : Type w} [Field K] [Countable K] [IsAlgClosed K] (H : GVFHeight e K)
  (hpos : ∃ x, 0 < H.ht x) (hS : H.HasS) (R : Type w) [CommRing R] [IsDomain R] [Algebra K R]
  [Algebra.FiniteType K R] (ℓ : GVFHeight e (FractionRing R))
  (hℓ : ∀ {n : ℕ} (x : Fin n → K), ℓ.toFun (algebraMap K (FractionRing R) ∘ x) = H.toFun x)
  {μ : Type*} [Finite μ] {h : μ → FractionRing R}

include hpos hS hℓ

/-- There is a metric of positive volume below `h`: the product of `h` and a constant tuple
`(γ, 1)` with `ht γ > 0`. -/
theorem exists_volume_pos (hh : IsEmb K h) : ∃ A : EmbMetric K h, 0 < A.volume H := by
  have hF := trdeg_fractionRing_lt_aleph0 K R
  have ⟨γ, hγ⟩ := hpos
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    exact hγ.ne' H.ht_zero
  have hc (j : Fin 2) : ![γ, 1] j ≠ 0 := by
    fin_cases j
    · exact hγ0
    · exact one_ne_zero
  have hc0 : ![γ, 1] ≠ 0 := fun h0 => hc 0 (congrFun h0 0)
  have hemb : IsEmb K (tmul h (algebraMap K (FractionRing R) ∘ ![γ, 1])) :=
    hh.tmul fun j => (map_ne_zero (algebraMap K (FractionRing R))).2 (hc j)
  obtain ⟨A, -, hA⟩ := exists_mk (h := h) H ℓ hemb one_pos
    (below_of_le fun n => by rw [W_tmul_const h hc0, W_tpow, one_mul])
  refine ⟨A, ?_⟩
  rw [hA, Nat.cast_one, one_pow, div_one]
  refine lt_of_lt_of_le ?_
    (le_vol_tmul_const H hF h hc0 (exists_secHeight_le H hpos hS R ℓ hℓ hemb))
  rw [H.height_pair]
  have := Deg_pos hF hh
  positivity

/-- Re-embedding for the metrics below `h`: `P0102.reembed` for the tuple of the metric and the
constant `k s`, where `k` is the denominator. -/
theorem exists_reembed (A : EmbMetric K h) {s : ℝ} (hs : 0 ≤ s)
    (hA : 0 < A.volume H - (dimF K (FractionRing R) + 1 : ℕ) * s * A.degree) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ P : EmbMetric K h,
      A.volume H - (dimF K (FractionRing R) + 1 : ℕ) * s * A.degree - δ ≤ P.volume H ∧
        P.height ℓ ≤ A.height ℓ - s + δ := by
  obtain ⟨m, a, k, hk, ha, hb⟩ := A
  simp only [volume, degree, height] at hA ⊢
  set d := dimF K (FractionRing R) with hd
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = vol H a - (d + 1 : ℕ) * (k * s) * Deg K a := ⟨_, rfl⟩
  have hEk : vol H a / (k : ℝ) ^ (d + 1) - (d + 1 : ℕ) * s * (Deg K a / (k : ℝ) ^ d) =
      E / (k : ℝ) ^ (d + 1) := by
    rw [hE, pow_succ]
    field_simp
  rw [hEk] at hA ⊢
  have hE0 : 0 < E := by
    by_contra h0
    exact absurd hA (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h0) (by positivity)))
  have hδk : 0 < δ * (k : ℝ) ^ (d + 1) := by positivity
  obtain ⟨δ₁, h1, h1E, h1δ⟩ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < E ∧ δ₁ ≤ δ * (k : ℝ) ^ (d + 1) / 2 :=
    ⟨min (E / 2) (δ * (k : ℝ) ^ (d + 1) / 2), lt_min (by linarith) (by linarith),
      (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
  obtain ⟨δ₂, h2, h2k, h2δ⟩ : ∃ δ₂ : ℝ, 0 < δ₂ ∧ δ₂ ≤ δ * k ∧ δ₂ ≤ δ * (k : ℝ) ^ (d + 1) / 2 :=
    ⟨min (δ * k) (δ * (k : ℝ) ^ (d + 1) / 2), lt_min (by positivity) (by linarith),
      min_le_left _ _, min_le_right _ _⟩
  obtain ⟨m', p, k', hk0, hp, hpa, hfreq, hht⟩ := reembed H hpos hS R ℓ hℓ ha
    (s := k * s) (by positivity) (v₀ := vol H a - δ₁) (frequently_le_of_lt_vol H (by linarith))
    (by rw [← hd]; linarith) h2
  rw [← hd] at hfreq
  have hvol := le_vol_of_frequently H (exists_secHeight_le H hpos hS R ℓ hℓ hp) hfreq
  have hk0' : (0 : ℝ) < k' := Nat.cast_pos.2 hk0
  refine ⟨⟨m', p, k * k', Nat.mul_pos hk hk0, hp, hpa.trans (below_tpow_tpow hb k')⟩, ?_, ?_⟩
  · simp only [Nat.cast_mul]
    rw [mul_pow, le_div_iff₀ (by positivity)]
    refine le_trans ?_ hvol
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [sub_mul, div_mul_cancel₀ _ (by positivity)]
    linarith
  · simp only [Nat.cast_mul]
    rw [mul_comm (k : ℝ), ← div_div, div_le_iff₀ hk']
    refine hht.trans ?_
    rw [add_mul, sub_mul, div_mul_cancel₀ _ hk'.ne']
    linarith

/-- Moving a metric below `h` in the direction of a tuple `B` of elements of `R`, whose nonzero
entries are a tuple below `h`. For the metric `(a, k)` and `t = p / m` the new metric is
`(a ^ ⊗m ⊗ b ^ ⊗(p k), k (m + p))`, where `b` is the tuple of the nonzero entries of `B`. -/
theorem exists_move {n : ℕ} {B : Fin n → R} (hB : ∃ i, B i ≠ 0) {g : R} (hg : g ≠ 0)
    (hBh : Below K (fun j : {j // B j ≠ 0} => algebraMap R (FractionRing R) (B j)) h)
    (A : EmbMetric K h) {t : ℚ} (ht : 0 < t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A' : EmbMetric K h) (φ : R →ₐ[K] K),
      (1 + t) * A'.height ℓ =
        A.height ℓ + t * ℓ.height (fun i => algebraMap R (FractionRing R) (B i)) ∧
      φ g ≠ 0 ∧ (∃ i, φ (B i) ≠ 0) ∧
      (dimF K (FractionRing R) + 1 : ℕ) * t * A.degree * H.height (fun i => φ (B i)) ≤
        (1 + t) ^ (dimF K (FractionRing R) + 1) * A'.volume H + δ := by
  obtain ⟨m₀, a, k, hk, ha, hb⟩ := A
  set d := dimF K (FractionRing R) with hd
  -- the fraction `t = p / m`
  obtain ⟨p, m, hp, hm, htpm⟩ : ∃ p m : ℕ, 0 < p ∧ 0 < m ∧ (t : ℝ) = p / m := by
    refine ⟨t.num.toNat, t.den, by have := Rat.num_pos.2 ht; omega, t.den_pos, ?_⟩
    have h : ((t.num.toNat : ℤ) : ℝ) = (t.num : ℝ) := by
      rw [Int.toNat_of_nonneg (Rat.num_pos.2 ht).le]
    rw [Rat.cast_def, ← h, Int.cast_natCast]
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  -- the nonzero entries of `B`, and their products
  let b : {j // B j ≠ 0} → FractionRing R := fun j => algebraMap R (FractionRing R) (B j)
  let BB : (Fin (p * k) → {j // B j ≠ 0}) → R := fun f => ∏ i, B (f i)
  have hJ : Nonempty {j // B j ≠ 0} := hB.elim fun i hi => ⟨⟨i, hi⟩⟩
  have hq : 0 < p * k := Nat.mul_pos hp hk
  have hBB0 (f) : BB f ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (f i).2
  have hBB : (fun f => algebraMap R (FractionRing R) (BB f)) = tpow b (p * k) :=
    funext fun f => map_prod _ _ _
  have hbq (f) : tpow b (p * k) f ≠ 0 := by
    rw [← hBB]
    exact fun h0 => hBB0 f ((FaithfulSMul.algebraMap_eq_zero_iff R (FractionRing R)).1 h0)
  -- the point
  obtain ⟨φ, hφg, ⟨f₀, hf₀⟩, hφ⟩ := exists_point_le_vol H hpos hS R ℓ hℓ (ha.tpow hm) BB hBB0 hg
    (ε := δ * (k * m : ℝ) ^ (d + 1)) (by positivity)
  have hφBB (f) : φ (BB f) = ∏ i, φ (B (f i)) := map_prod _ _ _
  have hφ0 : (fun j : {j // B j ≠ 0} => φ (B j)) ≠ 0 := fun h0 =>
    hf₀ ((hφBB f₀).trans (Finset.prod_eq_zero (Finset.mem_univ ⟨0, hq⟩) (congrFun h0 _)))
  have hhφ : H.height (fun f => φ (BB f)) = (p * k : ℕ) * H.height (fun i => φ (B i)) := by
    rw [← height_nonzero H (map_zero φ) B, ← H.height_prod_pi hφ0]
    exact congrArg H.height (funext hφBB)
  rw [hBB, hhφ, Deg_tpow (trdeg_fractionRing_lt_aleph0 K R) a hm, ← hd] at hφ
  -- the new metric
  have hb0 : b ≠ 0 := fun h0 => hJ.elim fun j =>
    j.2 ((FaithfulSMul.algebraMap_eq_zero_iff R (FractionRing R)).1 (congrFun h0 j))
  have hbelow : Below K (tmul (tpow a m) (tpow b (p * k))) (tpow h (k * (m + p))) := by
    have h1 := (below_tmul (below_tpow_tpow hb m) (hBh.tpow (p * k))).trans
      (below_tmul_tpow h (k * m) (p * k))
    rwa [show k * m + p * k = k * (m + p) by ring] at h1
  obtain ⟨A', hA'h, hA'v⟩ := exists_mk H ℓ ((ha.tpow hm).tmul hbq)
    (Nat.mul_pos hk (Nat.add_pos_left hm p)) hbelow
  have hℓ' : ℓ.height (tmul (tpow a m) (tpow b (p * k))) = m * ℓ.height a +
      (p * k : ℕ) * ℓ.height (fun i => algebraMap R (FractionRing R) (B i)) := by
    rw [← height_nonzero ℓ (map_zero (algebraMap R (FractionRing R))) B,
      ← ℓ.height_prod_pi (ne_zero_of_isEmb ha), ← ℓ.height_prod_pi hb0]
    exact ℓ.height_prod (ne_zero_of_isEmb (ha.tpow hm)) fun h0 => hbq f₀ (congrFun h0 f₀)
  refine ⟨A', φ, ?_, hφg, ?_, ?_⟩
  · rw [hA'h, hℓ', htpm]
    simp only [height]
    push_cast
    field_simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hφ0
    exact ⟨j, hj⟩
  · rw [hA'v, htpm, ← hd]
    simp only [degree]
    rw [← hd]
    push_cast at hφ ⊢
    exact move_aux hk' hm' hp' hφ

end Main

end EmbMetric

/-- Over a countable algebraically closed globally valued field with an element of positive
height and with condition (S) there is a volume theory for every height on a function field,
every nonzero tuple and every nonzero element. -/
theorem exists_volumeTheory {e : ℝ} {K : Type w} [Field K] [Countable K] [IsAlgClosed K]
    (H : GVFHeight e K) (hpos : ∃ x, 0 < H.ht x) (hS : H.HasS) (R : Type w) [CommRing R]
    [IsDomain R] [Algebra K R] [Algebra.FiniteType K R] (ℓ : GVFHeight e (FractionRing R))
    (hℓ : ∀ {n : ℕ} (x : Fin n → K), ℓ.toFun (algebraMap K (FractionRing R) ∘ x) = H.toFun x)
    {n : ℕ} (B : Fin n → R) (g : R) (hg : g ≠ 0) (hB : ∃ i, B i ≠ 0) :
    Nonempty (VolumeTheory H R ℓ B g) := by
  obtain ⟨s, z, hz, hz1⟩ := EmbMetric.exists_isEmb K R
  let b : {j // B j ≠ 0} → FractionRing R := fun j => algebraMap R (FractionRing R) (B j)
  have : Nonempty {j // B j ≠ 0} := hB.elim fun i hi => ⟨⟨i, hi⟩⟩
  have hb (j) : b j ≠ 0 := fun h0 =>
    j.2 ((FaithfulSMul.algebraMap_eq_zero_iff R (FractionRing R)).1 h0)
  have hF := trdeg_fractionRing_lt_aleph0 K R
  exact ⟨{
    Metric := EmbMetric K (tmul z b)
    N := dimF K (FractionRing R) + 1
    one_le_N := Nat.le_add_left 1 _
    ht := EmbMetric.height ℓ
    vol := EmbMetric.volume H
    deg := EmbMetric.degree
    ht_nonneg := EmbMetric.height_nonneg ℓ
    deg_pos := EmbMetric.degree_pos hF
    deg_bounded := ⟨Deg K (tmul z b), EmbMetric.degree_le hF⟩
    exists_vol_pos := EmbMetric.exists_volume_pos H hpos hS R ℓ hℓ (hz.tmul hb)
    reembed := fun A _ hs hA _ hδ => EmbMetric.exists_reembed H hpos hS R ℓ hℓ A hs hA hδ
    move := fun A _ ht _ hδ => EmbMetric.exists_move H hpos hS R ℓ hℓ hB hg
      (EmbMetric.below_tmul_self hz1 b) A ht hδ }⟩

end P0102
