module

public import Formalized.P0095.Neighbours

/-!
# P0095: finite groups in place of random variables

In a field of characteristic zero, pairs of points are distinguished by means of random variables
whose distributions change only a little under certain translations. In positive characteristic,
finite additive subgroups of the field can take their place, and then the uniform distributions on
these groups do not change at all.

Let `D` be a finite subset of a field `K`, and suppose that every fractional linear transformation
maps exactly one of the points `x e` and `y e` into `D` for only few of the indices `e` in `s`.

* `P0095.CutPos.HalfCopy D V`: for some `c` and some `r ≠ 0`, at least half of the elements `v` of
  the finite group `V` satisfy `c + r * v ∈ D`. Then `V` has at most twice as many elements as `D`
  (`P0095.CutPos.HalfCopy.card_le`).
* `P0095.CutPos.Leads`: a relation between two finite groups `V` and `V'`. It uses an element `u` of
  `K` and the division with remainder by `u - a`.
* `P0095.CutPos.HalfCopy.of_leads`: if `V` leads to `V'` and `D` contains half of a copy of `V`,
  then `D` contains half of a copy of `V'`.
-/

@[expose] public section

open Finset Polynomial

open scoped BigOperators

namespace P0095

namespace CutPos

open Neighbours

/-- The average of a function on a finite group does not change under a translation. -/
theorem expect_add_right {G : Type*} [AddGroup G] [Fintype G] (f : G → ℝ) (g : G) :
    𝔼 v, f (v + g) = 𝔼 v, f v :=
  Fintype.expect_equiv (Equiv.addRight g) _ _ fun _ => rfl

variable {K : Type*} [Field K]

/-- The finite set `D` contains at least half of an affine copy of the finite group `V`: there are
`c` and `r ≠ 0` such that at least half of the elements `v` of `V` satisfy `c + r * v ∈ D`. -/
def HalfCopy (D : Finset K) (V : AddSubgroup K) : Prop :=
  ∃ (_ : Fintype V) (c r : K), r ≠ 0 ∧ 1 / 2 ≤ 𝔼 v : V, ind D (c + r * v)

/-- A finite set contains half of an affine copy of each finite group whose elements it contains. -/
theorem HalfCopy.of_subset {D : Finset K} {V : AddSubgroup K} (hV : Finite V) (h : ∀ v ∈ V, v ∈ D) :
    HalfCopy D V := by
  have := Fintype.ofFinite V
  refine ⟨inferInstance, 0, 1, one_ne_zero, ?_⟩
  have h₁ : ∀ v : V, ind D (0 + 1 * v) = 1 := fun v => by simp [ind, h v v.2]
  simp only [h₁]
  rw [expect_const ⟨0, mem_univ _⟩]
  norm_num

/-- If `D` contains half of an affine copy of `V`, then `V` has at most twice as many elements as
`D`. -/
theorem HalfCopy.card_le {D : Finset K} {V : AddSubgroup K} (h : HalfCopy D V) :
    Nat.card V ≤ 2 * #D := by
  classical
  obtain ⟨_, c, r, hr, h⟩ := h
  have h₁ : 𝔼 v : V, ind D (c + r * v) = #{v : V | c + r * (v : K) ∈ D} / Fintype.card V := by
    rw [expect_eq_sum_div_card]
    simp [ind, sum_boole]
  have h₂ : #{v : V | c + r * (v : K) ∈ D} ≤ #D := by
    refine card_le_card_of_injOn (fun v => c + r * v) (fun v hv => by simpa using hv) ?_
    intro v _ w _ hvw
    exact Subtype.ext (mul_left_cancel₀ hr (add_left_cancel hvw))
  have h₃ : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [h₁, div_le_div_iff₀ two_pos h₃] at h
  have h₄ : (#{v : V | c + r * (v : K) ∈ D} : ℝ) ≤ #D := by exact_mod_cast h₂
  rw [Nat.card_eq_fintype_card]
  have h₅ : (Fintype.card V : ℝ) ≤ 2 * #D := by linarith
  exact_mod_cast h₅

/-- The relation between two groups `V` and `V'` that takes the place of the relation between
consecutive random variables. The group `V'` is finite, and there are an element `u` of `K` outside
of the finite set `Ξ` and a finite group `J` such that

* the multiples of the elements of `J` by `p(u)` lie in `V`, for all `p` in `P`, and
* for all `a` in `A`, the multiples of the elements of `V'` by the elements of `F` can be divided by
  `u - a`, with a quotient in `V` and a remainder in `J`. -/
def Leads (P : Finset K[X]) (A F Ξ : Finset K) (V V' : AddSubgroup K) : Prop :=
  Finite V' ∧ ∃ u ∉ Ξ, ∃ J : AddSubgroup K, Finite J ∧ (∀ p ∈ P, ∀ j ∈ J, j * p.eval u ∈ V) ∧
    ∀ a ∈ A, ∀ h ∈ V', ∀ x ∈ F, ∃ q ∈ V, ∃ R ∈ J, h * x = (u - a) * q + R

/-- **Passing from one group to the next one.** Let `D` be a finite set such that every fractional
linear expression without pole in `T` maps exactly one of the points `x e` and `y e` into `D` for at
most a twentieth of the indices `e` in `s`. Let `T₁` contain exactly one point of at least half of
these pairs, and let the polynomials `P z` and the elements `b z` be given by interpolation. If `V`
leads to `V'` and `D` contains half of an affine copy of `V`, then it also contains half of an
affine copy of `V'`.

For the proof let `H` be the transformation that belongs to `u`, and let `D'` be the preimage of `D`
under the affine map that belongs to the copy of `V`. We choose `v` in `V` and `j` in `J` at random.
If `z` is not in `T₁`, then `j * H z` lies in `V`, and so `v + j * H z` is uniformly distributed on
`V` and falls into `D'` with probability at least one half. Since few pairs are separated, there is
`z` in `T₁` such that the element `Z = v + j * H z` still falls into `D'` with a large probability.
The distribution of `Z` is invariant under the translations by `h * x e / (u - b z)` for `h` in
`V'`. Few pairs are separated by the affine maps, too. So for every `h` in `V'` it rarely happens
that exactly one of the elements `Z` and `Z + h * (y e - x e) / (u - b z)` lies in `D'`, on average
over `e`. Hence there are `e` and a value of `Z` such that `Z + h * (y e - x e) / (u - b z)` lies in
`D'` for more than half of all `h` in `V'`. -/
theorem HalfCopy.of_leads [DecidableEq K] {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {x y : ι → K} (hne : ∀ e ∈ s, x e ≠ y e) {T T₁ D : Finset K}
    (hT₁ : #s ≤ 2 * #{e ∈ s | ¬(x e ∈ T₁ ↔ y e ∈ T₁)}) (hxT : ∀ e ∈ s, x e ∈ T)
    (hyT : ∀ e ∈ s, y e ∈ T)
    (hfew : ∀ a b c d : K, (∀ z ∈ T, c * z + d ≠ 0) →
      ∑ e ∈ s, |ind D ((a * x e + b) / (c * x e + d)) - ind D ((a * y e + b) / (c * y e + d))| ≤
        #s / 20)
    {b : K → K} {P : K → K[X]} {Ξ : Finset K} (hb : ∀ y ∈ T₁, b y ∈ Ξ)
    (hH : ∀ u ∉ Ξ, ∃ κ γ : K, (∀ z ∈ T \ T₁, z + γ ≠ 0 ∧ κ / (z + γ) = (P z).eval u) ∧
      ∀ y ∈ T₁, y + γ ≠ 0 ∧ κ / (y + γ) = (P y).eval u + (u - b y)⁻¹)
    {V V' : AddSubgroup K} (hV : HalfCopy D V)
    (h : Leads ((T ∪ T₁).image P) (T₁.image b) (s.image x) Ξ V V') : HalfCopy D V' := by
  obtain ⟨_, c, r, hr, hhalf⟩ := hV
  obtain ⟨_, u, hu, J, _, hJP, hdiv⟩ := h
  have := Fintype.ofFinite J
  have := Fintype.ofFinite V'
  obtain ⟨κ, γ, hH₀, hH₁⟩ := hH u hu
  have hpole : ∀ z ∈ T, 1 * z + γ ≠ 0 := by
    intro z hz
    rw [one_mul]
    by_cases hz₁ : z ∈ T₁
    · exact (hH₁ z hz₁).1
    · exact (hH₀ z (mem_sdiff.2 ⟨hz, hz₁⟩)).1
  -- the points outside of `T₁`
  have hlow : ∀ z ∈ T, z ∉ T₁ →
      1 / 2 ≤ 𝔼 ω : V × J, ind D (c + r * (ω.1 + ω.2 * (κ / (z + γ)))) := by
    intro z hz hz₁
    refine hhalf.trans (le_of_eq ?_)
    rw [(hH₀ z (mem_sdiff.2 ⟨hz, hz₁⟩)).2, ← univ_product_univ, expect_product, expect_comm]
    refine ((expect_congr rfl fun j _ => ?_).trans (expect_const ⟨0, mem_univ _⟩ _)).symm
    exact expect_add_right (fun v : V => ind D (c + r * v))
      ⟨j * (P z).eval u, hJP _ (mem_image_of_mem P (mem_union_left _ hz)) j j.2⟩
  -- a point of `T₁` with a large probability
  obtain ⟨z, hz, hlarge⟩ := exists_large (W := (univ : Finset (V × J))) (D := D) hs hT₁
    ⟨0, mem_univ _⟩ (Y := fun z ω => c + r * (ω.1 + ω.2 * (κ / (z + γ)))) (fun ω _ => by
      have h₂ : ∀ z ∈ T, ((c + r * ω.1) * z + ((c + r * ω.1) * γ + r * ω.2 * κ)) /
          (1 * z + γ) = c + r * (ω.1 + ω.2 * (κ / (z + γ))) := by
        intro z hz
        have h₃ := hpole z hz
        rw [one_mul] at h₃ ⊢
        field_simp
        ring
      refine (le_of_eq (sum_congr rfl fun e he => ?_)).trans
        (hfew (c + r * ω.1) ((c + r * ω.1) * γ + r * ω.2 * κ) 1 γ hpole)
      rw [h₂ _ (hxT e he), h₂ _ (hyT e he)])
    (fun e he => hlow _ (hxT e he)) fun e he => hlow _ (hyT e he)
  simp only [(hH₁ z hz).2] at hlarge
  have hσ₀ : u - b z ≠ 0 := sub_ne_zero.2 fun h => hu (h ▸ hb z hz)
  have hσ : (u - b z) * (u - b z)⁻¹ = 1 := mul_inv_cancel₀ hσ₀
  let Z : V × J → K := fun ω => ω.1 + ω.2 * ((P z).eval u + (u - b z)⁻¹)
  -- the distribution of `Z` is invariant
  have hinv : ∀ h ∈ V', ∀ e ∈ s, ∀ f : K → ℝ,
      𝔼 ω, f (Z ω + h * x e * (u - b z)⁻¹) = 𝔼 ω, f (Z ω) := by
    intro h hh e he f
    obtain ⟨q, hq, R, hR, hqR⟩ := hdiv (b z) (mem_image_of_mem b hz) h hh (x e)
      (mem_image_of_mem x he)
    have h₁ : R * (P z).eval u ∈ V := hJP _ (mem_image_of_mem P (mem_union_right _ hz)) R hR
    refine (expect_congr rfl fun ω _ => ?_).trans (expect_add_right (fun ω => f (Z ω))
      ((⟨q - R * (P z).eval u, sub_mem hq h₁⟩, ⟨R, hR⟩) : V × J))
    congr 1
    simp only [Z, Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add]
    linear_combination (u - b z)⁻¹ * hqR + q * hσ
  by_contra hcon
  refine false_of_small (K := K) (D := D) hs (W := (univ : Finset (V × J)))
    (H := (univ : Finset V')) ⟨0, mem_univ _⟩ (Z := Z)
    (t := fun e h => h * (y e - x e) * (u - b z)⁻¹) (g := fun v => c + r * v)
    (by linarith) (fun h _ => ?_) fun e he ζ => ?_
  · have h₁ : ∀ e ∈ s, 𝔼 ω, |ind D (c + r * Z ω) -
        ind D (c + r * (Z ω + h * (y e - x e) * (u - b z)⁻¹))| =
        𝔼 ω, |ind D (c + r * (Z ω + h * x e * (u - b z)⁻¹)) -
          ind D (c + r * (Z ω + h * y e * (u - b z)⁻¹))| := by
      intro e he
      rw [← hinv h h.2 e he fun v =>
        |ind D (c + r * v) - ind D (c + r * (v + h * (y e - x e) * (u - b z)⁻¹))|]
      refine expect_congr rfl fun ω _ => ?_
      rw [show Z ω + h * x e * (u - b z)⁻¹ + h * (y e - x e) * (u - b z)⁻¹ =
        Z ω + h * y e * (u - b z)⁻¹ by ring]
    rw [sum_congr rfl h₁, ← expect_sum_comm]
    refine (expect_le (a := (#s / 20 : ℝ)) ⟨0, mem_univ _⟩ fun ω _ => ?_).trans (by linarith)
    refine (le_of_eq (sum_congr rfl fun e he => ?_)).trans (hfew (r * h * (u - b z)⁻¹)
      (c + r * Z ω) 0 1 fun _ _ => by simp)
    have h₃ : ∀ v : K, (r * h * (u - b z)⁻¹ * v + (c + r * Z ω)) / (0 * v + 1) =
        c + r * (Z ω + h * v * (u - b z)⁻¹) := fun v => by
      rw [zero_mul, zero_add, div_one]
      ring
    rw [h₃, h₃]
  · by_contra! h₁
    refine hcon ⟨inferInstance, c + r * ζ, r * ((y e - x e) * (u - b z)⁻¹), mul_ne_zero hr
      (mul_ne_zero (sub_ne_zero.2 (hne e he).symm) (inv_ne_zero hσ₀)), h₁.trans (le_of_eq ?_)⟩
    refine expect_congr rfl fun h _ => ?_
    congr 1
    ring

end CutPos

end P0095
