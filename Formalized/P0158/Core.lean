module

public import Formalized.P0158.Ends
public import Formalized.P0158.Weak
public import Formalized.P0158.End

/-!
# There is no sequence of random pairs with witnesses

`P0158.false_of_stages`: in a saturated model of a theory without the independence property, for
a partial type `p` of dp-rank at most one, there is no sequence `P0158.Stages p φ lam C`.

By `P0158.exists_event` and `P0158.exists_ends` the witnesses of the first and of the last member
of a random walk are related by a formula `θ` with a probability that is bounded from below. On
the other hand, the last member knows little about the first one (`P0158.Chain.mi_last_le`), the
formula `θ` defines few sets on finite sets of realizations of `p`
(`P0158.exists_card_le_pow_four`), and for every fixed tuple in the place of the last witness the
relation has a small probability, because the fixed elements contain nets. This contradicts
`P0158.prob_lt_of_endEps`.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Filter Cardinal Finset FiniteEntropy

namespace P0158

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type (max u v)} [L.Structure 𝕄] [Nonempty 𝕄]
  [𝕄 ⊨ T] {κ : Cardinal.{max u v}} {l m : ℕ} {p : Set (L.Formula (Fin l))}
  {φ : L.Formula (Fin l ⊕ Fin m)} {lam C : ℝ} [Countable L.Symbols]

/-- **There is no sequence of random pairs with witnesses.** -/
theorem false_of_stages (st : Stages (𝕄 := 𝕄) p φ lam C) (hκ : ℵ₀ < κ)
    (h𝕄 : L.IsSaturated κ 𝕄) (hdp : T.DpRankLE p 1)
    (hNIP : ∀ (α β : Type) [Finite α] [Finite β] (θ : L.Formula (α ⊕ β)),
      ∃ n, ¬ θ.HasIndependencePropertyAt 𝕄 n) : False := by
  classical
  obtain ⟨fr⟩ := exists_frame hNIP st
  have h𝒰 : ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Filter.hyperfilter_le_cofinite
  have hNIP' : ∀ (γ : Type) [Finite γ] (θ' : L.Formula (γ ⊕ Fin l)),
      ∃ n, ¬ θ'.HasIndependencePropertyAt 𝕄 n := fun γ _ θ' => hNIP γ (Fin l) θ'
  choose pfin hpfin1 hpfin2 using fun (r : ℕ) (D : L.Formula (Fin l ⊕ (Fin l ⊕ Fin r))) =>
    exists_finset_not_realize hκ h𝕄 hdp (α := Fin l) (δ := Fin r) D
  obtain ⟨k, δ, hδ, hk⟩ := exists_event fr hκ h𝕄 hdp hNIP h𝒰 pfin hpfin1
  obtain ⟨m', hm'⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 32) st.lam_lt_one
  obtain ⟨r, θ, dθ, γ, hγ, hends⟩ := exists_ends fr hκ h𝕄 hdp hNIP h𝒰 pfin
    (fun r D A hA d hd q q' hq hq' h1 h2 u u' hu hu' c hc hD =>
      hpfin2 r D A hA d hd q q' hq hq' hNIP' h1 h2 u u' hu hu' c hc hD) k hδ hk m'
  -- the formula defines few sets
  obtain ⟨χ, hχ⟩ : ∃ χ : L.Formula (Fin l ⊕ (Fin l ⊕ Fin r)),
      ∀ (w v : Fin l → 𝕄) (z : Fin r → 𝕄),
        χ.Realize (Sum.elim w (Sum.elim v z)) ↔ θ.Realize (Sum.elim v (Sum.elim w z)) :=
    ⟨θ.relabel (Sum.elim (fun v => Sum.inr (Sum.inl v))
      (Sum.elim (fun w => Sum.inl w) fun z => Sum.inr (Sum.inr z))), fun w v z => by
      rw [Formula.realize_relabel]
      congr! 1
      funext x
      rcases x with x | x | x <;> rfl⟩
  obtain ⟨p₀, Cθ, hp₀, hweak⟩ := exists_card_le_pow_four hκ h𝕄 hdp χ
    (hNIP (Fin l) (Fin l ⊕ Fin r) χ)
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = max Cθ 0 := ⟨_, rfl⟩
  have hC'0 : 0 ≤ C' := hC' ▸ le_max_right _ _
  have hCθ : Cθ ≤ C' := hC' ▸ le_max_left _ _
  -- the constants
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = lam ^ m' := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ pow_nonneg st.lam_nonneg _
  have ha1 : a ≤ 1 / 32 := ha ▸ hm'.le
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = (2 + C) / (1 - lam) + 1 := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by
    rw [hc₁]
    have := st.C_nonneg
    have := st.lam_lt_one
    have : 0 ≤ (2 + C) / (1 - lam) := div_nonneg (by linarith) (by linarith)
    linarith
  obtain ⟨e, he⟩ := exists_nat_one_div_lt (endEps_pos (a := a) (c := c₁) (C := C') hγ)
  -- the nets
  obtain ⟨Cs, hCs⟩ : ∃ Cs : Finset (Fin l → (opLang L l).Term Empty),
      ∀ i < fr.netSize l r θ e, (fun x => Term.func
        (Op.net l θ e k.s i x : (opLang L l).Functions r) dθ) ∈ Cs :=
    ⟨(range (fr.netSize l r θ e)).image fun i x => Term.func
      (Op.net l θ e k.s i x : (opLang L l).Functions r) dθ,
      fun i hi => mem_image_of_mem _ (mem_range.2 hi)⟩
  -- a stage
  have hp₀ev : ∀ᶠ j in atTop, ∀ (ω : st.Ω j) (s : Bool × Bool), ∀ ψ ∈ p₀,
      ψ.Realize (st.Z j ω s) := by
    have := (eventually_all_finset p₀).2 fun ψ hψ => st.realize_p ψ (hp₀ hψ)
    exact this.mono fun j hj ω s ψ hψ => hj ψ hψ ω s
  obtain ⟨j, hj, hjp⟩ := ((hends Cs).and (hp₀ev.filter_mono h𝒰)).exists
  -- the relation between the ends, on the realizations of `p₀`
  let Sub := {w : Fin l → 𝕄 // ∀ ψ ∈ p₀, ψ.Realize w}
  let uu : st.Ω j → Sub := fun ω => ⟨st.Z j ω k.s, hjp ω k.s⟩
  let R : Sub → Sub → Prop := fun v x => endRel θ dθ Cs (fr.fix j) v.1 x.1
  have hE1 : ∀ J : Chain (st.Ω j) (2 * m' + 1) → Option (Sub × Sub),
      mi (Chain.weight (st.P j) (st.X j) (st.Y j) (2 * m' + 1)) J (Chain.last (2 * m' + 1)) ≤
        a * entropy (Chain.weight (st.P j) (st.X j) (st.Y j) (2 * m' + 1)) J +
        c₁ * condEntropy (Chain.weight (st.P j) (st.X j) (st.Y j) (2 * m' + 1)) J
          (Chain.first (2 * m' + 1)) := by
    intro J
    rw [ha, hc₁]
    exact Chain.mi_last_le (st.nonneg j) st.lam_nonneg st.lam_lt_one st.C_nonneg
      (fun N {κ'} J W hW => st.info j (Chain (st.Ω j) N) _
        (Chain.weight_nonneg (st.nonneg j) N)
        (Chain.sum_weight (st.nonneg j) (st.sum_one j) N) W hW κ' J) m' J
  have hVC : ∀ (V : Finset Sub) (Tt : Finset Sub),
      (∀ x ∈ Tt, ∀ x' ∈ Tt, (∀ v ∈ V, R v x ↔ R v x') → x = x') →
      (Tt.card : ℝ) ≤ C' * (V.card : ℝ) ^ 4 + 1 := by
    intro V Tt hdist
    rcases V.eq_empty_or_nonempty with hV | hV
    · have h0 : Tt.card ≤ 1 := card_le_one.2 fun x hx x' hx' =>
        hdist x hx x' hx' (by simp [hV])
      have h1 : (Tt.card : ℝ) ≤ 1 := by exact_mod_cast h0
      have h2 : 0 ≤ C' * (V.card : ℝ) ^ 4 := by positivity
      linarith
    · have hsplit := card_filter_add_card_filter_not (s := Tt) fun x : Sub => ∀ c ∈ Cs,
        ¬ θ.Realize (Sum.elim (fun i => fr.fix j (c i))
          (Sum.elim x.1 fun i => fr.fix j (dθ i)))
      have h2 : (Tt.filter fun x : Sub => ¬ ∀ c ∈ Cs,
          ¬ θ.Realize (Sum.elim (fun i => fr.fix j (c i))
            (Sum.elim x.1 fun i => fr.fix j (dθ i)))).card ≤ 1 :=
        card_le_one.2 fun x hx x' hx' => hdist x (mem_filter.1 hx).1 x' (mem_filter.1 hx').1
          fun v _ => iff_of_false (fun h => (mem_filter.1 hx).2 h.2)
            (fun h => (mem_filter.1 hx').2 h.2)
      have h1 := hweak (fun i => fr.fix j (dθ i)) (V.image Subtype.val)
        ((Tt.filter fun x : Sub => ∀ c ∈ Cs,
          ¬ θ.Realize (Sum.elim (fun i => fr.fix j (c i))
            (Sum.elim x.1 fun i => fr.fix j (dθ i)))).image Subtype.val) (hV.image _)
        (fun v hv => by
          obtain ⟨v', -, rfl⟩ := mem_image.1 hv
          exact v'.2)
        (fun w hw => by
          obtain ⟨w', -, rfl⟩ := mem_image.1 hw
          exact w'.2)
        (fun w hw w' hw' hiff => by
          obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
          obtain ⟨x', hx', rfl⟩ := mem_image.1 hw'
          rw [mem_filter] at hx hx'
          exact congrArg Subtype.val (hdist x hx.1 x' hx'.1 fun v hv => by
            have := hiff v.1 (mem_image_of_mem _ hv)
            rw [hχ, hχ] at this
            exact ⟨fun h => ⟨this.1 h.1, hx'.2⟩, fun h => ⟨this.2 h.1, hx.2⟩⟩))
      rw [card_image_of_injective _ Subtype.val_injective,
        card_image_of_injective _ Subtype.val_injective] at h1
      have h3 := h1.trans (mul_le_mul_of_nonneg_right hCθ
        (by positivity : (0 : ℝ) ≤ (V.card : ℝ) ^ 4))
      have h4 : ((Tt.filter fun x : Sub => ∀ c ∈ Cs,
          ¬ θ.Realize (Sum.elim (fun i => fr.fix j (c i))
            (Sum.elim x.1 fun i => fr.fix j (dθ i)))).card : ℝ) +
          (Tt.filter fun x : Sub => ¬ ∀ c ∈ Cs,
            ¬ θ.Realize (Sum.elim (fun i => fr.fix j (c i))
              (Sum.elim x.1 fun i => fr.fix j (dθ i)))).card = Tt.card := by
        exact_mod_cast hsplit
      have h5 : ((Tt.filter fun x : Sub => ¬ ∀ c ∈ Cs,
          ¬ θ.Realize (Sum.elim (fun i => fr.fix j (c i))
            (Sum.elim x.1 fun i => fr.fix j (dθ i)))).card : ℝ) ≤ 1 := by exact_mod_cast h2
      linarith
  have hsmall : ∀ v : Sub, prob (Chain.weight (st.P j) (st.X j) (st.Y j) (2 * m' + 1))
      (fun c => R v (uu (Chain.first (2 * m' + 1) c))) ≤ endEps a c₁ C' γ := by
    intro v
    rw [← cprob_eq_prob]
    obtain ⟨i, hi, hnet⟩ := fr.net_spec j l r θ e k.s (fun x => fr.fix j (dθ x)) v.1
    have h1 : cprob (Chain.weight (st.P j) (st.X j) (st.Y j) (2 * m' + 1))
        (fun c => R v (uu (Chain.first (2 * m' + 1) c))) ≤
        cprob (Chain.weight (st.P j) (st.X j) (st.Y j) (2 * m' + 1)) (fun c =>
          (fun ω => ¬ (θ.Realize (Sum.elim v.1 (Sum.elim (st.Z j ω k.s)
              fun x => fr.fix j (dθ x))) ↔
            θ.Realize (Sum.elim (fun x => (fr.str j).funMap
              (Op.net l θ e k.s i x : (opLang L l).Functions r) fun x => fr.fix j (dθ x))
              (Sum.elim (st.Z j ω k.s) fun x => fr.fix j (dθ x)))))
            (Chain.coord (2 * m' + 1) 0 c)) :=
      cprob_mono (Chain.weight_nonneg (st.nonneg j) _) fun c _ hc hiff => by
        rw [Chain.coord_zero] at hiff
        exact hc.2 _ (hCs i hi) (hiff.1 hc.1)
    have h2 := h1.trans_eq (Chain.cprob_coord (X := st.X j) (Y := st.Y j) (st.nonneg j)
      (2 * m' + 1) 0 fun ω => ¬ (θ.Realize (Sum.elim v.1 (Sum.elim (st.Z j ω k.s)
          fun x => fr.fix j (dθ x))) ↔
        θ.Realize (Sum.elim (fun x => (fr.str j).funMap
          (Op.net l θ e k.s i x : (opLang L l).Functions r) fun x => fr.fix j (dθ x))
          (Sum.elim (st.Z j ω k.s) fun x => fr.fix j (dθ x)))))
    exact (h2.trans hnet).trans he.le
  have hlt := prob_lt_of_endEps ha0 ha1 hc₁0 hC'0 hγ (Chain.weight_nonneg (st.nonneg j) _)
    (Chain.sum_weight (st.nonneg j) (st.sum_one j) _) (Chain.first (2 * m' + 1))
    (Chain.last (2 * m' + 1)) uu uu R hE1 hVC hsmall
  rw [← cprob_eq_prob] at hlt
  have e : cprob (Chain.weight (st.P j) (st.X j) (st.Y j) (2 * m' + 1)) (fun c =>
      endRel θ dθ Cs (fr.fix j) (st.Z j (Chain.coord (2 * m' + 1) (2 * m' + 1) c) k.s)
        (st.Z j (Chain.coord (2 * m' + 1) 0 c) k.s)) =
      cprob (Chain.weight (st.P j) (st.X j) (st.Y j) (2 * m' + 1))
        (fun c => R (uu (Chain.last (2 * m' + 1) c)) (uu (Chain.first (2 * m' + 1) c))) := by
    congr 1
    funext c
    rw [Chain.coord_self, Chain.coord_zero]
  rw [e] at hj
  linarith

end P0158
