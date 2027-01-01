module

public import Formalized.P0160.Conjugates
public import Formalized.P0160.Independence

/-!
# A common algebraic closure for all positions

Let `T` be an algebraically closed field of elements with the position `0` that contains the
elements with support outside of an interval. For every position `p ≠ 0` the values at `p` of the
functions in the ring `P0160.System.rep S a b T` generate a field, and all these fields are
isomorphic. We construct one algebraically closed field `Ω` over this ring, with an embedding `θ p`
into the field of the system for every position, such that the embeddings are compatible with the
shifts that fix the position `0` (`P0160.System.Amalgam`, `P0160.System.nonempty_amalgam`).
-/

@[expose] public section

open P0102 Function

universe w

namespace P0160.System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ}

/-- An algebraically closed field over the ring of functions of the position, with embeddings for
all positions. -/
structure Amalgam (S : System.{w} e) (a b : ℚ) (T : Subfield S.L) where
  /-- The algebraically closed field. -/
  Ω : Type w
  [field : Field Ω]
  [isAlgClosed : IsAlgClosed Ω]
  /-- The homomorphism from the ring of functions. -/
  ι : rep S a b T →+* Ω
  /-- The embedding for a position. -/
  θ : Pos a b → Ω →+* S.L
  θ_ι : ∀ p (z : rep S a b T), θ p (ι z) = (z : Pos a b → S.L) p
  θ_mem : ∀ (p : Pos a b) x, θ p x ∈ S.acomp a b T p
  shift_θ : ∀ {ρ : ℚ ↪o ℚ}, (∀ q, q < a ∨ b < q → ρ q = q) → ρ 0 = 0 → ∀ {p p' : Pos a b},
    ρ p = p' → ∀ x, S.shift ρ (θ p x) = θ p' x
  exists_conjugates : ∀ {n : ℕ} (P : Fin n → Fin 2 → Ω), ∃ (m : ℕ) (σ : Fin m → Ω →+* Ω), 0 < m ∧
    (∀ j z, σ j (ι z) = ι z) ∧ ∃ (δ : rep S a b T) (Q : MvPolynomial (Fin 3) (rep S a b T)),
      ι δ ≠ 0 ∧ MvPolynomial.map ι Q = MvPolynomial.C (ι δ) * ∏ x : Fin m × Fin n,
        (MvPolynomial.X 0 + MvPolynomial.X 1 * MvPolynomial.C (σ x.1 (P x.2 0)) +
          MvPolynomial.X 2 * MvPolynomial.C (σ x.1 (P x.2 1)))

attribute [instance] Amalgam.field Amalgam.isAlgClosed

/-- The field of a closed system is algebraically closed. -/
theorem isAlgClosed_L (hS : S.IsClosed) : IsAlgClosed S.L := by
  refine .of_exists_root _ fun p _ hirr => ?_
  obtain ⟨F, hF⟩ := exists_forall_mem_supp fun n : p.support => p.coeff n
  have h1 : p ∈ Polynomial.lifts (S.supp F).subtype := by
    refine (Polynomial.lifts_iff_coeff_lifts p).2 fun n => ?_
    by_cases hn : n ∈ p.support
    · exact ⟨⟨_, hF ⟨n, hn⟩⟩, rfl⟩
    · exact ⟨0, by simp [Polynomial.notMem_support_iff.1 hn]⟩
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts p).1 h1
  have := hS F
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root q fun h0 => by
    have := hirr.degree_pos
    rw [Polynomial.degree_map, h0] at this
    exact lt_irrefl _ this
  exact ⟨(S.supp F).subtype x, hx.map _⟩

/-- A position on the same side of `0` that depends only on the side. -/
theorem exists_base (h0 : a < 0 ∧ 0 < b) : ∃ base : Pos a b → Pos a b,
    (∀ p, SameSide a b (base p) p) ∧
      ∀ p p' : Pos a b, SameSide a b p p' → base p = base p' := by
  refine ⟨fun p => if 0 < p.1 then ⟨b / 2, ⟨by linarith, by linarith⟩, by linarith [h0.2]⟩ else
    ⟨a / 2, ⟨by linarith, by linarith⟩, by linarith [h0.1]⟩, fun p => ?_, fun p p' h => ?_⟩
  · beta_reduce
    rcases p.2.2.lt_or_gt with h | h
    · rw [ite_eq_right h.not_gt]
      exact .inl ⟨by change a < a / 2; linarith, by change a / 2 < 0; linarith, p.2.1.1, h⟩
    · rw [ite_eq_left h]
      exact .inr ⟨by change 0 < b / 2; linarith, by change b / 2 < b; linarith, h, p.2.1.2⟩
  · beta_reduce
    rcases h with ⟨_, h1, _, h2⟩ | ⟨h1, _, h2, _⟩
    · rw [ite_eq_right h1.not_gt, ite_eq_right h2.not_gt]
    · rw [ite_eq_left h1, ite_eq_left h2]

/-- Every function in the ring is the `l`-th power of a function in the ring, up to sums and
products. So the field of fractions is perfect. -/
theorem perfectField_fractionRing {T : Subfield S.L} [IsDomain (rep S a b T)] (hS : S.IsClosed)
    [IsAlgClosed T] : PerfectField (FractionRing (rep S a b T)) := by
  obtain ⟨l, hl⟩ := ExpChar.exists (FractionRing (rep S a b T))
  have h1 (z : Pos a b → S.L) (hz : z ∈ rep S a b T) : ∃ hz' : z ∈ rep S a b T,
      algebraMap (rep S a b T) (FractionRing (rep S a b T)) ⟨z, hz'⟩ ∈
        (frobenius (FractionRing (rep S a b T)) l).fieldRange := by
    refine rep_induction (P := fun z => ∃ hz' : z ∈ rep S a b T,
      algebraMap (rep S a b T) (FractionRing (rep S a b T)) ⟨z, hz'⟩ ∈
        (frobenius (FractionRing (rep S a b T)) l).fieldRange) (fun c hc => ?_) (fun y hy => ?_)
          (fun z z' => ?_) (fun z z' => ?_) hz
    · obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (⟨c, hc⟩ : T)
        (expChar_pos (FractionRing (rep S a b T)) l)
      refine ⟨const_mem_rep hc, algebraMap (rep S a b T) (FractionRing (rep S a b T))
        ⟨fun _ => (d : S.L), const_mem_rep d.2⟩, ?_⟩
      rw [frobenius_def, ← map_pow]
      exact congrArg _ (Subtype.ext (funext fun p => congrArg Subtype.val hd))
    · have := isAlgClosed_sector (a := a) (b := b) hS {0}
      obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (⟨y, hy⟩ : S.sector a b {0})
        (expChar_pos (FractionRing (rep S a b T)) l)
      refine ⟨copy_mem_rep hy, algebraMap (rep S a b T) (FractionRing (rep S a b T))
        ⟨fun p => S.copy a b 0 p (d : S.L), copy_mem_rep d.2⟩, ?_⟩
      rw [frobenius_def, ← map_pow]
      refine congrArg _ (Subtype.ext (funext fun p => ?_))
      change S.copy a b 0 p d ^ l = S.copy a b 0 p y
      rw [← map_pow]
      exact congrArg _ (congrArg Subtype.val hd)
    · rintro ⟨hz, h⟩ ⟨hz', h'⟩
      exact ⟨add_mem hz hz', by
        have h2 := add_mem h h'
        rwa [← map_add] at h2⟩
    · rintro ⟨hz, h⟩ ⟨hz', h'⟩
      exact ⟨mul_mem hz hz', by
        have h2 := mul_mem h h'
        rwa [← map_mul] at h2⟩
  have h2 : PerfectRing (FractionRing (rep S a b T)) l := by
    refine .ofSurjective _ _ fun x => ?_
    obtain ⟨z, z', _, rfl⟩ := IsFractionRing.div_surjective (A := rep S a b T) x
    obtain ⟨_, h⟩ := h1 z z.2
    obtain ⟨_, h'⟩ := h1 z' z'.2
    exact div_mem h h'
  exact PerfectRing.toPerfectField _ l

/-- **The common algebraic closure.** -/
theorem nonempty_amalgam (hS : S.IsClosed) (h0 : a < 0 ∧ 0 < b) {T : Subfield S.L}
    (hT : T ≤ S.sector a b {0}) [IsAlgClosed T] : Nonempty (Amalgam S a b T) := by
  have := isAlgClosed_L hS
  let ev (p : Pos a b) : rep S a b T →+* S.L :=
    (Pi.evalRingHom (fun _ : Pos a b => S.L) p).comp (rep S a b T).subtype
  have hev (p) : Injective (ev p) := (injective_iff_map_eq_zero _).2 fun z hz =>
    Subtype.ext (eq_zero_of_apply_eq_zero h0 hT z.2 hz)
  obtain ⟨base, hbase, hbase'⟩ := exists_base h0
  have : IsDomain (rep S a b T) :=
    (hev (base ⟨b / 2, ⟨by linarith, by linarith⟩, by linarith [h0.2]⟩)).isDomain
  have := perfectField_fractionRing (S := S) (a := a) (b := b) (T := T) hS
  let Ω := AlgebraicClosure (FractionRing (rep S a b T))
  let ι : rep S a b T →+* Ω := algebraMap _ _
  -- the extensions of the evaluations
  have hext (p : Pos a b) : ∃ θ : Ω →+* S.L, ∀ z, θ (ι z) = (z : Pos a b → S.L) p :=
    exists_extension (F := FractionRing (rep S a b T)) (hev p)
  choose ext hext using hext
  choose ρ hρ hρ0 hρp using fun p => (hbase p).exists_shift_zero h0
  let θ (p : Pos a b) : Ω →+* S.L := (S.shift (ρ p)).comp (ext (base p))
  have hθι (p) (z : rep S a b T) : θ p (ι z) = (z : Pos a b → S.L) p := by
    change S.shift (ρ p) (ext (base p) (ι z)) = _
    rw [hext]
    exact shift_apply_rep h0 hT z.2 (hρ p) (hρ0 p) (hρp p)
  have hmem (p : Pos a b) (ξ : Ω →+* S.L) (hξ : ∀ z, ξ (ι z) = (z : Pos a b → S.L) p) (x : Ω) :
      ξ x ∈ S.acomp a b T p := by
    have h1 (z : Pos a b → S.L) (hz : z ∈ rep S a b T) :
        z p ∈ IntermediateField.adjoin T (S.sector a b {p.1} : Set S.L) := by
      refine rep_induction (P := fun z => z p ∈
        IntermediateField.adjoin T (S.sector a b {p.1} : Set S.L)) (fun c hc => ?_)
          (fun y hy => ?_) (fun _ _ => add_mem) (fun _ _ => mul_mem) hz
      · exact (IntermediateField.adjoin T _).algebraMap_mem ⟨c, hc⟩
      · exact IntermediateField.subset_adjoin _ _ (copy_mem h0 p.2.1 hy)
    have h2 (x : FractionRing (rep S a b T)) : ξ (algebraMap _ Ω x) ∈
        IntermediateField.adjoin T (S.sector a b {p.1} : Set S.L) := by
      obtain ⟨z, z', _, rfl⟩ := IsFractionRing.div_surjective (A := rep S a b T) x
      rw [map_div₀, map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      refine div_mem ?_ ?_
      · exact (hξ z).symm ▸ h1 z z.2
      · exact (hξ z').symm ▸ h1 z' z'.2
    refine mem_acomp.2 ((Algebra.IsAlgebraic.isAlgebraic
      (R := FractionRing (rep S a b T)) x).ringHom_of_comp_eq
        ((ξ.comp (algebraMap _ Ω)).codRestrict (IntermediateField.adjoin T
          (S.sector a b {p.1} : Set S.L)) h2) ξ (RingHom.injective _) rfl)
  refine ⟨{ Ω := Ω, ι := ι, θ := θ, θ_ι := hθι, θ_mem := fun p x => hmem p _ (hθι p) x,
            shift_θ := fun {σ} hσ hσ0 {p p'} hp x => ?_,
            exists_conjugates := fun P =>
              P0160.exists_conjugates (F := FractionRing (rep S a b T)) P }⟩
  -- the shifts agree on the positions `0` and `base p`
  have hside : SameSide a b p p' := by
    rcases p.2.2.lt_or_gt with h | h
    · have h1 := σ.strictMono h
      rw [hσ0, hp] at h1
      exact .inl ⟨p.2.1.1, h, p'.2.1.1, h1⟩
    · have h1 := σ.strictMono h
      rw [hσ0, hp] at h1
      exact .inr ⟨h, p.2.1.2, h1, p'.2.1.2⟩
  have h1 : ext (base p) x ∈ S.sector a b {0, (base p).1} :=
    acomp_le_sector hS hT _ (hmem (base p) _ (hext _) x)
  change S.shift σ (S.shift (ρ p) (ext (base p) x)) = S.shift (ρ p') (ext (base p') x)
  rw [← hbase' p p' hside, S.shift_shift]
  refine shift_eq_of_mem_sector (fun q hq => ?_) (fun q hq => ?_) (hρ p') h1
  · change σ (ρ p q) = ρ p' q
    rcases Finset.mem_insert.1 hq with rfl | hq
    · rw [hρ0, hσ0, hρ0]
    · rw [Finset.mem_singleton.1 hq, hρp, hp, hbase' p p' hside, hρp]
  · change σ (ρ p q) = q
    rw [hρ p q hq, hσ q hq]

end P0160.System
