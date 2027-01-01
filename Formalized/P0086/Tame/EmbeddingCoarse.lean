module

public import Formalized.P0086.Tame.ArtinSchreierFinite
public import Formalized.P0086.Tame.ResidueExtension
import Formalized.Common.HahnField.RelClosed
import Formalized.Common.ValuedExtension
import Formalized.P0086.General.SaturatedEmbedding
import Formalized.P0086.Tame.Embedding
import Formalized.P0086.Tame.EmbeddingImmediate
import Formalized.P0086.Tame.SaturatedGerm
import Formalized.P0086.Tame.SortValues

/-!
# P0086: an embedding theorem for fields with a tame coarsening

Let `(U, W)` be a saturated valued field of characteristic `p`, and let `X` be a valuation ring of
`U` that contains `W`, such that `(U, X)` is tame and its residue field is Artin–Schreier finite.
Let `E` be a subfield on which both valuations are the same and whose value group is divisible and
not trivial. Let `(F, V)` be a small perfect henselian extension of `E` with the same residue field
in which `E` is relatively algebraically closed. We show that `F` has an embedding into `(U, W)`
over `E` (`P0086.Tame.exists_ringHom_of_coarsening`).

The field `F` is amalgamated with a tame subfield `L` of `(U, X)`. By the embedding theorem for tame
fields, the amalgam is embedded in a saturated extension of `(U, X)`. So finitely many conditions
that hold in `F` can be satisfied in `(U, X)`. Since strict inequalities for `X` imply strict
inequalities for `W`, and since `E` has the same residue field as `F`, this is sufficient.
-/

@[expose] public section

open Cardinal Filter FirstOrder FirstOrder.Language HahnField IntermediateField IsLocalRing TauCeti
  ValuationSubring

universe u

namespace P0086.Tame

/-- The map of residue fields is surjective if every residue is the residue of an element of the
smaller field. -/
theorem residueFieldMap_surjective_of_forall {K L : Type*} [Field K] [Field L] [Algebra K L]
    {V : ValuationSubring K} {W : ValuationSubring L} (hW : W.comap (algebraMap K L) = V)
    (h : ∀ y ∈ W, ∃ x : K, W.valuation (y - algebraMap K L x) < 1) :
    Function.Surjective (residueFieldMap hW) := by
  intro r
  obtain ⟨y, rfl⟩ := residue_surjective r
  obtain ⟨x, hx⟩ := h y y.2
  have hxW : algebraMap K L x ∈ W := by
    have h1 := W.toSubring.sub_mem y.2 ((W.valuation_le_one_iff _).1 hx.le)
    rwa [sub_sub_cancel] at h1
  have hxV : x ∈ V := by rwa [← hW]
  refine ⟨residue V ⟨x, hxV⟩, ?_⟩
  rw [residueFieldMap_residue, eq_comm, residue_eq_residue_iff]
  exact hx

/-- **Embeddings into an ultrapower for the coarser valuation.** In the situation of the embedding
theorem, `F` has an embedding over `E` into an ultrapower of `U` that preserves the values with
respect to the coarser valuation ring `X`. -/
theorem exists_ringHom_germ_of_coarsening {E F U : Type u} [Field E] [Field F] [Field U]
    [PerfectField E] [PerfectField F] (p : ℕ) [Fact p.Prime] [CharP F p] [Algebra E F]
    {V : ValuationSubring F} [HenselianLocalRing V] {X : ValuationSubring U} {h : E →+* U}
    (hXh : X.comap h = V.comap (algebraMap E F)) (hE : V.comap (algebraMap E F) ≠ ⊤)
    (hdiv : ∀ (e : E) (n : ℕ), n ≠ 0 →
      ∃ e' : E, V.valuation (algebraMap E F e' ^ n) = V.valuation (algebraMap E F e))
    (hrel : ∀ y : F, IsAlgebraic E y → ∃ c : E, algebraMap E F c = y)
    (hres : ∀ x ∈ V, ∃ c : E, V.valuation (x - algebraMap E F c) < 1) (hX : X.IsTame)
    (hAF : IsArtinSchreierFinite (ResidueField X)) :
    ∃ (J : Type u) (D : Ultrafilter J) (β : F →+* (D : Filter J).Germ U),
      (X.germ D).comap β = V ∧
        ∀ e : E, β (algebraMap E F e) = Germ.constRingHom U (D : Filter J) (h e) := by
  let _ : Algebra E U := h.toAlgebra
  have heq (x y : E) : X.valuation (h x) = X.valuation (h y) ↔
      V.valuation (algebraMap E F x) = V.valuation (algebraMap E F y) := by
    rw [← X.valuation_comap_eq_iff, hXh, V.valuation_comap_eq_iff]
  have hdivU (e : E) (n : ℕ) (hn : n ≠ 0) :
      ∃ e' : E, X.valuation (algebraMap E U e' ^ n) = X.valuation (algebraMap E U e) := by
    obtain ⟨e', he'⟩ := hdiv e n hn
    refine ⟨e', ?_⟩
    rw [← map_pow] at he' ⊢
    exact (heq _ _).2 he'
  -- the tame field `L` and the amalgam
  obtain ⟨L, I, Y, hYX, hLT, hind, hLalg, hLres, hLval⟩ := exists_isTame_residueExtension hX hdivU
  have hVX : V.comap (algebraMap E F) = (X.comap (algebraMap L U)).comap (algebraMap E L) :=
    hXh.symm
  obtain ⟨M, _, XM, f, g, hMT, hfg, hfV, hgL, hMres⟩ :=
    exists_isTame_amalgam p hVX hE hrel hres hLT hYX hind hLalg
  have hgval (x y : L) : XM.valuation (g x) = XM.valuation (g y) ↔
      X.valuation (x : U) = X.valuation (y : U) := by
    rw [← XM.valuation_comap_eq_iff, hgL]
    exact X.valuation_comap_eq_iff (algebraMap L U)
  -- the value group of `L` is divisible
  have hdivL (l : L) (n : ℕ) (hn : n ≠ 0) :
      ∃ l' : L, XM.valuation (g l' ^ n) = XM.valuation (g l) := by
    obtain ⟨e, he⟩ := hLval l
    obtain ⟨e', he'⟩ := hdivU e n hn
    refine ⟨algebraMap E L e', ?_⟩
    rw [← map_pow, hgval]
    exact he'.trans he.symm
  have hMh : HenselianLocalRing XM := (isTame_iff.1 hMT).1
  have hgtop : XM.comap g ≠ ⊤ := by
    intro h1
    refine hE ?_
    rw [hVX, ← hgL, h1]
    exact ValuationSubring.ext _ _ fun _ => iff_of_true trivial trivial
  -- the sort map to a saturated extension of an ultrapower of `U`
  obtain ⟨I', D, q, hq0, hqle, hqmul, hqt⟩ := exists_values hgtop hdivL
  obtain ⟨S, _, XS, ε, hεX, hS, hST, J, D', j, hjX, hj⟩ :=
    exists_saturated_germ X D (Order.succ (max #M ℵ₀))
  let γ : (D : Filter I').Germ L →+* (D : Filter I').Germ U := (algebraMap L U).mapGerm _
  let t : L →+* S := (ε.comp (Germ.constRingHom U (D : Filter I'))).comp (algebraMap L U)
  have hγX : (XS.comap ε).comap γ = (XM.comap g).germ D := by
    rw [hεX, germ_comap_mapGerm, hgL]
  have hSle (x y : (D : Filter I').Germ L) : XS.valuation (ε (γ x)) ≤ XS.valuation (ε (γ y)) ↔
      ((XM.comap g).germ D).valuation x ≤ ((XM.comap g).germ D).valuation y := by
    rw [← hγX, (XS.comap ε).valuation_comap_le_iff, XS.valuation_comap_le_iff]
  have hSeq {x y : (D : Filter I').Germ L}
      (hxy : ((XM.comap g).germ D).valuation x = ((XM.comap g).germ D).valuation y) :
      XS.valuation (ε (γ x)) = XS.valuation (ε (γ y)) :=
    le_antisymm ((hSle _ _).2 hxy.le) ((hSle _ _).2 hxy.ge)
  have hγc (l : L) : γ (Germ.constRingHom L (D : Filter I') l) =
      Germ.constRingHom U (D : Filter I') (algebraMap L U l) :=
    RingHom.mapGerm_coe _ _ fun _ => l
  have ht : XS.comap t = XM.comap g := by
    have h1 : ((XS.comap ε).comap (Germ.constRingHom U (D : Filter I'))).comap (algebraMap L U) =
        XM.comap g := by rw [hεX, germ_comap_constRingHom, hgL]
    exact h1
  obtain ⟨r, hr, hrt⟩ := exists_isSortMap_of_values ht hMres (q := fun m => ε (γ (q m)))
    (by rw [hq0, map_zero, map_zero]) (fun x y => by rw [hSle, hqle])
    (fun x y => by rw [← map_mul, ← map_mul]; exact hSeq (hqmul x y))
    (fun l => (hSeq (hqt l)).trans (by rw [hγc]; rfl))
  -- the residue field of the amalgam is the residue field of `U`
  have hAFL : IsArtinSchreierFinite (ResidueField (X.comap (algebraMap L U))) :=
    hAF.of_ringEquiv (RingEquiv.ofBijective (residueFieldMap rfl)
      ⟨RingHom.injective _, residueFieldMap_surjective_of_forall rfl hLres⟩).symm
  have hAFM : IsArtinSchreierFinite (ResidueField XM) := by
    let _ : Algebra L M := g.toAlgebra
    exact hAFL.of_ringEquiv (RingEquiv.ofBijective (residueFieldMap (K := L) (L := M) hgL)
      ⟨RingHom.injective _, residueFieldMap_surjective_of_forall (K := L) (L := M) hgL hMres⟩)
  obtain ⟨z, hz, hzr⟩ := exists_ringHom_follows_of_isTame hS
    ((le_max_right _ _).trans (Order.le_succ _))
    (by simp) hMT (hST hX) hr hAFM (i := g)
    (by rw [hgL]; exact hLT) (fun y n l hn hy => by
      obtain ⟨l', hl'⟩ := hdivL l n hn
      refine ⟨l', (pow_left_inj₀ zero_le zero_le hn).1 ?_⟩
      rw [← map_pow, ← map_pow, hy, hl']) hrt
  have hzX : XS.comap z = XM := Follows.comap_eq hr hzr
  refine ⟨J, D', j.comp (z.comp f), ?_, fun e => ?_⟩
  · have h1 : (((X.germ D').comap j).comap z).comap f = V := by rw [hjX, hzX, hfV]
    exact h1
  · have h1 : f (algebraMap E F e) = g (algebraMap E L e) := DFunLike.congr_fun hfg e
    have h2 : z (g (algebraMap E L e)) = t (algebraMap E L e) := DFunLike.congr_fun hz _
    rw [RingHom.comp_apply, RingHom.comp_apply, h1, h2]
    exact hj (h e)

/-- **The embedding theorem for fields with a tame coarsening.** Let `(U, W)` be a `κ`-saturated
valued field, and let `X` be a valuation ring of `U` such that `X` is coarser than `W`, `(U, X)` is
tame, and the residue field of `X` is Artin–Schreier finite. Let `h` be an embedding of `E` into `U`
for which both valuations of `U` induce the valuation of `E`, and let the value group of `E` be
divisible and not trivial. Let `(F, V)` be a perfect henselian extension of `E` of characteristic
`p` with fewer than `κ` elements that has the same residue field and in which `E` is relatively
algebraically closed. Then `h` extends to an embedding of the valued field `F` into `(U, W)`. -/
theorem exists_ringHom_of_coarsening {E F U : Type u} [Field E] [Field F] [Field U]
    [PerfectField E] [PerfectField F] (p : ℕ) [Fact p.Prime] [CharP F p] [Algebra E F]
    {V : ValuationSubring F} [HenselianLocalRing V] {W X : ValuationSubring U} {κ : Cardinal.{u}}
    (hU : letI := W.valStructure; valLang.IsSaturated κ U) (hκ : ℵ₀ ≤ κ) (hF : #F < κ)
    (hWX : ∀ x y : U, X.valuation x < X.valuation y → W.valuation x < W.valuation y)
    {h : E →+* U} (hWh : W.comap h = V.comap (algebraMap E F))
    (hXh : X.comap h = V.comap (algebraMap E F)) (hE : V.comap (algebraMap E F) ≠ ⊤)
    (hdiv : ∀ (e : E) (n : ℕ), n ≠ 0 →
      ∃ e' : E, V.valuation (algebraMap E F e' ^ n) = V.valuation (algebraMap E F e))
    (hrel : ∀ y : F, IsAlgebraic E y → ∃ c : E, algebraMap E F c = y)
    (hres : ∀ x ∈ V, ∃ c : E, V.valuation (x - algebraMap E F c) < 1) (hX : X.IsTame)
    (hAF : IsArtinSchreierFinite (ResidueField X)) :
    ∃ f : F →+* U, (∀ e : E, f (algebraMap E F e) = h e) ∧ W.comap f = V := by
  classical
  let := W.valStructure
  obtain ⟨J, D, β, hβV, hβ⟩ :=
    exists_ringHom_germ_of_coarsening p hXh hE hdiv hrel hres hX hAF
  have hE' : #E < κ := (mk_le_of_injective (algebraMap E F).injective).trans_lt hF
  let Λ := (E ⊕ {P : MvPolynomial F ℤ // MvPolynomial.aeval id P = 0}) ⊕
    {q : F × F // V.valuation q.1 < V.valuation q.2}
  let T (k : Λ) (u : F → U) : Prop := k.elim
    (Sum.elim (fun e => u (algebraMap E F e) = h e)
      fun P : {P : MvPolynomial F ℤ // MvPolynomial.aeval id P = 0} =>
        MvPolynomial.aeval u P.1 = 0)
    fun q : {q : F × F // V.valuation q.1 < V.valuation q.2} =>
      W.valuation (u q.1.1) < W.valuation (u q.1.2)
  -- the conditions are expressed by formulas
  have hT (k : Λ) : ∃ θ : valLang.Formula (E ⊕ F), ∀ u : F → U,
      θ.Realize (Sum.elim h u) ↔ T k u := by
    rcases k with (e | P) | q
    · refine ⟨(Term.var (Sum.inr (algebraMap E F e))).equal (Term.var (Sum.inl e)), fun u => ?_⟩
      simp [T]
    · obtain ⟨θ, hθ⟩ := exists_realize_iff_valuation_eq W (MvPolynomial.rename Sum.inr P.1)
        (0 : MvPolynomial (E ⊕ F) ℤ)
      refine ⟨θ, fun u => (hθ _).trans ?_⟩
      rw [MvPolynomial.aeval_rename, Sum.elim_comp_inr, map_zero, map_zero, W.valuation.zero_iff]
      rfl
    · obtain ⟨θ, -, hθ⟩ := ValuationSubring.exists_isQF_realize_iff_valuation_le.{_, u}
        (MvPolynomial.X (Sum.inr q.1.2)) (MvPolynomial.X (Sum.inr q.1.1) : MvPolynomial (E ⊕ F) ℤ)
      refine ⟨∼θ, fun u => Formula.realize_not.trans ((hθ U W _).not.trans ?_)⟩
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, not_le]
      rfl
  obtain ⟨u, hu⟩ := hU.exists_forall_of_finset hκ (by simpa using hE') (by simpa using hF) _ hT
    fun s => by
      choose f hf using fun y => Quotient.exists_rep (β y)
      -- every condition holds almost everywhere
      have key : ∀ k ∈ s, ∀ᶠ n in (D : Filter J), T k fun y => f y n := by
        rintro ((e | P) | q) -
        · exact Germ.coe_eq.1 ((hf _).trans (hβ e))
        · have h1 : MvPolynomial.aeval β P.1 = 0 := by
            have h2 := (map_aeval_int β id P.1).symm
            rw [P.2, map_zero] at h2
            exact h2
          have h2 : (β : F → (D : Filter J).Germ U) =
              fun y => ((f y : J → U) : (D : Filter J).Germ U) := funext fun y => (hf y).symm
          rw [h2] at h1
          exact Germ.coe_eq.1 ((Germ.aeval_coe_eq (D : Filter J) f P.1).symm.trans h1)
        · have h1 : (X.germ D).valuation (β q.1.1) < (X.germ D).valuation (β q.1.2) := by
            rw [← (X.germ D).valuation_comap_lt_iff, hβV]
            exact q.2
          rw [← hf q.1.1, ← hf q.1.2] at h1
          have h2 := (valuation_germ_lt_iff X (D := D) (f := f q.1.1) (g := f q.1.2)).1 h1
          exact h2.mono fun n hn => hWX _ _ hn
      obtain ⟨n, hn⟩ := ((Filter.eventually_all_finset s).2 key).exists
      exact ⟨fun y => f y n, hn⟩
  obtain ⟨f, hf⟩ := exists_ringHom_eq_of_forall_aeval (u := u) fun P h0 => hu (.inl (.inr ⟨P, h0⟩))
  have hfe (e : E) : f (algebraMap E F e) = h e := (hf _).trans (hu (.inl (.inl e)))
  have hlt {y y' : F} (hy : V.valuation y < V.valuation y') :
      W.valuation (f y) < W.valuation (f y') := by
    rw [hf, hf]
    exact hu (.inr ⟨(y, y'), hy⟩)
  refine ⟨f, hfe, ValuationSubring.ext _ _ fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · by_contra hyV
    have h1 : V.valuation 1 < V.valuation y := by
      rw [map_one, ← not_le, V.valuation_le_one_iff]
      exact hyV
    have h2 := hlt h1
    rw [map_one, map_one, ← not_le, W.valuation_le_one_iff] at h2
    exact h2 hy
  · obtain ⟨e, he⟩ := hres y hy
    have h1 : W.valuation (f y - h e) < 1 := by
      have h2 := hlt (y := y - algebraMap E F e) (y' := 1) (by rwa [map_one])
      rwa [map_sub, hfe, map_one, map_one] at h2
    have h2 : algebraMap E F e ∈ V := by
      have h3 := V.toSubring.sub_mem hy ((V.valuation_le_one_iff _).1 he.le)
      rwa [sub_sub_cancel] at h3
    have h3 : h e ∈ W := by
      have h4 : e ∈ W.comap h := by rw [hWh]; exact h2
      exact h4
    have h4 := W.toSubring.add_mem ((W.valuation_le_one_iff _).1 h1.le) h3
    rw [sub_add_cancel] at h4
    exact h4

end P0086.Tame
