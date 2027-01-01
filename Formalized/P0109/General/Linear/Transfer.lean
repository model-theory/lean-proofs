module

public import Formalized.P0109.General.Linear.Coordinates
public import Formalized.P0109.General.Linear.DataDefinable

/-!
# Definable groups without normal abelian subgroups

Let `R` be an o-minimal expansion of an ordered field, and let `G` be an infinite group that is
definable in `R`. Suppose that elements of `G` with finitely many conjugates and definable abelian
normal subgroups of `G` are trivial. Then `G` is isomorphic to a group of finite index in the
automorphism group of a Lie algebra over `R` with non-degenerate Killing form
(`exists_lieData_of_field`).

We know this for the enlargement of `G` in a saturated extension `K` of `R` (`exists_lieData`). The
structure constants of the Lie algebra, the parameters in the definition of the representation, and
the representatives of the cosets satisfy a definable condition, so there are such data in `R`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v w

namespace P0109.General

section Restrict

variable {R K : Type*} [Field R] [Field K] (j : R →+* K) {n : ℕ} {c : Fin n → Fin n → Fin n → R}

/-- The structure constants in the larger field. -/
def mapConst (c : Fin n → Fin n → Fin n → R) : Fin n → Fin n → Fin n → K := fun i k l => j (c i k l)

theorem brk_mapConst (x y : Fin n → R) :
    brk (mapConst j c) (j ∘ x) (j ∘ y) = j ∘ brk c x y := by
  funext k
  simp only [brk, mapConst, Function.comp_apply, map_sum, map_mul]

theorem mulVec_map (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    (A.map j).mulVec (j ∘ x) = j ∘ A.mulVec x := by
  funext i
  change ∑ k, j (A i k) * j (x k) = j (∑ k, A i k * x k)
  simp only [map_sum, map_mul]

theorem comp_injective : Function.Injective fun x : Fin n → R => j ∘ x := fun _ _ h =>
  funext fun i => j.injective (congrFun h i)

theorem IsLieConst.of_map (h : IsLieConst (mapConst j c)) : IsLieConst c := by
  constructor
  · intro x
    refine comp_injective j ?_
    beta_reduce
    rw [← brk_mapConst, h.self]
    funext i
    exact (map_zero j).symm
  · intro x y z
    refine comp_injective j ?_
    beta_reduce
    have h₁ : j ∘ (brk c (brk c x y) z + brk c y (brk c x z)) =
        j ∘ brk c (brk c x y) z + j ∘ brk c y (brk c x z) := funext fun i => map_add j _ _
    rw [h₁]
    simp only [← brk_mapConst]
    exact h.leibniz _ _ _

theorem kil_mapConst (x y : Fin n → R) :
    kil (mapConst j c) (j ∘ x) (j ∘ y) = j (kil c x y) := by
  have h : ∀ k : Fin n, (Pi.single k 1 : Fin n → K) = j ∘ (Pi.single k 1 : Fin n → R) := fun k =>
    funext fun i => by
      rw [Function.comp_apply, Pi.single_apply, Pi.single_apply]
      split_ifs
      · exact (map_one j).symm
      · exact (map_zero j).symm
  simp only [kil, map_sum, h, brk_mapConst, Function.comp_apply]

theorem IsConstAut.of_map {A : Matrix (Fin n) (Fin n) R}
    (h : IsConstAut (mapConst j c) (A.map j)) : IsConstAut c A := by
  obtain ⟨⟨B, h₁, h₂⟩, h₃⟩ := h
  constructor
  · have h₄ : IsUnit (A.map j) := ⟨⟨_, B, h₁, h₂⟩, rfl⟩
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      isUnit_iff_ne_zero, map_ne_zero, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det] at h₄
    obtain ⟨u, rfl⟩ := h₄
    exact ⟨↑u⁻¹, u.mul_inv, u.inv_mul⟩
  · intro x y
    refine comp_injective j ?_
    beta_reduce
    rw [← mulVec_map, ← brk_mapConst, h₃, mulVec_map, mulVec_map, brk_mapConst]

end Restrict

variable {L : Language.{u, v}} {R : Type w} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [L.IsOrdered] [L.Structure R] [L.OrderedStructure R] [L.IsOMinimal R] [DefinableField L R]

omit [LinearOrder R] [IsStrictOrderedRing R] [L.IsOrdered] [L.OrderedStructure R] [L.IsOMinimal R]
  [DefinableField L R] in
/-- An automorphism over `R` is an automorphism over the extension. -/
theorem IsConstAut.map (E : SaturatedExtension L R) {n : ℕ} {c : Fin n → Fin n → Fin n → R}
    {A : Matrix (Fin n) (Fin n) R} (h : IsConstAut c A) :
    IsConstAut (mapConst E.jHom c) (A.map E.jHom) := by
  obtain ⟨⟨B, h₁, h₂⟩, h₃⟩ := h
  have hc {X : Type _} [PlotSpace E.Λ E.K X] (i k l : Fin n) :
      E.Λ.DefinableOver E.params fun _ : X => mapConst E.jHom c i k l :=
    .const ((E.Λ.dcl E.K).le_closure _ ⟨c i k l, rfl⟩)
  have hA {X : Type _} [PlotSpace E.Λ E.K X] (i k : Fin n) :
      E.Λ.DefinableOver E.params fun _ : X => (A.map E.jHom) i k :=
    .const ((E.Λ.dcl E.K).le_closure _ ⟨A i k, rfl⟩)
  refine ⟨⟨B.map E.jHom, ?_, ?_⟩, ?_⟩
  · rw [← Matrix.map_mul, h₁, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, h₂, Matrix.map_one _ (map_zero _) (map_one _)]
  · refine E.forall_of_forall (.forall_tuple (.eq_tuple
      (definableOver_mulVec hA (definableOver_brk hc .fst .snd))
      (definableOver_brk hc (definableOver_mulVec hA .fst) (definableOver_mulVec hA .snd))))
      fun x => ?_
    refine E.forall_of_forall (.eq_tuple
      (definableOver_mulVec hA (definableOver_brk hc (E.definableOver_const x) .id))
      (definableOver_brk hc (definableOver_mulVec hA (E.definableOver_const x))
        (definableOver_mulVec hA .id))) fun y => ?_
    change (A.map E.jHom).mulVec (brk (mapConst E.jHom c) (E.jHom ∘ x) (E.jHom ∘ y)) =
      brk (mapConst E.jHom c) ((A.map E.jHom).mulVec (E.jHom ∘ x))
        ((A.map E.jHom).mulVec (E.jHom ∘ y))
    rw [brk_mapConst, mulVec_map, h₃, mulVec_map, mulVec_map, brk_mapConst]

omit [LinearOrder R] [IsStrictOrderedRing R] [L.IsOrdered] [L.OrderedStructure R] [L.IsOMinimal R]
  [DefinableField L R] in
/-- If the Killing form is non-degenerate over the extension, then it is non-degenerate over `R`. -/
theorem IsNondegConst.of_map (E : SaturatedExtension L R) {n : ℕ}
    {c : Fin n → Fin n → Fin n → R} (h : IsNondegConst (mapConst E.jHom c)) :
    IsNondegConst c := by
  intro x hx
  have hc {X : Type _} [PlotSpace E.Λ E.K X] (i k l : Fin n) :
      E.Λ.DefinableOver E.params fun _ : X => mapConst E.jHom c i k l :=
    .const ((E.Λ.dcl E.K).le_closure _ ⟨c i k l, rfl⟩)
  have h₁ {X : Type _} [PlotSpace E.Λ E.K X] (k : Fin n) :
      E.Λ.DefinableOver E.params fun _ : X => (Pi.single k 1 : Fin n → E.K) := by
    refine .const_tuple fun i => ?_
    rw [Pi.single_apply]
    split_ifs
    · exact DefinableOver.one.mem_dcl
    · exact DefinableOver.zero.mem_dcl
  have h₂ := h (E.jHom ∘ x) (E.forall_of_forall (.eq (.sum fun k => (DefinableOver.apply k).comp
    (definableOver_brk hc (E.definableOver_const x) (definableOver_brk hc .id (h₁ k)))) .zero)
      fun y => (kil_mapConst E.jHom x y).trans (by rw [hx, map_zero]))
  refine comp_injective E.jHom (h₂.trans ?_)
  funext i
  exact (map_zero E.jHom).symm

/-- **Definable groups without normal abelian subgroups.** Let `G` be an infinite group that is
definable in an o-minimal expansion `R` of an ordered field. Suppose that elements of `G` with
finitely many conjugates and definable abelian normal subgroups of `G` are trivial. Then `G` is a
group of finite index in the automorphism group of a Lie algebra on `R ^ n` with non-degenerate
Killing form, where `0 < n`. -/
theorem exists_lieData_of_field {G : Type w} [Group G] [PlotSpace L R G] [IsSort L R G]
    [DefinableMul L R G] [Infinite G]
    (H1 : ∀ g : G, {x | ∃ z : G, z * g * z⁻¹ = x}.Finite → g = 1)
    (H2 : ∀ H : Subgroup G, H.Normal → L.DefinableOver (univ : Set R) (fun g : G => g ∈ H) →
      (∀ a ∈ H, ∀ b ∈ H, a * b = b * a) → H = ⊥) :
    ∃ (n : ℕ) (c : Fin n → Fin n → Fin n → R) (M : G → Matrix (Fin n) (Fin n) R) (m : ℕ)
      (F : Fin m → Matrix (Fin n) (Fin n) R), 0 < n ∧
      (∀ i j, L.DefinableOver (univ : Set R) fun g => M g i j) ∧ IsLieData c M F := by
  obtain ⟨E⟩ := exists_saturatedExtension L R
  obtain ⟨n, e, hn, he, hinj, hgen⟩ := exists_generic_coordinates (G := G) E
  obtain ⟨N⟩ := exists_enlargement (E := E) he hinj
  obtain ⟨c, M, m, F, hM, hdata⟩ := exists_lieData E.big (hgen N) (N.eq_one_of_finite_conj hinj H1)
    (N.eq_bot_of_commute he hinj H2)
  -- the representation as a member of a definable family
  let q : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
  have h₁ : E.Λ.IsDefinableSetOver (univ : Set E.K) {z : Fin n ⊕ Fin (n * n) → E.K |
      ∃ s : N.S, pt E.Λ E.K s = z ∘ Sum.inl ∧ ∀ i k, M s i k = z (Sum.inr (q (i, k)))} :=
    .exists_pointGroup (.and
      (.eq_tuple (.point .snd) (.pi fun i => (DefinableOver.apply (Sum.inl i)).comp .fst))
      (.forall_finite fun i => .forall_finite fun k => .eq ((hM i k).comp .snd)
        ((DefinableOver.apply _).comp .fst)))
  obtain ⟨r, p, 𝓕, -, h𝓕, h𝓕p⟩ := h₁.exists_family
  let μ : (Fin r → E.K) → N.S → Matrix (Fin n) (Fin n) E.K := fun p s =>
    Matrix.of fun i k => pickTuple {a | Sum.elim (pt E.Λ E.K s) a ∈ 𝓕 p} (q (i, k))
  have hμ {X : Type _} [PlotSpace E.Λ E.K X] {p : X → Fin r → E.K} {s : X → N.S}
      (hp : E.Λ.DefinableOver E.params p) (hs : E.Λ.DefinableOver E.params s) (i k : Fin n) :
      E.Λ.DefinableOver E.params fun x => μ (p x) (s x) i k := by
    refine (DefinableOver.apply (q (i, k))).comp (definableOver_pickTuple (.ofPred ?_))
    exact .mem ((h𝓕.mono (empty_subset _)).comp (hp.comp .fst))
      (.sumElim (.point (hs.comp .fst)) .snd)
  have hμM : ∀ s, μ p s = M s := by
    intro s
    have h₂ : ∀ a, Sum.elim (pt E.Λ E.K s) a ∈ 𝓕 p ↔ ∀ i k, M s i k = a (q (i, k)) := by
      intro a
      rw [h𝓕p]
      constructor
      · rintro ⟨s', h₃, h₄⟩
        rw [Sum.elim_comp_inl] at h₃
        rw [← pt_injective h₃]
        exact h₄
      · exact fun h => ⟨s, rfl, h⟩
    have h₃ : pickTuple {a | Sum.elim (pt E.Λ E.K s) a ∈ 𝓕 p} ∈
        {a | Sum.elim (pt E.Λ E.K s) a ∈ 𝓕 p} := by
      refine pickTuple_mem (L := E.Λ) ?_ ⟨fun k => M s (q.symm k).1 (q.symm k).2,
        (h₂ _).2 fun i k => by rw [q.symm_apply_apply]⟩
      simp only [h₂]
      exact .forall_finite fun i => .forall_finite fun k => .eq
        (.const ((E.Λ.dcl E.K).le_closure _ (mem_univ _))) (.apply _)
    exact Matrix.ext fun i k => ((h₂ _).1 h₃ i k).symm
  -- the conditions on the parameters are definable, so there are such parameters in `R`
  let I : Type := (Fin r ⊕ Fin n × Fin n × Fin n) ⊕ Fin m × Fin n × Fin n
  let P : (I → E.K) → Prop := fun z => IsLieData (fun i k l => z (.inl (.inr (i, k, l))))
    (μ fun i => z (.inl (.inl i))) fun l => Matrix.of fun i k => z (.inr (l, i, k))
  have hP : E.Λ.DefinableOver E.params P := by
    refine definableOver_isLieData (fun i k l => .apply _) (hμ (.pi fun i => ?_) .snd)
      fun l i k => .apply _
    exact (DefinableOver.apply (Sum.inl (Sum.inl i))).comp .fst
  obtain ⟨v, hv⟩ := E.exists_mem hP ⟨Sum.elim (Sum.elim p fun a => c a.1 a.2.1 a.2.2)
    fun a => F a.1 a.2.1 a.2.2, by
      have h₂ : μ p = M := funext hμM
      change IsLieData c (μ p) F
      rwa [h₂]⟩
  let c₁ : Fin n → Fin n → Fin n → R := fun i k l => v (.inl (.inr (i, k, l)))
  let F₁ : Fin m → Matrix (Fin n) (Fin n) R := fun l => Matrix.of fun i k => v (.inr (l, i, k))
  let p₁ : Fin r → R := fun i => v (.inl (.inl i))
  have hv' : IsLieData (mapConst E.jHom c₁) (μ (E.j ∘ p₁)) fun l => (F₁ l).map E.jHom := hv
  -- the representation over `R`
  obtain ⟨g, hg, hgμ⟩ := E.exists_restrict (β := Fin n × Fin n)
    (f := fun x a => μ (E.j ∘ p₁) (ofPt E.Λ N.S x) a.1 a.2)
    (.pi fun a => hμ (E.definableOver_const p₁) definableOver_ofPt a.1 a.2)
  let M₁ : G → Matrix (Fin n) (Fin n) R := fun x => toMat (g (e x))
  have hM₁ : ∀ x, (M₁ x).map E.jHom = μ (E.j ∘ p₁) (N.incl x) := by
    intro x
    refine Matrix.ext fun i k => ?_
    have h₂ := congrFun (hgμ (e x)) (i, k)
    rw [← N.pt_incl, ofPt_pt] at h₂
    exact h₂.symm
  have hmap : Function.Injective fun A : Matrix (Fin n) (Fin n) R => A.map E.jHom :=
    Matrix.map_injective E.jHom.injective
  refine ⟨n, c₁, M₁, m, F₁, hn, fun i k => (DefinableOver.apply (i, k)).comp (hg.comp he), ?_⟩
  refine ⟨hv'.isLieConst.of_map, hv'.isNondegConst.of_map E, fun s t => hmap ?_, fun s t hst => ?_,
    fun s => IsConstAut.of_map E.jHom ?_, fun i => (hv'.isConstAut_rep i).of_map, fun A hA => ?_⟩
  · beta_reduce
    rw [Matrix.map_mul, hM₁, hM₁, hM₁, map_mul, hv'.map_mul]
  · refine N.incl_injective hinj (hv'.injective ?_)
    rw [← hM₁, ← hM₁, hst]
  · rw [hM₁]
    exact hv'.isConstAut _
  · obtain ⟨i, hi⟩ := hv'.exists_eq _ (hA.map E)
    obtain ⟨x, hx⟩ := N.exists_of_exists (P := fun s => A.map E.jHom = (F₁ i).map E.jHom *
      μ (E.j ∘ p₁) s) (definableOver_eq_matrix
        (fun i k => .const ((E.Λ.dcl E.K).le_closure _ ⟨A i k, rfl⟩)) (definableOver_mul_matrix
          (fun a b => .const ((E.Λ.dcl E.K).le_closure _ ⟨F₁ i a b, rfl⟩))
          (hμ (E.definableOver_const p₁) .id))) hi
    refine ⟨i, x, hmap ?_⟩
    beta_reduce
    rw [hx, Matrix.map_mul, hM₁]

end P0109.General
