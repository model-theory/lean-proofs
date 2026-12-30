module

public import Formalized.P0038.Amalgam.Basic
public import Formalized.P0038.Frame.Good
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Frames for the union of a chain of groups

Let the group `G` be the union of an increasing sequence of groups `Gn n`. This file studies the
class of the frames for `G` such that all restrictions to the groups `Gn n` are good and `Gn n` is
tower-strong in the restriction to `Gn m` for `n ≤ m`. These frames are faithful, they have the
extension property, and all groups `Gn n` are strong.

The linear maps from a module `X` to the ambient division ring `L` are described by the functionals
on the vector space `X →₀ L` that vanish on a subspace of relations. The relations for `G` are the
union of the relations for the groups `Gn n`. So the existence of a linear map with given properties
can be tested on finitely many relations, and these come from one of the groups `Gn n`.

* `P0038.IsUnion`: the group is the union of a sequence of groups.
* `P0038.UnionFrame`: the class of frames.
* `P0038.Frame.relations`, `P0038.Frame.exists_isLin_iff`: relations and linear maps.
* `P0038.UnionFrame.faithful`, `P0038.UnionFrame.star`, `P0038.UnionFrame.strong`.
-/

@[expose] public section

namespace P0038

variable {Gn : ℕ → Type} [∀ n, Group (Gn n)] {G : Type} [Group G]

/-- The group `G` is the **union** of the sequence of groups `Gn n`, with the embeddings
`i : Gn n → Gn m` for `n ≤ m` and `s n : Gn n → G`. -/
structure IsUnion (i : ∀ {n m : ℕ}, n ≤ m → Gn n →* Gn m) (s : ∀ n, Gn n →* G) : Prop where
  injective : ∀ n, Function.Injective (s n)
  comm : ∀ {n m : ℕ} (h : n ≤ m), (s m).comp (i h) = s n
  exists_eq : ∀ x, ∃ n y, s n y = x

namespace IsUnion

variable {i : ∀ {n m : ℕ}, n ≤ m → Gn n →* Gn m} {s : ∀ n, Gn n →* G}

theorem s_i (hG : IsUnion i s) {n m : ℕ} (h : n ≤ m) (y : Gn n) : s m (i h y) = s n y :=
  DFunLike.congr_fun (hG.comm h) y

theorem injective_i (hG : IsUnion i s) {n m : ℕ} (h : n ≤ m) : Function.Injective (i h) :=
  fun x y hxy => hG.injective n (by rw [← hG.s_i h, ← hG.s_i h, hxy])

theorem i_self (hG : IsUnion i s) (n : ℕ) (x : Gn n) : i le_rfl x = x :=
  hG.injective n (hG.s_i _ x)

theorem i_i (hG : IsUnion i s) {n m l : ℕ} (h : n ≤ m) (h' : m ≤ l) (x : Gn n) :
    i h' (i h x) = i (h.trans h') x :=
  hG.injective l (by rw [hG.s_i, hG.s_i, hG.s_i])

/-- Every element of the union is in all but finitely many of the groups. -/
theorem exists_ge (hG : IsUnion i s) (n : ℕ) (x : G) : ∃ m, n ≤ m ∧ ∃ y, s m y = x := by
  obtain ⟨k, y, rfl⟩ := hG.exists_eq x
  exact ⟨max n k, le_max_left _ _, i (le_max_right _ _) y, hG.s_i _ y⟩

/-- A finite subset of the union is contained in one of the groups. -/
theorem exists_finset (hG : IsUnion i s) (S : Finset G) : ∃ n, ∀ x ∈ S, ∃ y, s n y = x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a S _ ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm, y, rfl⟩ := hG.exists_ge n a
    refine ⟨m, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨y, rfl⟩
    · obtain ⟨z, rfl⟩ := hn x hx
      exact ⟨i hm z, hG.s_i hm z⟩

/-- Compatible homomorphisms from the groups `Gn n` to a monoid have a common extension to the
union. -/
theorem exists_lift (hG : IsUnion i s) {M : Type} [Monoid M] (f : ∀ n, Gn n →* M)
    (hf : ∀ n m (h : n ≤ m) x, f m (i h x) = f n x) : ∃ g : G →* M, ∀ n x, g (s n x) = f n x := by
  choose N y hy using hG.exists_eq
  have key (n : ℕ) (x : Gn n) : f (N (s n x)) (y (s n x)) = f n x := by
    rw [← hf _ (max (N (s n x)) n) (le_max_left _ _), ← hf n _ (le_max_right (N (s n x)) n)]
    exact congrArg _ (hG.injective _ (by rw [hG.s_i, hG.s_i, hy]))
  refine ⟨
    { toFun := fun x => f (N x) (y x)
      map_one' := ?_
      map_mul' := fun a b => ?_ }, key⟩
  · have h := key 0 1
    rwa [map_one, map_one] at h
  · obtain ⟨n, -, a, rfl⟩ := hG.exists_ge 0 a
    obtain ⟨m, hm, b, rfl⟩ := hG.exists_ge n b
    rw [← hG.s_i hm a, ← map_mul, key, key, key, map_mul]

end IsUnion

/-- The class of frames for the union of a sequence of groups. -/
structure UnionFrame (i : ∀ {n m : ℕ}, n ≤ m → Gn n →* Gn m) (s : ∀ n, Gn n →* G) (F : Frame G) :
    Prop where
  good_res : ∀ n, (F.res (s n)).Good
  towerStrong_res : ∀ {n m : ℕ} (h : n ≤ m), (F.res (s m)).TowerStrong (i h)

/-! ### Relations -/

/-- The relations between the points of a module: a function `f` from the module `X` to `L` is
additive, and linear for the coefficients and for the group `H`, if and only if the linear map
`X →₀ L → L` that it defines vanishes on this subspace. -/
noncomputable def Frame.relations {H X : Type} [Group H] [AddCommGroup X] (F : Frame G)
    (A : SMod F.act X) (φ : H →* G) : Submodule F.L (X →₀ F.L) :=
  Submodule.span F.L
    ({z | ∃ x y, z = Finsupp.single (x + y) 1 - Finsupp.single x 1 - Finsupp.single y 1} ∪
      {z | ∃ q x, z = Finsupp.single (A.q q x) 1 - Finsupp.single x (F.ι q)} ∪
      {z | ∃ h x, z = Finsupp.single (A.g (φ h) x) 1 - Finsupp.single x (F.γ (φ h))})

/-- Linear maps and functionals that vanish on the relations. -/
theorem Frame.exists_isLin_iff {H X : Type} [Group H] [AddCommGroup X] {F : Frame G}
    {A : SMod F.act X} {φ : H →* G} (f : X → F.L) :
    (∃ f' : X →+ F.L, (A.res φ).IsLin ((F.res φ).space F.L) f' ∧ ∀ x, f' x = f x) ↔
      F.relations A φ ≤ LinearMap.ker (Finsupp.linearCombination F.L f) := by
  constructor
  · rintro ⟨f', hf', h⟩
    obtain rfl : (f' : X → F.L) = f := funext h
    refine Submodule.span_le.2 ?_
    rintro _ ((⟨x, y, rfl⟩ | ⟨q, x, rfl⟩) | ⟨a, x, rfl⟩)
    · simp [Finsupp.linearCombination_single]
    · have h1 : f' (A.q q x) = F.ι q * f' x := hf'.map_q q x
      simp [Finsupp.linearCombination_single, h1]
    · have h1 : f' (A.g (φ a) x) = F.γ (φ a) * f' x := hf'.map_g a x
      simp [Finsupp.linearCombination_single, h1]
  · intro h
    have h₁ (x y : X) : f (x + y) = f x + f y := by
      have := h (Submodule.subset_span (Or.inl (Or.inl ⟨x, y, rfl⟩)))
      simpa [Finsupp.linearCombination_single, sub_sub, sub_eq_zero] using this
    have h₂ (q : F.Q) (x : X) : f (A.q q x) = F.ι q * f x := by
      have := h (Submodule.subset_span (Or.inl (Or.inr ⟨q, x, rfl⟩)))
      simpa [Finsupp.linearCombination_single, sub_eq_zero] using this
    have h₃ (a : H) (x : X) : f (A.g (φ a) x) = F.γ (φ a) * f x := by
      have := h (Submodule.subset_span (Or.inr ⟨a, x, rfl⟩))
      simpa [Finsupp.linearCombination_single, sub_eq_zero] using this
    exact ⟨AddMonoidHom.mk' f h₁, ⟨h₂, h₃⟩, fun _ => rfl⟩

/-- A functional is determined by its values on the basis. -/
theorem linearCombination_single_one {L X : Type*} [DivisionRing L] (g : (X →₀ L) →ₗ[L] L) :
    Finsupp.linearCombination L (fun x => g (Finsupp.single x 1)) = g :=
  Finsupp.lhom_ext fun x c => by
    rw [Finsupp.linearCombination_single, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- A functional that vanishes on the relations gives a linear map. -/
theorem Frame.exists_isLin_of_functional {H X : Type} [Group H] [AddCommGroup X] {F : Frame G}
    {A : SMod F.act X} {φ : H →* G} (g : (X →₀ F.L) →ₗ[F.L] F.L)
    (hg : F.relations A φ ≤ LinearMap.ker g) :
    ∃ f : X →+ F.L, (A.res φ).IsLin ((F.res φ).space F.L) f ∧
      ∀ x, f x = g (Finsupp.single x 1) := by
  refine (Frame.exists_isLin_iff fun x => g (Finsupp.single x 1)).2 ?_
  rwa [linearCombination_single_one]

/-- The functional of a linear map vanishes on the relations. -/
theorem Frame.linearCombination_eq_zero {H X : Type} [Group H] [AddCommGroup X] {F : Frame G}
    {A : SMod F.act X} {φ : H →* G} {f : X →+ F.L}
    (hf : (A.res φ).IsLin ((F.res φ).space F.L) f) {z : X →₀ F.L} (hz : z ∈ F.relations A φ) :
    Finsupp.linearCombination F.L f z = 0 :=
  (Frame.exists_isLin_iff f).1 ⟨f, hf, fun _ => rfl⟩ hz

/-- A functional `f` on `V` factors through the linear map `J : V → V'` by a functional that
vanishes on the subspace `R` of `V'`, if `f` vanishes on all vectors whose images are in `R`. -/
theorem exists_functional {L V V' W : Type*} [DivisionRing L] [AddCommGroup V] [Module L V]
    [AddCommGroup V'] [Module L V'] [AddCommGroup W] [Module L W] (J : V →ₗ[L] V')
    (R : Submodule L V') (f : V →ₗ[L] W) (h : ∀ v, J v ∈ R → f v = 0) :
    ∃ g : V' →ₗ[L] W, (∀ v, g (J v) = f v) ∧ R ≤ LinearMap.ker g := by
  let J' : V →ₗ[L] V' ⧸ R := R.mkQ.comp J
  have hJ : LinearMap.ker J' ≤ LinearMap.ker f := fun v hv =>
    h v ((Submodule.Quotient.mk_eq_zero R).1 hv)
  obtain ⟨r, hr⟩ := ((LinearMap.ker J').liftQ J' le_rfl).exists_leftInverse_of_injective
    (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  refine ⟨((LinearMap.ker J').liftQ f hJ).comp (r.comp R.mkQ), fun v => ?_, fun v hv => ?_⟩
  · have h1 := LinearMap.congr_fun hr ((LinearMap.ker J').mkQ v)
    exact congrArg ((LinearMap.ker J').liftQ f hJ) h1
  · have h1 : R.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero R).2 hv
    change (LinearMap.ker J').liftQ f hJ (r (R.mkQ v)) = 0
    rw [h1, map_zero, map_zero]

namespace UnionFrame

variable {i : ∀ {n m : ℕ}, n ≤ m → Gn n →* Gn m} {s : ∀ n, Gn n →* G} {F : Frame G}

theorem relations_mono (hG : IsUnion i s) {X : Type} [AddCommGroup X] (A : SMod F.act X)
    {n m : ℕ} (h : n ≤ m) : F.relations A (s n) ≤ F.relations A (s m) := by
  refine Submodule.span_mono (Set.union_subset_union_right _ ?_)
  rintro _ ⟨a, x, rfl⟩
  exact ⟨i h a, x, by rw [hG.s_i]⟩

/-- The relations for the union are the union of the relations for the groups of the sequence. -/
theorem mem_relations_iff (hG : IsUnion i s) {X : Type} [AddCommGroup X] (A : SMod F.act X)
    (n : ℕ) (z : X →₀ F.L) :
    z ∈ F.relations A (MonoidHom.id G) ↔ ∃ m, n ≤ m ∧ z ∈ F.relations A (s m) := by
  constructor
  · intro hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      rcases hz with hz | ⟨a, x, rfl⟩
      · exact ⟨n, le_rfl, Submodule.subset_span (Or.inl hz)⟩
      · obtain ⟨m, hm, y, rfl⟩ := hG.exists_ge n a
        exact ⟨m, hm, Submodule.subset_span (Or.inr ⟨y, x, rfl⟩)⟩
    | zero => exact ⟨n, le_rfl, zero_mem _⟩
    | add z w _ _ hz hw =>
      obtain ⟨m, hm, hz⟩ := hz
      obtain ⟨l, hl, hw⟩ := hw
      exact ⟨max m l, hm.trans (le_max_left _ _),
        add_mem (relations_mono hG A (le_max_left _ _) hz)
          (relations_mono hG A (le_max_right _ _) hw)⟩
    | smul c z _ hz =>
      obtain ⟨m, hm, hz⟩ := hz
      exact ⟨m, hm, Submodule.smul_mem _ c hz⟩
  · rintro ⟨m, -, hz⟩
    refine Submodule.span_mono (Set.union_subset_union_right _ ?_) hz
    rintro _ ⟨a, x, rfl⟩
    exact ⟨s m a, x, rfl⟩

/-- The generated division subring for the union is the union of the generated division subrings for
the groups of the sequence. -/
theorem exists_mem_gen (hG : IsUnion i s) (F : Frame G) {x : F.L} (hx : x ∈ F.gen) :
    ∃ n, x ∈ (F.res (s n)).gen := by
  have hmono {n m : ℕ} (h : n ≤ m) : (F.res (s n)).gen ≤ (F.res (s m)).gen :=
    Subfield.closure_mono (Set.union_subset_union_right _ (by
      rintro _ ⟨g, rfl⟩
      exact ⟨i h g, congrArg F.γ (hG.s_i h g)⟩))
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with ⟨q, rfl⟩ | ⟨g, rfl⟩
    · exact ⟨0, ((F.res (s 0)).genι q).2⟩
    · obtain ⟨n, y, rfl⟩ := hG.exists_eq g
      exact ⟨n, ((F.res (s n)).genγ y).2⟩
  | one => exact ⟨0, one_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hx⟩ := hx
    obtain ⟨m, hy⟩ := hy
    exact ⟨max n m, add_mem (hmono (le_max_left _ _) hx) (hmono (le_max_right _ _) hy)⟩
  | neg x _ hx =>
    obtain ⟨n, hx⟩ := hx
    exact ⟨n, neg_mem hx⟩
  | inv x _ hx =>
    obtain ⟨n, hx⟩ := hx
    exact ⟨n, inv_mem hx⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n, hx⟩ := hx
    obtain ⟨m, hy⟩ := hy
    exact ⟨max n m, mul_mem (hmono (le_max_left _ _) hx) (hmono (le_max_right _ _) hy)⟩

/-- The frames of the class are faithful. -/
theorem faithful (hF : UnionFrame i s F) (hG : IsUnion i s) : F.Faithful := by
  intro a ha
  obtain ⟨n, hn⟩ := hG.exists_finset a.support
  have hb : Set.BijOn (s n) (s n ⁻¹' a.support) a.support :=
    ⟨fun _ h => h, (hG.injective n).injOn, fun x hx => by
      obtain ⟨y, rfl⟩ := hn x hx
      exact ⟨y, hx, rfl⟩⟩
  have h0 := (hF.good_res n).faithful .refl (a.comapDomain (s n) hb.injOn)
    ((Finsupp.sum_comapDomain (s n) a (fun g q => F.ι q • F.γ g) hb).trans ha)
  ext x
  by_contra hx
  obtain ⟨y, rfl⟩ := hn x (Finsupp.mem_support_iff.2 hx)
  exact hx (DFunLike.congr_fun h0 y)

/-- The frames of the class have the extension property. -/
theorem star (hF : UnionFrame i s F) (hG : IsUnion i s) : F.Star := by
  intro P M _ _ A B j hj hjl hTF f hf
  have key (z : P →₀ F.L) (hz : Finsupp.lmapDomain F.L F.L j z ∈
      F.relations B (MonoidHom.id G)) : Finsupp.linearCombination F.L f z = 0 := by
    obtain ⟨n, -, hz⟩ := (mem_relations_iff hG B 0 _).1 hz
    obtain ⟨f', hf', h⟩ := (hF.good_res n).star P M (A.res (s n)) (B.res (s n)) j hj
      (hjl.res (s n)) (hTF.res (s n)) f (hf.res (s n))
    have h0 := Frame.linearCombination_eq_zero hf' hz
    rw [Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain] at h0
    rwa [show (f' : M → F.L) ∘ j = f from funext h] at h0
  obtain ⟨g, hg, hgR⟩ := exists_functional _ _ _ key
  obtain ⟨f', hf', h⟩ := Frame.exists_isLin_of_functional g hgR
  refine ⟨f', hf', fun p => (h (j p)).trans ?_⟩
  have h1 := hg (Finsupp.single p 1)
  rwa [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.linearCombination_single,
    one_smul] at h1

/-- The groups of the sequence are strong in the frames of the class. -/
theorem strong (hF : UnionFrame i s F) (hG : IsUnion i s) (n : ℕ) : F.Strong (s n) := by
  intro P W _ _ _ A j hj hjl f hf
  let RP := F.relations A (MonoidHom.id G)
  have key (z : RP) (hz : Finsupp.lmapDomain F.L F.L j z ∈ F.relations (F.space W) (s n)) :
      Finsupp.linearCombination F.L f z = 0 := by
    obtain ⟨m, hm, hz'⟩ := (mem_relations_iff hG A n _).1 z.2
    have hf' : ((A.res (s m)).res (i hm)).IsLin (((F.res (s m)).res (i hm)).space F.L) f := by
      have h : (A.res ((s m).comp (i hm))).IsLin ((F.res ((s m).comp (i hm))).space F.L) f := by
        rw [hG.comm hm]
        exact hf
      exact h
    obtain ⟨g, h, hg, hh, hfg⟩ := hF.towerStrong_res hm _ .refl P W (A.res (s m)) j hj
      (hjl.res (s m)) f hf'
    have hg' : ((F.space W).res (s n)).IsLin ((F.res (s n)).space F.L) g := by
      have h : ((F.space W).res ((s m).comp (i hm))).IsLin
        ((F.res ((s m).comp (i hm))).space F.L) g := hg
      rwa [hG.comm hm] at h
    have h₁ := Frame.linearCombination_eq_zero hg' hz
    have h₂ := Frame.linearCombination_eq_zero hh hz'
    rw [Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain] at h₁
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h₁ h₂ ⊢
    simp only [hfg, smul_add, Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) h₁ h₂).trans (add_zero 0)
  let J : RP →ₗ[F.L] (W →₀ F.L) := (Finsupp.lmapDomain F.L F.L j).comp RP.subtype
  let f' : RP →ₗ[F.L] F.L := (Finsupp.linearCombination F.L f).comp RP.subtype
  obtain ⟨g, hg, hgR⟩ := exists_functional J (F.relations (F.space W) (s n)) f'
    fun z hz => key z hz
  obtain ⟨g₀, hg₀, hgs⟩ := Frame.exists_isLin_of_functional g hgR
  obtain ⟨h, hh, hhs⟩ := (Frame.exists_isLin_iff (F := F) (A := A) (φ := MonoidHom.id G)
    fun p => f p - g₀ (j p)).2 fun z hz => by
      have h₁ : g (Finsupp.lmapDomain F.L F.L j z) = Finsupp.linearCombination F.L f z :=
        hg ⟨z, hz⟩
      rw [← linearCombination_single_one g] at h₁
      simp only [Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain] at h₁
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
        Finsupp.sum] at h₁
      rw [LinearMap.mem_ker, Finsupp.linearCombination_apply, Finsupp.sum]
      simp only [smul_sub, Finset.sum_sub_distrib, hgs]
      exact sub_eq_zero.2 h₁.symm
  exact ⟨g₀, h, hg₀, hh, fun p => by rw [hhs, add_sub_cancel]⟩

end UnionFrame

end P0038
