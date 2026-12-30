module

public import Formalized.P0038.Amalgam.Limit
public import Formalized.P0038.Amalgam.SideStep
public import Formalized.P0038.Amalgam.UnionClass
public import Formalized.P0038.Frame.Tensor
public import Mathlib.Algebra.CharP.Algebra

/-!
# Unions of chains of good frames

Let the group `G` be the union of an increasing sequence of groups `Gn n`, and let `F` be a frame of
the class `P0038.UnionFrame`. To construct a step of `F` for the finitely supported sequences in a
bimodule we take a tensor field `Q'` of this bimodule with its action of `G`, and steps of the
restrictions of `F` to the groups `Gn n` with the ring of coefficients `Q'`. The new ambient
division ring is the direct limit of the ambient division rings of these steps.

* `P0038.UnionData`: all data of this construction.
* `P0038.UnionFrame.exists_step`: the step.
* `P0038.UnionFrame.good`, `P0038.UnionFrame.towerStrong`: the frames of the class are good, and all
  groups of the sequence are tower-strong.
* `P0038.exists_union_pair`: the union of a sequence of strong embeddings of good pairs.
-/

@[expose] public section

namespace P0038

variable {Gn : ℕ → Type} [∀ n, Group (Gn n)] {G : Type} [Group G]
  {i : ∀ {n m : ℕ}, n ≤ m → Gn n →* Gn m} {s : ∀ n, Gn n →* G} {F : Frame G}

/-- The data for the construction of a step of a frame for the union of a sequence of groups. -/
structure UnionData (s : ∀ n, Gn n →* G) (F : Frame G) (N : Bimod F.act) where
  /-- the new coefficients -/
  Q : Type
  [divQ : DivisionRing Q]
  [charQ : CharZero Q]
  /-- the action of the group on the new coefficients -/
  act : G →* RingAut Q
  /-- the old coefficients as new coefficients -/
  κ : F.Q →+* Q
  /-- the elements of the bimodule as new coefficients -/
  t : N.pow.N →+ Q
  isTensorField : IsTensorField κ t
  κ_act : ∀ g q, κ (F.act g q) = act g (κ q)
  t_act : ∀ g n, t (N.pow.g g n) = act g (t n)
  /-- the steps for the groups of the sequence -/
  D : ∀ n, SideStep F N.pow (s n) act κ t
  /-- the new ambient division ring -/
  L : Type
  [divL : DivisionRing L]
  /-- the embeddings of the division rings of the steps -/
  f : ∀ n, (D n).frame.gen →+* L
  /-- the new coefficients as elements of the new ambient division ring -/
  ι : Q →+* L
  /-- the elements of the group as elements of the new ambient division ring -/
  γ : G →* L
  f_ι : ∀ n q, f n ((D n).frame.genι q) = ι q
  f_γ : ∀ n g, f n ((D n).frame.genγ g) = γ (s n g)

attribute [instance] UnionData.divQ UnionData.charQ UnionData.divL

/-- The data for the construction exist. -/
theorem UnionFrame.exists_data (hF : UnionFrame i s F) (hG : IsUnion i s) (N : Bimod F.act) :
    Nonempty (UnionData s F N) := by
  obtain ⟨Q, _, κ, t, h⟩ := exists_isTensorField F.Q N.pow.N
  have : CharZero Q := charZero_of_injective_ringHom κ.injective
  obtain ⟨act, hκ, ht⟩ := exists_act N.pow h
  have hD n := (hF.good_res n).exists_sideStep N h hκ ht
  let D n := (hD n).some
  have hgood n : (D n).frame.Good := (hF.good_res n).of_reach (D n).reach
  have hk (n m : ℕ) (h : n ≤ m) := (D n).exists_transition (D m) (hG.comm h) (hgood n).star
    ((hgood m).star_res (hG.injective_i h))
  choose k hkι hkγ using hk
  obtain ⟨L, _, f, hf, -⟩ := exists_ring_limit k
    (fun n x => DFunLike.congr_fun ((D n).frame.gen_hom_ext (f := k n n le_rfl)
      (f' := RingHom.id _) (hkι n n _) fun g => by rw [hkγ, hG.i_self]; rfl) x)
    fun n m l h h' x => DFunLike.congr_fun ((D n).frame.gen_hom_ext
      (f := (k m l h').comp (k n m h)) (f' := k n l (h.trans h'))
      (fun q => by rw [RingHom.comp_apply, hkι, hkι, hkι])
      fun g => by rw [RingHom.comp_apply, hkγ, hkγ, hkγ, hG.i_i]) x
  obtain ⟨γ, hγ⟩ := hG.exists_lift
    (fun n => (f n : (D n).frame.gen →* L).comp (D n).frame.genγ) fun n m h x => by
      have h1 := hf n m h ((D n).frame.genγ x)
      rwa [hkγ] at h1
  refine ⟨⟨Q, act, κ, t, h, hκ, ht, D, L, f, (f 0).comp (D 0).frame.genι, γ, fun n q => ?_,
    fun n g => (hγ n g).symm⟩⟩
  have h1 := hf 0 n (Nat.zero_le n) ((D 0).frame.genι q)
  rwa [hkι] at h1

namespace UnionData

variable {N : Bimod F.act}

theorem conj (D : UnionData s F N) (hG : IsUnion i s) (g : G) (q : D.Q) :
    D.γ g * D.ι q = D.ι (D.act g q) * D.γ g := by
  obtain ⟨n, y, rfl⟩ := hG.exists_eq g
  rw [← D.f_γ, ← D.f_ι n, ← D.f_ι n, ← map_mul, ← map_mul]
  exact congrArg (D.f n) (Subtype.ext ((D.D n).conj y q))

/-- The new frame. -/
noncomputable abbrev frame (D : UnionData s F N) (hG : IsUnion i s) : Frame G :=
  ⟨D.Q, D.act, D.L, D.ι, D.γ, D.conj hG⟩

/-- The restrictions of the new frame to the groups of the sequence are equivalent to the given
steps. -/
noncomputable def equiv (D : UnionData s F N) (hG : IsUnion i s) (n : ℕ) :
    (D.D n).frame.Equiv ((D.frame hG).res (s n)) where
  e := RingEquiv.refl D.Q
  ε := D.f n
  e_act _ _ := rfl
  ε_ι := D.f_ι n
  ε_γ := D.f_γ n

/-- The new frame belongs to the class. -/
theorem unionFrame (D : UnionData s F N) (hF : UnionFrame i s F) (hG : IsUnion i s) :
    UnionFrame i s (D.frame hG) where
  good_res n := (D.equiv hG n).good_iff.1 ((hF.good_res n).of_reach (D.D n).reach)
  towerStrong_res {_ m} h := ((D.equiv hG m).towerStrong_iff (i h)).1
    ((hF.towerStrong_res h).of_reach (D.D m).reach)

/-- The homomorphisms of the old division subrings that belong to the groups of the sequence have a
common extension to the old generated division subring. -/
theorem exists_ringHom (D : UnionData s F N) (hG : IsUnion i s) :
    ∃ ε : F.gen →+* D.L, ∀ n x,
      ε (Subfield.inclusion (F.gen_res_le (s n)) x) = D.f n ((D.D n).s.genε x) := by
  refine exists_ringHom_of_directed (fun n => (F.res (s n)).gen)
    (fun n m h => F.gen_res_le_of_comp_eq (hG.comm h)) (fun n => F.gen_res_le (s n))
    (fun x hx => UnionFrame.exists_mem_gen hG F hx) (fun n => (D.f n).comp (D.D n).s.genε)
    fun n m h x => ?_
  have hle : (F.res (s n)).gen ≤ (F.res (s m)).gen := F.gen_res_le_of_comp_eq (hG.comm h)
  refine DFunLike.congr_fun ((F.res (s n)).gen_hom_ext
    (f := ((D.f m).comp (D.D m).s.genε).comp (Subfield.inclusion hle))
    (f' := (D.f n).comp (D.D n).s.genε) (fun q => ?_) fun g => ?_) x
  · change D.f m ((D.D m).s.genε ((F.res (s m)).genι q)) =
      D.f n ((D.D n).s.genε ((F.res (s n)).genι q))
    rw [(D.D m).s.genε_ι, (D.D n).s.genε_ι, D.f_ι, D.f_ι, (D.D m).s_κ, (D.D n).s_κ]
  · have h1 : Subfield.inclusion hle ((F.res (s n)).genγ g) = (F.res (s m)).genγ (i h g) :=
      Subtype.ext (congrArg F.γ (hG.s_i h g).symm)
    rw [RingHom.comp_apply, h1, RingHom.comp_apply, RingHom.comp_apply, (D.D m).s.genε_γ,
      (D.D n).s.genε_γ, D.f_γ, D.f_γ, hG.s_i]

end UnionData

namespace UnionFrame

/-- A frame of the class has for every bimodule a step for the finitely supported sequences in the
class. -/
theorem exists_step (hF : UnionFrame i s F) (hG : IsUnion i s) (N : Bimod F.act) :
    ∃ F' : Frame G, UnionFrame i s F' ∧ Nonempty (Step F F' N.pow) := by
  obtain ⟨D⟩ := hF.exists_data hG N
  have hD := D.unionFrame hF hG
  obtain ⟨ε, hε⟩ := D.exists_ringHom hG
  refine ⟨D.frame hG, hD, ⟨D.κ, D.t, ε, hD.star hG, D.isTensorField, D.κ_act, D.t_act,
    fun q => ?_, fun g => ?_⟩⟩
  · refine (hε 0 ((F.res (s 0)).genι q)).trans ?_
    rw [(D.D 0).s.genε_ι, (D.D 0).s_κ]
    exact D.f_ι 0 _
  · obtain ⟨n, y, rfl⟩ := hG.exists_eq g
    refine (hε n ((F.res (s n)).genγ y)).trans ?_
    rw [(D.D n).s.genε_γ]
    exact D.f_γ n y

/-- The frames of the class are good. -/
theorem good (hF : UnionFrame i s F) (hG : IsUnion i s) : F.Good :=
  Frame.good_of_class (UnionFrame i s) (fun _ h => h.faithful hG) (fun _ h => h.star hG)
    (fun _ h => h.exists_step hG) hF

/-- The groups of the sequence are tower-strong. -/
theorem towerStrong (hF : UnionFrame i s F) (hG : IsUnion i s) (n : ℕ) : F.TowerStrong (s n) :=
  Frame.towerStrong_of_class (UnionFrame i s) (fun _ h => h.exists_step hG)
    (fun _ h => h.strong hG n) hF

end UnionFrame

section Pairs

variable {P : ∀ n, Pair (Gn n)}

/-- The composition of the strong embeddings of a sequence of good pairs. -/
noncomputable def Pair.StrongEmb.iterate (hP : ∀ n, (P n).frame.Good)
    (e : ∀ n, (P n).StrongEmb (P (n + 1))) {n m : ℕ} (h : n ≤ m) : (P n).StrongEmb (P m) :=
  Nat.leRec (motive := fun m _ => (P n).StrongEmb (P m)) (.refl (P n))
    (fun m _ E => (e m).comp E (hP (m + 1))) h

namespace Pair.StrongEmb

variable (hP : ∀ n, (P n).frame.Good) (e : ∀ n, (P n).StrongEmb (P (n + 1)))

theorem iterate_self (n : ℕ) : iterate hP e (le_refl n) = .refl (P n) :=
  Nat.leRec_self _ _

theorem iterate_succ {n m : ℕ} (h : n ≤ m) :
    iterate hP e (h.trans m.le_succ) = (e m).comp (iterate hP e h) (hP (m + 1)) :=
  Nat.leRec_succ _ _ h

theorem iterate_i {n m l : ℕ} (h : n ≤ m) (h' : m ≤ l) (x : Gn n) :
    (iterate hP e h').i ((iterate hP e h).i x) = (iterate hP e (h.trans h')).i x := by
  induction l, h' using Nat.le_induction with
  | base => rw [iterate_self]; rfl
  | succ l hl ih =>
    rw [iterate_succ hP e hl, iterate_succ hP e (h.trans hl)]
    exact congrArg (e l).i ih

theorem iterate_j {n m l : ℕ} (h : n ≤ m) (h' : m ≤ l) (x : (P n).D) :
    (iterate hP e h').j ((iterate hP e h).j x) = (iterate hP e (h.trans h')).j x := by
  induction l, h' using Nat.le_induction with
  | base => rw [iterate_self]; rfl
  | succ l hl ih =>
    rw [iterate_succ hP e hl, iterate_succ hP e (h.trans hl)]
    exact congrArg (e l).j ih

end Pair.StrongEmb

open Pair.StrongEmb in
/-- **Unions of pairs.** The union of a sequence of strong embeddings of good pairs is a good pair,
and all pairs of the sequence have strong embeddings in it. -/
theorem exists_union_pair (P : ∀ n, Pair (Gn n)) (hP : ∀ n, (P n).frame.Good)
    (e : ∀ n, (P n).StrongEmb (P (n + 1))) :
    ∃ (G : Type) (_ : Group G) (P' : Pair G) (s : ∀ n, (P n).StrongEmb P'), P'.frame.Good ∧
      (∀ n x, (s (n + 1)).i ((e n).i x) = (s n).i x) ∧ ∀ x : G, ∃ n y, (s n).i y = x := by
  -- the limits of the groups and of the division rings
  obtain ⟨G, _, s, hs, hsi, hsx⟩ := exists_group_limit (fun n m h => (iterate hP e h).i)
    (fun n m h => (iterate hP e h).injective) (fun n x => by rw [iterate_self]; rfl)
    fun n m l h h' x => iterate_i hP e h h' x
  obtain ⟨D, _, d, hd, hdx⟩ := exists_ring_limit (fun n m h => (iterate hP e h).j)
    (fun n x => by rw [iterate_self]; rfl) fun n m l h h' x => iterate_j hP e h h' x
  have : CharZero D := charZero_of_injective_ringHom (d 0).injective
  have hG : IsUnion (fun {_ _} h => (iterate hP e h).i) s :=
    ⟨hs, fun h => MonoidHom.ext (hsi _ _ h), hsx⟩
  obtain ⟨γ, hγ⟩ := hG.exists_lift (fun n => (d n : (P n).D →* D).comp (P n).γ) fun n m h x =>
    (congrArg (d m) ((iterate hP e h).j_γ x)).symm.trans (hd n m h _)
  replace hγ (n : ℕ) (x : Gn n) : d n ((P n).γ x) = γ (s n x) := (hγ n x).symm
  have htop : Subfield.closure (Set.range γ) = ⊤ := by
    refine top_le_iff.1 fun x _ => ?_
    obtain ⟨n, y, rfl⟩ := hdx x
    exact (P n).map_mem (d n) (S := Subfield.closure (Set.range γ))
      (fun g => Subfield.subset_closure ⟨s n g, (hγ n g).symm⟩) y
  let P' : Pair G := ⟨D, γ, htop⟩
  let E (n : ℕ) : ((P n).frame.res (MonoidHom.id (Gn n))).Equiv (P'.frame.res (s n)) :=
    Pair.equivOfRingHom ((d n).comp (P n).frame.gen.subtype) (hγ n)
  have hU : UnionFrame (fun {_ _} h => (iterate hP e h).i) s P'.frame :=
    ⟨fun n => (E n).good_iff.1 (hP n), fun {_ m} h =>
      ((E m).towerStrong_iff (iterate hP e h).i).1 (iterate hP e h).towerStrong⟩
  refine ⟨G, inferInstance, P', fun n => ⟨s n, d n, hs n, hU.towerStrong hG n, hγ n⟩,
    hU.good hG, fun n x => ?_, hsx⟩
  have h := hsi n (n + 1) n.le_succ x
  rwa [show iterate hP e n.le_succ = (e n).comp (iterate hP e (le_refl n)) (hP (n + 1)) from
    iterate_succ hP e (le_refl n), iterate_self] at h

end Pairs

end P0038
