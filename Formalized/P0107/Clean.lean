module

public import Formalized.Vendor.VaughtTransfer.Assembly
public import Formalized.Vendor.VaughtTransfer.ModelBorelSyntax

/-! # Removing the points in no named sort

An increasing enumeration of the union of the sorts gives a Borel map
to models with no unused points. Unboundedness is what lets us remove
even infinitely many unused points without changing the complete theory.
The only information lost up to isomorphism is the size of the unused set.
-/

@[expose] public section

set_option maxHeartbeats 2000000

open FirstOrder Transfer VaughtChallenge Transfer.Sorted.Signature Transfer.ModelBorel
open Transfer.Readout
open scoped Classical

namespace P0107

section UnusedPoints

/-- The least size code is convenient for measurability. -/
private noncomputable def sizeCode (s : Set ℕ) : ℕ := Nat.find (Unused.exists_size s)

private theorem size_transport {s t : Set ℕ} (e : s ≃ t) {n : ℕ}
    (h : Unused.size s n) : Unused.size t n := by
  rcases h with ⟨m,hm,⟨d⟩⟩ | ⟨hn,hs⟩
  · exact .inl ⟨m,hm,⟨d.trans e⟩⟩
  · have := Set.infinite_coe_iff.mpr hs
    exact .inr ⟨hn,Set.infinite_coe_iff.mp (Infinite.of_injective e e.injective)⟩

private theorem sizeCode_iff {s t : Set ℕ} :
    sizeCode s = sizeCode t ↔ Nonempty (s ≃ t) := by
  have hs : Unused.size s (sizeCode s) := Nat.find_spec _
  have ht : Unused.size t (sizeCode t) := Nat.find_spec _
  constructor
  · intro h
    rw [h] at hs
    exact Unused.equipotent hs ht
  · rintro ⟨e⟩
    exact le_antisymm (Nat.find_min' _ (size_transport e.symm ht))
      (Nat.find_min' _ (size_transport e hs))

end UnusedPoints

variable {S : Sorted.Signature} {T : S.lang.Theory}

private theorem member_borel [Countable S.Idx] [∀ n, Countable (S.symbol n)]
    (i : S.Idx) (x : ℕ) :
    Measurable (fun M : NatModel T => S.member M.val i x) := by
  have := S.countable
  simpa only [Function.comp_def, at_model] using
    (tags_measurable (S := S) (fun _ => i) 0 x).comp (tables_embedding T).measurable

/-- Membership in the subset of models covered by the sorts is Borel. -/
theorem clean_measurableSet [Countable S.Idx] [∀ n, Countable (S.symbol n)] :
    MeasurableSet {M : NatModel T | Clean M} :=
  (Measurable.forall fun x => Measurable.exists fun i => member_borel i x).setOf

private theorem enum_active [Countable S.Idx] [∀ n, Countable (S.symbol n)]
    (hu : S.Unbounded) (ht : S.axioms ⊆ T) :
    ∃ e : NatModel T → ℕ → ℕ, (∀ n, Measurable (fun M => e M n)) ∧
      ∀ M, Function.Injective (e M) ∧
        (∀ x, (∃ i, S.member M.val i x) ↔ ∃ n, e M n = x) := by
  have : Infinite S.Idx := by
    rcases finite_or_infinite S.Idx with h | h
    · obtain ⟨k,hk⟩ := (Set.finite_range S.ht).bddAbove
      obtain ⟨i,hi⟩ := hu k
      exact (not_le_of_gt hi (hk ⟨i,rfl⟩)).elim
    · exact h
  let D : Occurrences (NatModel T) := {
    valid := fun M x => ∃ i, S.member M.val i x
    same := fun _ x y => x = y
    mv := fun x => (Measurable.exists fun i => member_borel i x).setOf
    ms := fun i j => MeasurableSet.const (i = j)
    eqv := fun _ => ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  }
  have first (M) (x) : D.first M x ↔ ∃ i, S.member M.val i x :=
    ⟨And.left,fun hx => ⟨hx, fun _ h p => (ne_of_lt h) p.2⟩⟩
  have large (M : NatModel T) : D.large M := by
    let t := typed ht M
    choose a ha using t.present
    have hinj : Function.Injective a := by
      intro i j e
      exact t.unique (e ▸ ha i : S.member M.val i (a j)) (ha j)
    intro n
    obtain ⟨x,⟨i,rfl⟩,hx⟩ :=
      Set.infinite_iff_exists_gt.mp ((Set.infinite_range_iff hinj).mpr this) n
    exact ⟨a i, hx.le, (first M _).mpr ⟨i,ha i⟩⟩
  let v : NatModel T → D.Domain := fun M => ⟨M,large M⟩
  have mv : Measurable v := measurable_id.subtype_mk
  refine ⟨fun M => D.enum (v M), fun n => (D.enum_measurable n).comp mv, fun M =>
    ⟨(strictMono_nat_of_lt_succ (D.enum_step (v M))).injective, fun x => ⟨?_,?_⟩⟩⟩
  · exact fun h => D.enum_onto (v M) ((first M x).mpr h)
  · rintro ⟨n,rfl⟩
    exact (D.enum_first (v M) n).1


section Pullback

/-- The new point n names the old point e n. -/
@[instance_reducible] private def pull (M : S.Str) (e : ℕ → ℕ) : S.Str where
  RelMap := fun {n} r x => @Language.Structure.RelMap S.lang ℕ M n r (e ∘ x)

private theorem pull_typed {M : S.Str} (hM : S.Typed M) {e : ℕ → ℕ}
    (onto : ∀ x, (∃ i, S.member M i x) ↔ ∃ n, e n = x) :
    S.Typed (pull M e) := by
  refine ⟨fun i => ?_, fun {i j x} hi hj => hM.unique (x := e x) hi hj, ?_⟩
  · obtain ⟨x,hx⟩ := hM.present i
    obtain ⟨n,rfl⟩ := (onto x).mp ⟨i,hx⟩
    exact ⟨n,hx⟩
  · intro n r x h j
    exact hM.support r (e ∘ x) h j

private theorem pull_equivalent (M : S.Str) {e : ℕ → ℕ} (inj : Function.Injective e)
    (onto : ∀ x, (∃ i, S.member M i x) ↔ ∃ n, e n = x) :
    S.Equivalent (pull M e) M := by
  let p (i) : S.Carrier (pull M e) i → S.Carrier M i := fun x => ⟨e x.val,x.property⟩
  have hp (i) : Function.Bijective (p i) := by
    refine ⟨fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h)), ?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨n,rfl⟩ := (onto x).mp ⟨i,hx⟩
    exact ⟨⟨n,hx⟩,rfl⟩
  exact ⟨fun i _ => Equiv.ofBijective (p i) (hp i), fun _ _ => Iff.rfl⟩

private theorem equiv_symm {M N : S.Str} (h : S.Equivalent M N) : S.Equivalent N M := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun i _ => (f i trivial).symm,?_⟩
  intro n r x
  have hx := (hf r (fun j => (f _ trivial).symm (x j))).symm
  simp only [Equiv.apply_symm_apply] at hx
  exact hx

private theorem equiv_trans {M N K : S.Str} (h : S.Equivalent M N)
    (h' : S.Equivalent N K) : S.Equivalent M K := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := h'
  exact ⟨fun i _ => (f i trivial).trans (g i trivial),
    fun r x => (hf r x).trans (hg r (fun j => f _ trivial (x j)))⟩

private theorem equiv_model (hu : S.Unbounded) (M : NatModel T) (hM : S.Typed M.val)
    {N : S.Str} (hN : S.Typed N) (he : S.Equivalent N M.val) :
    @Language.Theory.Model S.lang ℕ N T := by
  obtain ⟨f,hf⟩ := he
  have pre (k) : S.Prefix N M.val k := ⟨fun i _ => f i trivial, fun r _ => hf r⟩
  have same := same_theory (fun k => match_of_prefix hu hN hM k (pre k))
  refine ⟨fun φ h => ?_⟩
  change φ ∈ @Language.completeTheory S.lang ℕ N
  rw [same]
  exact M.property.realize_of_mem φ h

private theorem equiv_clean_iff (ht : S.axioms ⊆ T) (M N : NatModel T)
    (hM : Clean M) (hN : Clean N) :
    Isomorphic M N ↔ S.Equivalent M.val N.val := by
  refine ⟨fun h => ((iso_iff (typed ht M) (typed ht N)).mp h).2,
    fun h => (iso_iff (typed ht M) (typed ht N)).mpr ⟨?_,h⟩⟩
  change Nonempty (↥(rest M) ≃ ↥(rest N))
  rw [(clean_iff _).mp hM,(clean_iff _).mp hN]
  exact ⟨Equiv.refl _⟩

end Pullback


private theorem pull_measurable [Countable S.Idx] [∀ n, Countable (S.symbol n)]
    (e : NatModel T → ℕ → ℕ) (me : ∀ n, Measurable (fun M => e M n))
    (f : NatModel T → NatModel T) (hf : ∀ M, (f M).val = pull M.val (e M)) :
    Measurable f := by
  have := S.countable
  apply (tables_embedding T).measurable_comp_iff.mp
  apply Measurable.prodMk
  · apply Measurable.of_eval
    rintro ⟨n,a,x⟩
    exact nomatch a
  · apply Measurable.of_eval
    rintro ⟨n,r,x⟩
    let p : NatModel T × (Fin n → ℕ) → Bool := fun z => (tables z.1).2 ⟨n,r,z.2⟩
    have mp : Measurable p := measurable_from_prod_countable_left fun y =>
      (measurable_pi_apply (⟨n,r,y⟩ : Coordinates S.lang.Relations)).comp
        (measurable_snd.comp (tables_embedding T).measurable)
    have m : Measurable (fun M => e M ∘ x) := Measurable.of_eval fun i => me (x i)
    have heq : (fun M => (tables (f M)).2 ⟨n,r,x⟩) =
        (fun M => p (M,e M ∘ x)) := by
      funext M
      change decide (@Language.Structure.RelMap S.lang ℕ (f M).val n r x) =
        decide (@Language.Structure.RelMap S.lang ℕ M.val n r (e M ∘ x))
      rw [hf]
      rfl
    change Measurable (fun M => (tables (f M)).2 ⟨n,r,x⟩)
    rw [heq]
    exact mp.comp (measurable_id.prodMk m)

/-- Any model can be normalized to a sorted model in a Borel way.
The size of its omitted part is a Borel complete invariant relative
to the isomorphism type of the normalized model. -/
theorem clean_reduction [Countable S.Idx] [∀ n, Countable (S.symbol n)]
    (hu : S.Unbounded) (ht : S.axioms ⊆ T) :
    ∃ f : NatModel T → NatModel T, ∃ s : NatModel T → ℕ, Measurable f ∧ Measurable s ∧
      (∀ M, Clean (f M)) ∧ ∀ M N, Isomorphic M N ↔ s M = s N ∧ Isomorphic (f M) (f N) := by
  obtain ⟨e,me,hs⟩ := enum_active hu ht
  have eqv (M) : S.Equivalent (pull M.val (e M)) M.val :=
    pull_equivalent M.val (hs M).1 (hs M).2
  let f : NatModel T → NatModel T := fun M =>
    ⟨pull M.val (e M),equiv_model hu M (typed ht M)
      (pull_typed (typed ht M) (hs M).2) (eqv M)⟩
  have cf (M) : Clean (f M) := fun n => ((hs M).2 _).mpr ⟨n,rfl⟩
  refine ⟨f,fun M => sizeCode (rest M),pull_measurable e me f (fun _ => rfl),?_,cf,?_⟩
  · have h (j : ℕ) : Measurable (fun M : NatModel T => j ∈ rest M) :=
      (Measurable.exists fun i => measurable_const.and (member_borel i j)).not
    exact measurable_find (fun M => Unused.exists_size (rest M))
      fun i => (Unused.measurable h i).setOf
  · intro M N
    rw [sizeCode_iff,equiv_clean_iff ht _ _ (cf M) (cf N)]
    constructor
    · intro h
      obtain ⟨hsize,he⟩ := (iso_iff (typed ht M) (typed ht N)).mp h
      exact ⟨hsize,equiv_trans (eqv M) (equiv_trans he (equiv_symm (eqv N)))⟩
    · rintro ⟨hsize,he⟩
      exact (iso_iff (typed ht M) (typed ht N)).mpr
        ⟨hsize,equiv_trans (equiv_symm (eqv M)) (equiv_trans he (eqv N))⟩

end P0107
