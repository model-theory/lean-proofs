module

public import Formalized.P0154.Tests
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Selecting a coordinate by an ultrafilter

Feed each operation blocks whose control bits are all zero. The triangle tests determine
the output control by one twist. The list tests force the output data to come from a fixed
input coordinate at each edge. Every finite family of twists has a common zero, so there
is an ultrafilter along which all these selections respect simultaneous composition.
-/

@[expose] public section

namespace P0154

open Filter Function

variable {k m : ℕ} {e : Edge}

/-- Input blocks on which we read the data coordinate. -/
def ZeroInput (x : Fin k → Block e) : Prop :=
  ∀ i, Injective (x i) ∧ (paint (x i)).1 = false

/-- The triangle law determines the output control from the diagonal edges. -/
theorem control_twist (f : Pol lang k) :
    ∃ c : ℕ → Bool, ∀ e (x : Fin k → Block e), ZeroInput x →
      Injective (act f.val x) ∧ (paint (act f.val x)).1 = twist c e := by
  choose t htinj htpaint using fun a : ℕ => exists_block (a, a) (false, false)
  let d (a : ℕ) : Fin k → Block (a, a) := fun _ => t a
  refine ⟨fun a => (paint (act f.val (d a))).1, fun e x hx => ?_⟩
  have ht := map_triangle f e (d e.1) (d e.2) x (by
    intro i
    refine ⟨htinj _, htinj _, (hx i).1, ?_⟩
    simp [d, htpaint, (hx i).2])
  exact ht.2.2

/-- One coordinate works for all inputs at the given edge. -/
theorem reads_data (f : Pol lang k) (e : Edge) :
    ∃ i : Fin k, ∀ x : Fin k → Block e, ZeroInput x →
      (paint (act f.val x)).2 = (paint (x i)).2 := by
  classical
  by_contra! bad
  choose x hx hne using bad
  let R := Set.range (fun i : Fin k => fun a : Fin k => (paint (x a i)).2)
  have tests (i : Fin k) : Rows R (fun a => x a i) :=
    ⟨fun a => (hx a i).1, fun a b => (hx a i).2.trans (hx b i).2.symm, ⟨i, rfl⟩⟩
  obtain ⟨i, hi⟩ := (map_rows f (fun i a => x a i) tests).2.2
  exact hne i (congrFun hi i).symm

/-- The common fixed point property, by the finite pigeonhole principle. -/
theorem common_zero (s : Finset (ℕ → Bool)) : ∃ e, ∀ c ∈ s, twist c e = false := by
  obtain ⟨i, j, hij, eq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => fun c : s => c.val n)
  refine ⟨(i, j), fun c hc => ?_⟩
  have he : c i = c j := congrFun eq ⟨c, hc⟩
  simp [twist, hij, he]

/-- Choose a filter on edges in which every twist vanishes almost everywhere. -/
theorem exists_filter :
    ∃ U : Ultrafilter Edge, ∀ c : ℕ → Bool, ∀ᶠ e in U, twist c e = false := by
  classical
  choose p hp using common_zero
  let U := Ultrafilter.of (atTop : Filter (Finset (ℕ → Bool)))
  refine ⟨U.map p, fun c => ?_⟩
  apply eventually_map.mpr
  exact ((eventually_ge_atTop {c}).filter_mono (Ultrafilter.of_le _)).mono
    (fun s hs => hp s c (hs (Finset.mem_singleton_self _)))

/-- At a good edge, the chosen coordinate gives the whole color on zero-control inputs. -/
def Reads (f : Pol lang k) (i : Fin k) (e : Edge) : Prop :=
  ∀ x : Fin k → Block e, ZeroInput x →
    Injective (act f.val x) ∧ paint (act f.val x) = paint (x i)

/-- Distinct input data distinguish two proposed coordinates. -/
theorem Reads.unique {f : Pol lang k} {i j : Fin k} (hi : Reads f i e) (hj : Reads f j e) :
    i = j := by
  choose x hx hc using fun a : Fin k => exists_block e (false, decide (i = a))
  have h : ZeroInput x := fun a => ⟨hx a, by rw [hc]⟩
  have eq := (hi x h).2.symm.trans (hj x h).2
  simpa [hc] using eq

/-- Good edges are closed under the clone composition law. -/
theorem Reads.comp {f : Pol lang k} {g : Fin k → Pol lang m} {i : Fin k} {j : Fin k → Fin m}
    (hf : Reads f i e) (hg : ∀ a, Reads (g a) (j a) e) :
    Reads (P0154.comp f g) (j i) e := by
  intro x hx
  let z (a : Fin k) := act (g a).val x
  have hz : ZeroInput z := by
    intro a
    obtain ⟨hinj, eq⟩ := hg a x hx
    exact ⟨hinj, (congrArg Prod.fst eq).trans (hx (j a)).2⟩
  obtain ⟨hinj, eq⟩ := hf z hz
  exact ⟨hinj, eq.trans (hg i x hx).2⟩

/-- At each arity an ultrafilter selects a single index on a large set of edges. -/
theorem reads_eventually (U : Ultrafilter Edge)
    (hU : ∀ c : ℕ → Bool, ∀ᶠ e in U, twist c e = false) (f : Pol lang k) :
    ∃ i, ∀ᶠ e in U, Reads f i e := by
  obtain ⟨c, hc⟩ := control_twist f
  apply Ultrafilter.eventually_exists_iff.mp
  refine (hU c).mono fun e he => ?_
  obtain ⟨i, hi⟩ := reads_data f e
  refine ⟨i, fun x hx => ⟨(hc e x hx).1, Prod.ext ?_ (hi x hx)⟩⟩
  exact ((hc e x hx).2.trans he).trans (hx i).2.symm

/-- The selected coordinate gives a projective clone homomorphism. -/
theorem has_projective : Nonempty (Projective lang) := by
  obtain ⟨U, hU⟩ := exists_filter
  choose pick hp using fun k (f : Pol lang k) => reads_eventually U hU f
  refine ⟨⟨fun {k} => pick k, ?_, ?_⟩⟩
  · intro k i
    obtain ⟨e, he⟩ := (hp k (proj lang i)).exists
    exact he.unique (j := i) fun x hx => ⟨(hx i).1, rfl⟩
  · intro k m f g
    have hg : ∀ᶠ e in U, ∀ i, Reads (g i) (pick m (g i)) e :=
      Filter.eventually_all.mpr (fun i => hp m (g i))
    obtain ⟨e, he, hf, hge⟩ := ((hp m (comp f g)).and ((hp k f).and hg)).exists
    exact he.unique (hf.comp hge)

end P0154
