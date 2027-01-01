module

public import Formalized.Common.PeanoAut
public import Formalized.P0034.Limits

/-!
# P0034: coded functions and elements with the same type

The functions `f : (ℤ → ℕ) → M` that depend on finitely many coordinates and are coded in `M` are
the names of the elements of an iterated ultrapower. We do not construct this model. Instead we
compare the functions directly with the elements of `M`.

* `P0034.CodedOn F f`: the value `f ω` depends only on the values of `ω` at the indices in the
  finite set `F`, and `f` is coded in `M`.
* `P0034.Realizes D f m`: the element `m` satisfies a formula if and only if almost all values of
  `f` do.
* `P0034.Realizes.forth`, `P0034.Realizes.back`: the back-and-forth property of this relation. Here
  the values of the functions belong to a given elementary submodel `C` of `M`.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open Ultrafilter (iterList iter eventually_iterList_nil eventually_iterList_cons
  eventually_iter_iff)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0034

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {D : Ultrafilter ℕ}

/-! ### Coded functions -/

/-- The value `f ω` depends only on the values of `ω` at the indices in the finite set `F`, and `f`
is **coded** in `M`: it is the restriction of a function that is definable in `M` with a
parameter. -/
def CodedOn (F : Finset ℤ) (f : (ℤ → ℕ) → M) : Prop :=
  ∃ (a : M) (h : M → M → M), (DefFun fun v : Fin 2 → M ↦ h (v 0) (v 1)) ∧
    ∀ ω, f ω = h (enc (srt F) ω) a

namespace CodedOn

variable {F F' : Finset ℤ} {f g : (ℤ → ℕ) → M}

theorem of_list {l : List ℤ} (hl : ∀ i ∈ l, i ∈ F) {a : M} {h : M → M → M}
    (hh : DefFun fun v : Fin 2 → M ↦ h (v 0) (v 1)) (hf : ∀ ω, f ω = h (enc l ω) a) :
    CodedOn F f := by
  obtain ⟨r, hr, hr'⟩ := exists_recode M (l := l) (l' := srt F) fun i hi ↦ by simpa using hl i hi
  exact ⟨a, fun x y ↦ h (r x) y, by show_definable [hh.app₂, hr.app₁], fun ω ↦ by
    simp only [hf, hr']⟩

theorem mono (hf : CodedOn F f) (hF : F ⊆ F') : CodedOn F' f := by
  obtain ⟨a, h, hh, hf⟩ := hf
  exact of_list (fun i hi ↦ hF (by simpa using hi)) hh hf

theorem const (m : M) : CodedOn F fun _ ↦ m :=
  ⟨m, fun _ y ↦ y, by show_definable, fun _ ↦ rfl⟩

theorem map (hf : CodedOn F f) {r : M → M} (hr : DefFun fun v : Fin 1 → M ↦ r (v 0)) :
    CodedOn F fun ω ↦ r (f ω) := by
  obtain ⟨a, h, hh, hf⟩ := hf
  exact ⟨a, fun x y ↦ r (h x y), by show_definable [hh.app₂, hr.app₁], fun ω ↦ by
    simp only [hf]⟩

theorem pair (hf : CodedOn F f) (hg : CodedOn F g) : CodedOn F fun ω ↦ ⟪f ω, g ω⟫ := by
  obtain ⟨a, h, hh, hf⟩ := hf
  obtain ⟨b, k, hk, hg⟩ := hg
  exact ⟨⟪a, b⟫, fun x y ↦ ⟪h x (π₁ y), k x (π₂ y)⟫, by show_definable [hh.app₂, hk.app₂],
    fun ω ↦ by simp [hf, hg]⟩

theorem comp (hf : CodedOn F f) (σ : ℤ → ℤ) : CodedOn (F.image σ) fun ω ↦ f (ω ∘ σ) := by
  obtain ⟨a, h, hh, hf⟩ := hf
  refine of_list (l := (srt F).map σ) (fun i hi ↦ ?_) hh fun ω ↦ by rw [hf, enc_comp]
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  exact Finset.mem_image_of_mem σ (by simpa using hj)

theorem dependsOn (hf : CodedOn F f) : DependsOn f (F : Set ℤ) := by
  obtain ⟨a, h, -, hf⟩ := hf
  intro ω ω' hω
  rw [hf, hf, dependsOn_enc F hω]

end CodedOn

/-! ### Finite parts of a type -/

/-- The pair `⟪x, y⟫` satisfies the formula with the number `i` if and only if `i ∈ t`, for all
`i ≤ j`. -/
def Agree (t x y : M) (j : ℕ) : Prop :=
  ∀ i ≤ j, ((i : M) ∈ t ↔ M ⊧/![⟪x, y⟫] (nthFormula 1 i))

theorem recPred_agree : RecPred fun j (v : Fin 3 → M) ↦ Agree (v 0) (v 1) (v 2) j :=
  RecPred.ball (P := fun i (v : Fin 3 → M) ↦
    ((i : M) ∈ v 0 ↔ M ⊧/![⟪v 1, v 2⟫] (nthFormula 1 i))) (by show_definable)

/-- For a fixed `j` we can replace `t` by a standard number. -/
theorem exists_natCast_agree (t : M) (j : ℕ) :
    ∃ t' : ℕ, ∀ x y : M, Agree (t' : M) x y j ↔ Agree t x y j := by
  obtain ⟨t', ht'⟩ := exists_natCast_code (M := M) (P := fun v : Fin 2 → M ↦ v 0 ∈ v 1)
    (by show_definable) ![t] (j + 1)
  refine ⟨t', fun x y ↦ forall₂_congr fun i hi ↦ iff_congr ((ht' i).trans ?_) Iff.rfl⟩
  exact and_iff_right (by exact_mod_cast Nat.lt_succ_of_le hi)

/-- For fixed `t` and `j` the property that there is a `y` with `Agree t x y j` is definable without
parameters. -/
theorem defPred_exists_agree (t : M) (j : ℕ) :
    DefPred fun v : Fin 1 → M ↦ ∃ y, Agree t (v 0) y j := by
  obtain ⟨t', ht'⟩ := exists_natCast_agree t j
  simp only [← ht']
  exact .ex ((recPred_agree.defPred j).comp (F := fun v : Fin 2 → M ↦ ![(t' : M), v 1, v 0])
    (by show_definable))

/-- The element `w` is the least `y` with `Agree t x y j`, or `0` if there is none. -/
def IsChoice (t x w : M) (j : ℕ) : Prop :=
  (Agree t x w j ∧ ∀ z, z < w → ¬Agree t x z j) ∨ (¬∃ y, Agree t x y j) ∧ w = 0

theorem recPred_isChoice : RecPred fun j (v : Fin 3 → M) ↦ IsChoice (v 0) (v 1) (v 2) j := by
  have h {n : ℕ} {t x y : ℕ → (Fin n → M) → M} (ht : RecFun t) (hx : RecFun x) (hy : RecFun y) :
      RecPred fun j v ↦ Agree (t j v) (x j v) (y j v) j :=
    recPred_agree.comp (F := fun j v ↦ ![t j v, x j v, y j v])
      (.vecCons ht (.vecCons hx (.vecCons hy .vecEmpty)))
  exact .or (.and (h (.proj 0) (.proj 1) (.proj 2)) (.all (.imp (by show_definable)
    (h (.proj 1) (.proj 2) (.proj 0)).not))) (.and (.not (.ex (h (.proj 1) (.proj 2) (.proj 0))))
      (by show_definable))

theorem exists_isChoice (t x : M) (j : ℕ) : ∃ w, IsChoice t x w j := by
  by_cases h : ∃ y, Agree t x y j
  · obtain ⟨w, hw, hw'⟩ := (recPred_agree.defPred j).comp (F := fun v : Fin 3 → M ↦
      ![v 1, v 2, v 0]) (by show_definable) |>.exists_min ![t, x] h
    exact ⟨w, .inl ⟨hw, hw'⟩⟩
  · exact ⟨0, .inr ⟨h, rfl⟩⟩

theorem IsChoice.unique {t x w w' : M} {j : ℕ} (h : IsChoice t x w j) (h' : IsChoice t x w' j) :
    w = w' := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, rfl⟩ <;> rcases h' with ⟨k₁, k₂⟩ | ⟨k₁, rfl⟩
  · exact le_antisymm (not_lt.mp fun h ↦ h₂ _ h k₁) (not_lt.mp fun h ↦ k₂ _ h h₁)
  · exact absurd ⟨_, h₁⟩ k₁
  · exact absurd ⟨_, k₁⟩ h₁
  · rfl

/-- The chosen element belongs to every elementary submodel that contains `x`. -/
theorem IsChoice.mem_scl {t x w : M} {j : ℕ} (h : IsChoice t x w j) {C : Set M} (hx : x ∈ C) :
    w ∈ scl C := by
  obtain ⟨t', ht'⟩ := exists_natCast_agree t j
  have h' (w : M) : IsChoice (t' : M) x w j ↔ IsChoice t x w j := by simp only [IsChoice, ht']
  obtain ⟨w', hw', hw''⟩ := exists_mem_scl (X := C) (P := fun v : Fin 3 → M ↦
    IsChoice (v 1) (v 2) (v 0) j) ((recPred_isChoice.defPred j).comp (F := fun v : Fin 3 → M ↦
      ![v 1, v 2, v 0]) (by show_definable)) (b := ![(t' : M), x])
      (Fin.forall_fin_two.mpr ⟨natCast_mem_scl _ _, subset_scl _ hx⟩) ⟨w, (h' w).mpr h⟩
  exact h.unique ((h' w').mp hw'') ▸ hw'

/-! ### Elements with the same type as a function -/

/-- The element `m` satisfies a formula if and only if almost all values of `f` satisfy it. In other
words, `m` has the same type as the element of the iterated ultrapower that `f` defines. -/
def Realizes (D : Ultrafilter ℕ) (f : (ℤ → ℕ) → M) (m : M) : Prop :=
  ∀ φ : ArithmeticSemisentence 1,
    M ⊧/![m] φ ↔ ∀ᶠ ω in (iter D ℤ : Filter (ℤ → ℕ)), M ⊧/![f ω] φ

namespace Realizes

variable {F : Finset ℤ} {f g : (ℤ → ℕ) → M} {m : M}

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem pred (h : Realizes D f m) {P : (Fin 1 → M) → Prop} (hP : DefPred P) :
    P ![m] ↔ ∀ᶠ ω in (iter D ℤ : Filter (ℤ → ℕ)), P ![f ω] := by
  obtain ⟨φ, hφ⟩ := hP
  simp only [← hφ]
  exact h φ

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
/-- A property is true for almost all `ω` or false for almost all `ω`. -/
theorem eventually_iff {p : Prop} {q : (ℤ → ℕ) → Prop}
    (h : p ↔ ∀ᶠ ω in (iter D ℤ : Filter (ℤ → ℕ)), q ω) :
    ∀ᶠ ω in (iter D ℤ : Filter (ℤ → ℕ)), (p ↔ q ω) := by
  by_cases hp : p
  · exact (h.mp hp).mono fun ω hω ↦ by simp [hp, hω]
  · exact (Ultrafilter.eventually_not.mpr (mt h.mpr hp)).mono fun ω hω ↦ by simp [hp, hω]

/-- **Forth.** Let `m` have the same type as `f`. For every further coded function `g` there is an
element `m'` such that `⟪m, m'⟫` has the same type as `⟪f, g⟫`. -/
theorem forth (hM : RecursivelySaturated ℒₒᵣ M) (hD : IsCodedUltrafilter M D) {c : M}
    (hc : IsNonstandardElement c) (hf : CodedOn F f) (hg : CodedOn F g) (h : Realizes D f m) :
    ∃ m', Realizes D (fun ω ↦ ⟪f ω, g ω⟫) ⟪m, m'⟫ := by
  obtain ⟨a, r, hr, hfg⟩ := hf.pair hg
  -- the type of the pair is coded
  obtain ⟨t, ht⟩ := hD.exists_code_limit hM hc (P := fun j (v : Fin 2 → M) ↦
    M ⊧/![r (v 0) (v 1)] (nthFormula 1 j)) (.nthFormula fun j ↦ .vecCons
      (.app₂ (.proj 0) (.proj 1) hr) .vecEmpty j) ![a] F
  have ht' (j : ℕ) : (j : M) ∈ t ↔ ∀ᶠ ω in (iter D ℤ : Filter (ℤ → ℕ)),
      M ⊧/![⟪f ω, g ω⟫] (nthFormula 1 j) := by
    refine (ht j).trans (Filter.eventually_congr (.of_forall fun ω ↦ ?_))
    exact iff_of_eq (congrArg (fun x ↦ M ⊧/![x] (nthFormula 1 j)) (hfg ω).symm)
  obtain ⟨m', hm'⟩ := exists_forall_of_recPred hM (P := fun j (v : Fin 3 → M) ↦
    ((j : M) ∈ v 1 ↔ M ⊧/![⟪v 2, v 0⟫] (nthFormula 1 j))) (by show_definable) ![t, m] fun J ↦ by
      refine (h.pred (defPred_exists_agree t J)).mpr ?_
      have h₂ : ∀ᶠ ω in (iter D ℤ : Filter (ℤ → ℕ)), ∀ j ∈ Finset.range (J + 1),
          ((j : M) ∈ t ↔ M ⊧/![⟪f ω, g ω⟫] (nthFormula 1 j)) :=
        (Filter.eventually_all_finset _).mpr fun j _ ↦ eventually_iff (ht' j)
      exact h₂.mono fun ω hω ↦ ⟨g ω, fun j hj ↦ hω j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))⟩
  refine ⟨m', fun φ ↦ ?_⟩
  have h₁ := (hm' (Encodable.encode φ)).symm.trans (ht' (Encodable.encode φ))
  simpa [nthFormula_encode] using h₁

/-- **Back.** Let `m` have the same type as `f`, where `f` is a coded function with values in the
elementary submodel `C`. For every further element `m'` there is a coded function `g` with values in
`C` such that `⟪m, m'⟫` has the same type as `⟪f, g⟫`. The function `g` uses a new coordinate `r`
below the coordinates of `f`: the value `g ω` is the least `y` such that the pair `⟪f ω, y⟫` agrees
with `⟪m, m'⟫` on the first `ω r` formulas. -/
theorem back (hM : RecursivelySaturated ℒₒᵣ M) (hD : IsCodedUltrafilter M D) {c : M}
    (hc : IsNonstandardElement c) {C : Set M} (hC : scl C ⊆ C) (hf : CodedOn F f)
    (hfC : ∀ ω, f ω ∈ C) (h : Realizes D f m) (m' : M) :
    ∃ (F' : Finset ℤ) (g : (ℤ → ℕ) → M), F ⊆ F' ∧ CodedOn F' g ∧ (∀ ω, g ω ∈ C) ∧
      Realizes D (fun ω ↦ ⟪f ω, g ω⟫) ⟪m, m'⟫ := by
  obtain ⟨a, r, hr, hfr⟩ := id hf
  -- the type of the pair is coded
  obtain ⟨S, hS⟩ := exists_table_of_recPred hM (P := fun j (v : Fin 3 → M) ↦
    M ⊧/![⟪v 1, v 2⟫] (nthFormula 1 j)) (by show_definable) ![m, m'] 1
  obtain ⟨t, ht⟩ := DefPred.exists_code (M := M) (P := fun v : Fin 2 → M ↦ ⟪v 0, 0⟫ ∈ v 1)
    (by show_definable) ![S] c
  have ht' (j : ℕ) : (j : M) ∈ t ↔ M ⊧/![⟪m, m'⟫] (nthFormula 1 j) :=
    ((ht j).trans (and_iff_right (hc j))).trans (hS j 0 (by simp))
  -- a table with the values of the new function
  have hL {n : ℕ} {t x w : ℕ → (Fin n → M) → M} (ht : RecFun t) (hx : RecFun x) (hw : RecFun w) :
      RecPred fun j v ↦ IsChoice (t j v) (x j v) (w j v) j :=
    recPred_isChoice.comp (F := fun j v ↦ ![t j v, x j v, w j v])
      (.vecCons ht (.vecCons hx (.vecCons hw .vecEmpty)))
  have hr' {n : ℕ} {x y : ℕ → (Fin n → M) → M} (hx : RecFun x) (hy : RecFun y) :
      RecFun fun j v ↦ r (x j v) (y j v) := .app₂ hx hy hr
  obtain ⟨T, hT⟩ := exists_forall_of_recPred hM (P := fun j (v : Fin 4 → M) ↦ ∀ z, z < v 3 →
    IsChoice (v 1) (r z (v 2)) (znth (v 0) ⟪(j : M), z⟫) j)
      (.all (.imp (by show_definable) (hL (.proj 2) (hr' (.proj 0) (.proj 3)) (by show_definable))))
        ![t, a, c] fun J ↦ by
      obtain ⟨G, hG, hG'⟩ := exists_least (M := M) (P := fun v : Fin 4 → M ↦ ∃ k : Fin (J + 1),
        π₁ (v 1) = ((k : ℕ) : M) ∧ IsChoice (v 2) (r (π₂ (v 1)) (v 3)) (v 0) k)
          (.fex fun k ↦ .and (by show_definable) ((recPred_isChoice.defPred k).comp
            (F := fun v : Fin 4 → M ↦ ![v 2, r (π₂ (v 1)) (v 3), v 0])
              (by show_definable [hr.app₂])))
      obtain ⟨s, -, -, hs⟩ := hG.exists_code ![t, a] ⟪((J + 1 : ℕ) : M), c⟫
      refine ⟨s, fun j hj z hz ↦ ?_⟩
      have hj' : j < J + 1 := Nat.lt_succ_of_le hj
      obtain ⟨w, hw⟩ := exists_isChoice t (r z a) j
      obtain ⟨⟨k, hk, hk'⟩, -⟩ := hG' ![⟪(j : M), z⟫, t, a]
        ⟨w, ⟨j, hj'⟩, by simp, by simpa using hw⟩
      have hjk : j = k := by simpa using hk
      subst hjk
      change IsChoice t (r z a) (znth s ⟪(k : M), z⟫) k
      rw [hs _ (pair_lt_pair (by exact_mod_cast hj') hz)]
      simpa using hk'
  -- a new coordinate
  obtain ⟨b, hb⟩ := F.bddBelow
  let q : ℤ := b - 1
  have hq (i : ℤ) (hi : i ∈ F) : q < i := by have := hb hi; omega
  have hqF : q ∉ F := fun h ↦ (hq q h).false
  have hsrt : srt (insert q F) = q :: srt F :=
    Finset.sort_insert (· ≤ ·) (fun i hi ↦ (hq i hi).le) hqF
  let g (ω : ℤ → ℕ) : M := znth T (enc (q :: srt F) ω)
  have hg (ω : ℤ → ℕ) : IsChoice t (f ω) (g ω) (ω q) := by
    have h₁ := hT (ω q) (enc (srt F) ω) (hc _)
    rw [← coe_pair_eq_pair_coe] at h₁
    rw [hfr]
    exact h₁
  refine ⟨insert q F, g, Finset.subset_insert q F,
    ⟨T, fun x y ↦ znth y x, by show_definable, fun ω ↦ by rw [hsrt]⟩,
    fun ω ↦ hC ((hg ω).mem_scl (hfC ω)), fun φ ↦ ?_⟩
  -- almost always there is an element that agrees on many formulas
  have key (i : ℕ) : ∀ᶠ ω in (iter D ℤ : Filter (ℤ → ℕ)), i ≤ ω q ∧ ∃ y, Agree t (f ω) y (ω q) := by
    rw [eventually_iter_iff (F := insert q F) (fun ω ω' hω ↦ by
      rw [hω q (by simp), hf.dependsOn fun i hi ↦ hω i (by simpa using .inr hi)]) fun _ ↦ 0]
    rw [show (insert q F).sort (· ≤ ·) = q :: srt F from hsrt, eventually_iterList_cons]
    refine (hD.eventually_lt i).mono fun n hn ↦ ?_
    have h₁ : ∀ᶠ ω in (iterList D (srt F) (Function.update (fun _ ↦ 0) q n) : Filter (ℤ → ℕ)),
        ∃ y, Agree t (f ω) y n :=
      (eventually_iter_iff (F := F) (fun ω ω' hω ↦ by rw [hf.dependsOn hω]) _).mp
        ((h.pred (defPred_exists_agree t n)).mp ⟨m', fun j _ ↦ ht' j⟩)
    refine (h₁.and (eventually_iterList_apply (by simpa using hqF) _)).mono fun ω hω ↦ ?_
    rw [Function.update_self] at hω
    rw [hω.2]
    exact ⟨hn.le, hω.1⟩
  have h₁ : ∀ᶠ ω in (iter D ℤ : Filter (ℤ → ℕ)), ((Encodable.encode φ : ℕ) : M) ∈ t ↔
      M ⊧/![⟪f ω, g ω⟫] φ := (key (Encodable.encode φ)).mono fun ω hω ↦ by
    have h₂ := ((hg ω).resolve_right fun h ↦ h.1 hω.2).1 _ hω.1
    rwa [nthFormula_encode] at h₂
  have h₂ := ht' (Encodable.encode φ)
  rw [nthFormula_encode] at h₂
  exact (h₂.symm.trans Filter.eventually_const.symm).trans (Filter.eventually_congr h₁)

end Realizes

end P0034
