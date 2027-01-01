module

public import Formalized.P0034.Functions
public import Formalized.P0034.Shift

/-!
# P0034: an automorphism with a given submodel of fixed points

Let `M` be a countable recursively saturated model of Peano arithmetic in which the standard numbers
form a strong cut, and let `C` be an elementary submodel. By the back-and-forth property of
`Formalized.P0034.Functions` the elements of `M` correspond to the coded functions with values in
`C`, up to equality almost everywhere (`P0034.exists_correspondence`). The shift of the coordinates
acts on these functions. So it gives an automorphism of `M`, and its fixed points correspond to the
functions that are constant almost everywhere, that is, to the elements of `C`
(`P0034.exists_aut`).
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open Ultrafilter (iterList iter eventually_iter_comp_iff)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0034

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {D : Ultrafilter ℕ} {C : Set M}

/-- The coded functions of finitely many coordinates with values in `C`. -/
def Fn (C : Set M) : Type := {f : (ℤ → ℕ) → M // (∃ F, CodedOn F f) ∧ ∀ ω, f ω ∈ C}

instance : CoeFun (Fn C) fun _ ↦ (ℤ → ℕ) → M := ⟨Subtype.val⟩

/-- A coded function is determined by a finite set, an element of `M` and a formula. -/
instance [Countable M] : Countable (Fn C) := by
  have h (f : Fn C) : ∃ (F : Finset ℤ) (a : M) (φ : ArithmeticSemisentence 3),
      ∀ y ω, M ⊧/![y, enc (srt F) ω, a] φ ↔ y = f ω := by
    obtain ⟨f, ⟨F, a, h, ⟨φ, hφ⟩, hf⟩, -⟩ := f
    exact ⟨F, a, φ, fun y ω ↦ (hφ y ![enc (srt F) ω, a]).trans
      (iff_of_eq (congrArg (y = ·) (hf ω).symm))⟩
  choose F a φ hφ using h
  refine Function.Injective.countable (f := fun f ↦ (F f, a f, φ f)) fun f g hfg ↦ ?_
  simp only [Prod.mk.injEq] at hfg
  refine Subtype.ext (funext fun ω ↦ ?_)
  have h₁ := (hφ f (f ω) ω).mpr rfl
  rw [hfg.1, hfg.2.1, hfg.2.2] at h₁
  exact (hφ g (f ω) ω).mp h₁

/-- The composition of a function with a map that moves the coordinates. -/
def Fn.comp (f : Fn C) (σ : ℤ → ℤ) : Fn C :=
  ⟨fun ω ↦ f.1 (ω ∘ σ), f.2.1.imp' (·.image σ) fun _ hF ↦ hF.comp σ, fun _ ↦ f.2.2 _⟩

/-- A constant function. -/
def Fn.const {x : M} (hx : x ∈ C) : Fn C := ⟨fun _ ↦ x, ⟨∅, .const x⟩, fun _ ↦ hx⟩

/-- **The correspondence.** Every coded function with values in `C` is related to an element of
`M`, and conversely, such that related tuples have the same type. -/
theorem exists_correspondence [Countable M] (hM : RecursivelySaturated ℒₒᵣ M)
    (hD : IsCodedUltrafilter M D) {c : M} (hc : IsNonstandardElement c) (hC : scl C ⊆ C) :
    ∃ R : Fn C → M → Prop, (∀ f, ∃ y, R f y) ∧ (∀ y, ∃ f, R f y) ∧
      ∀ {l : ℕ} (f : Fin l → Fn C) (y : Fin l → M), (∀ i, R (f i) (y i)) →
        ∀ {P : (Fin l → M) → Prop}, DefPred P →
          (P y ↔ ∀ᶠ ω in (iter D ℤ : Filter (ℤ → ℕ)), P fun i ↦ f i ω) := by
  have h0 : (0 : M) ∈ C := hC (by simpa using natCast_mem_scl C 0)
  have : Nonempty M := ⟨0⟩
  have : Nonempty (Fn C) := ⟨.const h0⟩
  obtain ⟨en, hen⟩ := exists_surjective_nat M
  obtain ⟨fn, hfn⟩ := exists_surjective_nat (Fn C)
  have hpair {x y : M} (hx : x ∈ C) (hy : y ∈ C) : ⟪x, y⟫ ∈ C :=
    hC (DefFun.mem_scl (f := fun v : Fin 2 → M ↦ ⟪v 0, v 1⟫) (by show_definable) (b := ![x, y])
      (Fin.forall_fin_two.mpr ⟨subset_scl _ hx, subset_scl _ hy⟩))
  -- the pairs of the back-and-forth argument
  have step (n : ℕ) (p : {p : Fn C × M // Realizes D p.1 p.2}) :
      ∃ q : {p : Fn C × M // Realizes D p.1 p.2}, (∀ ω, π₁ (π₁ (q.1.1 ω)) = p.1.1 ω) ∧
        π₁ (π₁ q.1.2) = p.1.2 ∧ (∀ ω, π₂ (π₁ (q.1.1 ω)) = fn n ω) ∧ π₂ q.1.2 = en n := by
    obtain ⟨⟨⟨f, ⟨F, hF⟩, hfC⟩, m⟩, hp⟩ := p
    obtain ⟨G, hG⟩ := (fn n).2.1
    replace hF := hF.mono (Finset.subset_union_left (s₂ := G))
    replace hG := hG.mono (Finset.subset_union_right (s₁ := F))
    obtain ⟨m', hm'⟩ := Realizes.forth hM hD hc hF hG hp
    obtain ⟨F', g, hF', hg, hgC, hg'⟩ := hm'.back hM hD hc hC (hF.pair hG)
      (fun ω ↦ hpair (hfC ω) ((fn n).2.2 ω)) (en n)
    exact ⟨⟨(⟨fun ω ↦ ⟪⟪f ω, (fn n).1 ω⟫, g ω⟫, ⟨F', ((hF.pair hG).mono hF').pair hg⟩,
      fun ω ↦ hpair (hpair (hfC ω) ((fn n).2.2 ω)) (hgC ω)⟩, ⟪⟪m, m'⟫, en n⟫), hg'⟩,
      fun ω ↦ by simp, by simp, fun ω ↦ by simp, by simp⟩
  choose next hn₁ hn₂ hn₃ hn₄ using step
  let p : ℕ → {p : Fn C × M // Realizes D p.1 p.2} := fun n ↦
    Nat.rec ⟨(.const h0, 0), fun φ ↦ Filter.eventually_const.symm⟩ next n
  have hp (n : ℕ) : p (n + 1) = next n (p n) := rfl
  -- a function and an element are related if one definable function gives both of them
  let R (n : ℕ) (f : Fn C) (y : M) : Prop := ∃ h : M → M, (DefFun fun v : Fin 1 → M ↦ h (v 0)) ∧
    (∀ ω, h ((p n).1.1 ω) = f ω) ∧ h (p n).1.2 = y
  have hRmono {n n' : ℕ} (hn : n ≤ n') {f : Fn C} {y : M} (hR : R n f y) : R n' f y := by
    induction hn with
    | refl => exact hR
    | @step n' _ ih =>
      obtain ⟨h, hh, hf, hy⟩ := ih
      refine ⟨fun z ↦ h (π₁ (π₁ z)), by show_definable [hh.app₁], fun ω ↦ ?_, ?_⟩
      · simp only [hp, hn₁, hf]
      · simp only [hp, hn₂, hy]
  refine ⟨fun f y ↦ ∃ n, R n f y, fun f ↦ ?_, fun y ↦ ?_, fun {l} f y hR {P} hP ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := hfn f
    exact ⟨_, n + 1, fun z ↦ π₂ (π₁ z), by show_definable, fun ω ↦ by simp only [hp, hn₃], rfl⟩
  · obtain ⟨n, rfl⟩ := hen y
    refine ⟨⟨fun ω ↦ π₂ ((p (n + 1)).1.1 ω), ?_, fun ω ↦ ?_⟩, n + 1, fun z ↦ π₂ z,
      by show_definable, fun ω ↦ rfl, by simp only [hp, hn₄]⟩
    · obtain ⟨F, hF⟩ := (p (n + 1)).1.1.2.1
      exact ⟨F, hF.map (r := fun z ↦ π₂ z) (by show_definable)⟩
    · exact hC (DefFun.mem_scl (f := fun v : Fin 1 → M ↦ π₂ (v 0)) (by show_definable)
        (b := ![(p (n + 1)).1.1 ω]) fun i ↦ by
          simpa using subset_scl _ ((p (n + 1)).1.1.2.2 ω))
  · choose n hn using hR
    let m := Finset.univ.sup n
    have hm (i) : R m (f i) (y i) := hRmono (Finset.le_sup (Finset.mem_univ i)) (hn i)
    choose h hh hhf hhy using hm
    have h₁ := (p m).2.pred (P := fun v ↦ P fun i ↦ h i (v 0))
      (hP.comp fun i ↦ (hh i).app₁ (.proj 0))
    simpa [hhf, hhy] using h₁

/-- **Fixed points.** Let `M` be a countable recursively saturated model of Peano arithmetic in
which the standard numbers form a strong cut, and let `C` be a subset of `M` that is closed under
definable functions, that is, an elementary submodel. Then there are an automorphism `g` of `M` and
a map `e` that preserves all formulas with parameters from `C`, such that the image of `C` under `e`
is the set of all fixed points of `g`. -/
theorem exists_aut [Countable M] (hM : RecursivelySaturated ℒₒᵣ M) (hS : IsStrong M)
    (hC : scl C ⊆ C) : ∃ g ∈ aut M, ∃ e : C → M,
      (∀ {l : ℕ} (φ : ArithmeticSemisentence l) (v : Fin l → C),
        M ⊧/(e ∘ v) φ ↔ M ⊧/(fun i ↦ (v i : M)) φ) ∧ ∀ y, g y = y ↔ y ∈ Set.range e := by
  obtain ⟨D, hD⟩ := exists_isCodedUltrafilter hS
  obtain ⟨c, hc, -⟩ := hS.exists_bound (F := fun v : Fin 1 → M ↦ v 0) (.proj 0) ![]
  obtain ⟨R, hR₁, hR₂, hR⟩ := exists_correspondence hM hD hc hC
  choose Φ hΦ using hR₁
  choose Ψ hΨ using hR₂
  -- the shift does not change limits
  have hshift (s : ℤ ↪o ℤ) {l : ℕ} (f : Fin l → Fn C) (P : (Fin l → M) → Prop) :
      (∀ᶠ ω in (iter D ℤ : Filter (ℤ → ℕ)), P fun i ↦ (f i).comp s ω) ↔
        ∀ᶠ ω in (iter D ℤ : Filter (ℤ → ℕ)), P fun i ↦ f i ω := by
    choose F hF using fun i ↦ (f i).2.1
    refine eventually_iter_comp_iff (P := fun ω ↦ P fun i ↦ f i ω)
      (F := Finset.univ.biUnion F) (fun ω ω' hω ↦ congrArg P (funext fun i ↦ ?_)) s
    exact (hF i).dependsOn fun j hj ↦ hω j (by simpa using ⟨i, hj⟩)
  have two {f f' : Fn C} {y y' : M} (h : R f y) (h' : R f' y') :
      y = y' ↔ ∀ᶠ ω in (iter D ℤ : Filter (ℤ → ℕ)), f ω = f' ω :=
    hR ![f, f'] ![y, y'] (Fin.forall_fin_two.mpr ⟨h, h'⟩) (P := fun v ↦ v 0 = v 1)
      (by show_definable)
  let σ (f : Fn C) : Fn C := f.comp (shift 1)
  have hσ {f f' : Fn C} (h : ∀ᶠ ω in (iter D ℤ : Filter (ℤ → ℕ)), f ω = f' ω) :
      ∀ᶠ ω in (iter D ℤ : Filter (ℤ → ℕ)), σ f ω = σ f' ω :=
    (hshift (shift 1) ![f, f'] fun v ↦ v 0 = v 1).mpr h
  let g (y : M) : M := Φ (σ (Ψ y))
  have hg {f : Fn C} {y y' : M} (h : R f y) (h' : R (σ f) y') : g y = y' :=
    (two (hΦ _) h').mpr (hσ ((two (hΨ y) h).mp rfl))
  have hgP {l : ℕ} {P : (Fin l → M) → Prop} (hP : DefPred P) (y : Fin l → M) :
      P (fun i ↦ g (y i)) ↔ P y :=
    (hR (fun i ↦ σ (Ψ (y i))) _ (fun i ↦ hΦ _) hP).trans
      ((hshift (shift 1) _ P).trans (hR (fun i ↦ Ψ (y i)) y (fun i ↦ hΨ _) hP).symm)
  have hinj : Function.Injective g := fun x y h ↦
    (hgP (P := fun v : Fin 2 → M ↦ v 0 = v 1) (by show_definable) ![x, y]).mp h
  have hsurj : Function.Surjective g := fun y ↦ by
    refine ⟨Φ ((Ψ y).comp (shift (-1))), hg (hΦ _) ?_⟩
    have h : σ ((Ψ y).comp (shift (-1))) = Ψ y :=
      Subtype.ext (funext fun ω ↦ congrArg (Ψ y).1 (funext fun i ↦ by simp))
    rw [h]
    exact hΨ y
  refine ⟨Equiv.ofBijective g ⟨hinj, hsurj⟩, ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩,
    fun x ↦ Φ (.const x.2), fun {l} φ v ↦ ?_, fun y ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · exact (hgP (P := fun v : Fin 3 → M ↦ v 0 = v 1 + v 2) (by show_definable) ![x + y, x, y]).mpr
      rfl
  · exact (hgP (P := fun v : Fin 3 → M ↦ v 0 = v 1 * v 2) (by show_definable) ![x * y, x, y]).mpr
      rfl
  · exact (hR (fun i ↦ .const (v i).2) _ (fun i ↦ hΦ _) (P := fun v ↦ M ⊧/v φ)
      (by show_definable)).trans (Filter.eventually_const (p := M ⊧/(fun i ↦ (v i : M)) φ))
  · -- a fixed point comes from a function that is constant almost everywhere
    obtain ⟨F, hF⟩ := (Ψ y).2.1
    obtain ⟨ω₀, hω₀⟩ := exists_eventually_eq hF.dependsOn ((two (hΦ _) (hΨ y)).mp h)
    exact ⟨⟨_, (Ψ y).2.2 ω₀⟩, ((two (hΨ y) (hΦ _)).mpr hω₀).symm⟩
  · rintro ⟨x, rfl⟩
    exact hg (hΦ _) (hΦ (.const x.2))

end P0034
