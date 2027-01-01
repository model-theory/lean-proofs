module

public import Formalized.P0109.General.Linear.Big

/-!
# The conditions on structure constants are definable

A Lie algebra with non-degenerate Killing form on `K ^ n` is given by its structure constants, and a
group of automorphisms by a family of matrices (`IsLieData`). This file shows that the conditions on
these data are definable conditions on parameters (`definableOver_isLieData`). So they can be
transferred from a structure to an elementary extension and back.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {K : Type w} [Field K] [L.Structure K] [DefinableField L K]
  {X : Type*} [PlotSpace L K X] {D : Set K} {n : ℕ}

theorem definableOver_mulVec {A : X → Matrix (Fin n) (Fin n) K} {y : X → Fin n → K}
    (hA : ∀ i j, L.DefinableOver D fun x => A x i j) (hy : L.DefinableOver D y) :
    L.DefinableOver D fun x => (A x).mulVec (y x) :=
  .pi fun i => .sum fun j => .mul (hA i j) ((DefinableOver.apply j).comp hy)

theorem definableOver_mul_matrix {A B : X → Matrix (Fin n) (Fin n) K}
    (hA : ∀ i j, L.DefinableOver D fun x => A x i j)
    (hB : ∀ i j, L.DefinableOver D fun x => B x i j) (i j : Fin n) :
    L.DefinableOver D fun x => (A x * B x) i j := by
  simp only [Matrix.mul_apply]
  exact .sum fun k => .mul (hA i k) (hB k j)

omit [Field K] [DefinableField L K] in
theorem definableOver_eq_matrix {A B : X → Matrix (Fin n) (Fin n) K}
    (hA : ∀ i j, L.DefinableOver D fun x => A x i j)
    (hB : ∀ i j, L.DefinableOver D fun x => B x i j) :
    L.DefinableOver D fun x => A x = B x := by
  simp only [← Matrix.ext_iff]
  exact .forall_finite fun i => .forall_finite fun j => .eq (hA i j) (hB i j)

variable {c : X → Fin n → Fin n → Fin n → K}

theorem definableOver_brk (hc : ∀ i j k, L.DefinableOver D fun x => c x i j k)
    {y z : X → Fin n → K} (hy : L.DefinableOver D y) (hz : L.DefinableOver D z) :
    L.DefinableOver D fun x => brk (c x) (y x) (z x) :=
  .pi fun k => .sum fun i => .sum fun j =>
    .mul (.mul ((DefinableOver.apply i).comp hy) ((DefinableOver.apply j).comp hz)) (hc i j k)

theorem definableOver_isLieConst (hc : ∀ i j k, L.DefinableOver D fun x => c x i j k) :
    L.DefinableOver D fun x => IsLieConst (c x) := by
  have h₀ {Y : Type _} [PlotSpace L K Y] : L.DefinableOver D fun _ : Y => (0 : Fin n → K) :=
    .const_tuple fun _ => DefinableOver.zero.mem_dcl
  have h₁ : L.DefinableOver D fun x => (∀ y : Fin n → K, brk (c x) y y = 0) ∧
      ∀ y z w : Fin n → K, brk (c x) y (brk (c x) z w) =
        brk (c x) (brk (c x) y z) w + brk (c x) z (brk (c x) y w) := by
    refine .and (.forall_tuple (.eq_tuple (definableOver_brk (fun i j k => (hc i j k).comp .fst)
      .snd .snd) h₀)) (.forall_tuple (.forall_tuple (.forall_tuple (.eq_tuple ?_ ?_))))
    · have hc' := fun i j k => (hc i j k).comp
        (g := fun p : ((X × (Fin n → K)) × (Fin n → K)) × (Fin n → K) => p.1.1.1) (by fun_prop)
      exact definableOver_brk hc' (by fun_prop) (definableOver_brk hc' (by fun_prop) .snd)
    · have hc' := fun i j k => (hc i j k).comp
        (g := fun p : ((X × (Fin n → K)) × (Fin n → K)) × (Fin n → K) => p.1.1.1) (by fun_prop)
      have h₂ := definableOver_brk hc' (definableOver_brk hc'
        (y := fun p => p.1.1.2) (z := fun p => p.1.2) (by fun_prop) (by fun_prop))
        (z := fun p => p.2) .snd
      have h₃ := definableOver_brk hc' (y := fun p => p.1.2) (by fun_prop) (definableOver_brk hc'
        (y := fun p => p.1.1.2) (z := fun p => p.2) (by fun_prop) .snd)
      exact .pi fun k => .add ((DefinableOver.apply k).comp h₂) ((DefinableOver.apply k).comp h₃)
  refine (congrArg _ (funext fun x => propext ?_)).mp h₁
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.self, h.leibniz⟩⟩

theorem definableOver_isNondegConst (hc : ∀ i j k, L.DefinableOver D fun x => c x i j k) :
    L.DefinableOver D fun x => IsNondegConst (c x) := by
  have h₀ {Y : Type _} [PlotSpace L K Y] : L.DefinableOver D fun _ : Y => (0 : Fin n → K) :=
    .const_tuple fun _ => DefinableOver.zero.mem_dcl
  have h₁ {Y : Type _} [PlotSpace L K Y] (k : Fin n) :
      L.DefinableOver D fun _ : Y => (Pi.single k 1 : Fin n → K) := by
    refine .const_tuple fun i => ?_
    rw [Pi.single_apply]
    split_ifs
    · exact DefinableOver.one.mem_dcl
    · exact DefinableOver.zero.mem_dcl
  refine .forall_tuple (.imp (.forall_tuple (.eq (.sum fun k => ?_) .zero)) (.eq_tuple .snd h₀))
  have hc' := fun i j k => (hc i j k).comp
    (g := fun p : (X × (Fin n → K)) × (Fin n → K) => p.1.1) (by fun_prop)
  exact (DefinableOver.apply k).comp (definableOver_brk hc' (y := fun p => p.1.2) (by fun_prop)
    (definableOver_brk hc' (y := fun p => p.2) .snd (h₁ k)))

theorem definableOver_isConstAut' (hc : ∀ i j k, L.DefinableOver D fun x => c x i j k)
    {A : X → Matrix (Fin n) (Fin n) K} (hA : ∀ i j, L.DefinableOver D fun x => A x i j) :
    L.DefinableOver D fun x => IsConstAut (c x) (A x) := by
  have h₀ {Y : Type _} [PlotSpace L K Y] (i j : Fin n) :
      L.DefinableOver D fun _ : Y => (1 : Matrix (Fin n) (Fin n) K) i j := by
    refine .const ?_
    rw [Matrix.one_apply]
    split_ifs
    · exact DefinableOver.one.mem_dcl
    · exact DefinableOver.zero.mem_dcl
  have h₁ : L.DefinableOver D fun x => (∃ b : Fin n × Fin n → K, A x * toMat b = 1 ∧
      toMat b * A x = 1) ∧ ∀ y z, (A x).mulVec (brk (c x) y z) =
        brk (c x) ((A x).mulVec y) ((A x).mulVec z) := by
    have hb : ∀ i j, L.DefinableOver D fun p : X × (Fin n × Fin n → K) => toMat p.2 i j :=
      fun i j => (DefinableOver.apply (i, j)).comp .snd
    have hA₁ := fun i j => (hA i j).comp (g := fun p : X × (Fin n × Fin n → K) => p.1) .fst
    refine .and (.exists_tuple (.and
      (definableOver_eq_matrix (definableOver_mul_matrix hA₁ hb) h₀)
      (definableOver_eq_matrix (definableOver_mul_matrix hb hA₁) h₀))) ?_
    have hc' := fun i j k => (hc i j k).comp
      (g := fun p : (X × (Fin n → K)) × (Fin n → K) => p.1.1) (by fun_prop)
    have hA' := fun i j => (hA i j).comp
      (g := fun p : (X × (Fin n → K)) × (Fin n → K) => p.1.1) (by fun_prop)
    exact .forall_tuple (.forall_tuple (.eq_tuple
      (definableOver_mulVec hA' (definableOver_brk hc' (y := fun p => p.1.2) (by fun_prop) .snd))
      (definableOver_brk hc' (definableOver_mulVec hA' (y := fun p => p.1.2) (by fun_prop))
        (definableOver_mulVec hA' .snd))))
  refine (congrArg _ (funext fun x => propext (and_congr_left' ?_))).mp h₁
  exact ⟨fun ⟨b, h⟩ => ⟨_, h⟩, fun ⟨B, h⟩ => ⟨ofMat B, h⟩⟩

variable {S : Type w} [Group S] [PointGroup L K S n] {m : ℕ}

/-- The conditions on the data that describe a group of automorphisms of finite index of a
semisimple Lie algebra are definable conditions on the parameters. -/
theorem definableOver_isLieData (hc : ∀ i j k, L.DefinableOver D fun x => c x i j k)
    {M : X → S → Matrix (Fin n) (Fin n) K} {F : X → Fin m → Matrix (Fin n) (Fin n) K}
    (hM : ∀ i j, L.DefinableOver D fun p : X × S => M p.1 p.2 i j)
    (hF : ∀ l i j, L.DefinableOver D fun x => F x l i j) :
    L.DefinableOver D fun x => IsLieData (c x) (M x) (F x) := by
  have hM' {Y : Type _} [PlotSpace L K Y] {f : Y → X} {g : Y → S} (hf : L.DefinableOver D f)
      (hg : L.DefinableOver D g) (i j : Fin n) : L.DefinableOver D fun y => M (f y) (g y) i j :=
    (hM i j).comp (g := fun y => (f y, g y)) (hf.prodMk hg)
  have h₁ : L.DefinableOver D fun x => IsLieConst (c x) ∧ IsNondegConst (c x) ∧
      (∀ s t, M x (s * t) = M x s * M x t) ∧ (∀ s t, M x s = M x t → s = t) ∧
      (∀ s, IsConstAut (c x) (M x s)) ∧ (∀ i, IsConstAut (c x) (F x i)) ∧
      ∀ a : Fin n × Fin n → K, IsConstAut (c x) (toMat a) → ∃ i s, toMat a = F x i * M x s := by
    refine .and (definableOver_isLieConst hc) (.and (definableOver_isNondegConst hc) (.and ?_
      (.and ?_ (.and ?_ (.and ?_ ?_)))))
    · exact .forall_pointGroup (.forall_pointGroup (definableOver_eq_matrix
        (hM' (.comp .fst .fst) (.mul_pointGroup (.comp .snd .fst) .snd))
        (definableOver_mul_matrix (hM' (.comp .fst .fst) (.comp .snd .fst))
          (hM' (.comp .fst .fst) .snd))))
    · exact .forall_pointGroup (.forall_pointGroup (.imp (definableOver_eq_matrix
        (hM' (.comp .fst .fst) (.comp .snd .fst)) (hM' (.comp .fst .fst) .snd))
        (.eq_pointGroup (.comp .snd .fst) .snd)))
    · exact .forall_pointGroup (definableOver_isConstAut' (fun i j k => (hc i j k).comp .fst) hM)
    · exact .forall_finite fun l => definableOver_isConstAut' hc (hF l)
    · refine .forall_tuple (.imp (definableOver_isConstAut' (fun i j k => (hc i j k).comp .fst)
        fun i j => (DefinableOver.apply (i, j)).comp .snd) (.exists_finite fun l =>
          .exists_pointGroup (definableOver_eq_matrix
            (fun i j => (DefinableOver.apply (i, j)).comp (.comp .snd .fst))
            (definableOver_mul_matrix (fun i j => (hF l i j).comp (.comp .fst .fst))
              (hM' (.comp .fst .fst) .snd)))))
  refine (congrArg _ (funext fun x => propext ?_)).mp h₁
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    exact ⟨h₁, h₂, h₃, fun s t => h₄ s t, h₅, h₆, fun A hA => h₇ (ofMat A) hA⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    exact ⟨h₁, h₂, h₃, fun s t => @h₄ s t, h₅, h₆, fun a ha => h₇ (toMat a) ha⟩

end P0109.General
