module

public import Formalized.P0147.Defs

/-!
# Samples as pairs of a set and a function

A. Chernikov, *Proper sample compression schemes for VC classes*, arXiv:2611.40502, Definition 1.1,
defines a sample as a pair `(B, ℓ)` of a finite set `B` of points and a function `ℓ` from `B` to
`{0, 1}`. A compression map is defined for the realizable samples only, its values are pairs of a
realizable sample with at most `k` points and an element of `I`, and a reconstruction map is defined
for these pairs. In this file, this definition is written down literally (`P0147.Literal.Scheme`).

In `Formalized.P0147.Defs`, samples are finite sets of labelled points, and the two maps are defined
for all such sets. Theorem `P0147.Literal.exists_isProper_iff` says that this makes no difference: a
nonempty class has a proper scheme of one kind if and only if it has one of the other kind, with the
same number `k` and the same set `I`, and so with the same total size. The file is not used in the
proof of the theorems.
-/

@[expose] public section

universe u v

namespace P0147.Literal

variable {X : Type u} {C : Set (X → Bool)} {k : ℕ} {I : Type v}

/-! ### The definitions -/

/-- A sample `(B, ℓ)`: a finite set `B ⊆ X` and a function `ℓ : B → {0, 1}`. -/
structure Sample (X : Type u) where
  /-- The points of the sample. -/
  B : Finset X
  /-- The labels. -/
  l : B → Bool

/-- The sample `(B, ℓ)` is realizable if `ℓ` is the restriction of a member of `C`. -/
def Sample.Realizable (C : Set (X → Bool)) (s : Sample X) : Prop :=
  ∃ c ∈ C, ∀ x : s.B, c x = s.l x

/-- A labelled sample compression scheme with kernel size `k` and side information in `I`. It
consists of a map `κ` from the realizable samples to the pairs of a realizable sample with at most
`k` points and an element of `I`, and of a map `ρ` from these pairs to functions on `X`. For every
realizable sample, `κ (B, ℓ) = ((T, ℓ|T), i)` for some `T ⊆ B` and some `i`, and the function
`ρ (κ (B, ℓ))` agrees with `ℓ` on `B`. -/
structure Scheme (C : Set (X → Bool)) (k : ℕ) (I : Type v) where
  /-- The compression map. -/
  κ : {s : Sample X // s.Realizable C} → {s : Sample X // s.Realizable C ∧ s.B.card ≤ k} × I
  /-- The reconstruction map. -/
  ρ : {s : Sample X // s.Realizable C ∧ s.B.card ≤ k} × I → X → Bool
  subsample : ∀ s, ∃ h : (κ s).1.1.B ⊆ s.1.B, ∀ x, (κ s).1.1.l x = s.1.l ⟨x, h x.2⟩
  agrees : ∀ s, ∀ x : s.1.B, ρ (κ s) x = s.1.l x

/-- The scheme is proper if the range of `ρ` is contained in `C`. -/
def Scheme.IsProper (σ : Scheme C k I) : Prop := ∀ p, σ.ρ p ∈ C

/-! ### Samples as sets of labelled points -/

open Classical in
/-- The set of labelled points of a sample. -/
noncomputable def toFinset (s : Sample X) : Finset (X × Bool) :=
  s.B.attach.image fun x => (x.1, s.l x)

theorem mem_toFinset {s : Sample X} {x : X} {b : Bool} :
    (x, b) ∈ toFinset s ↔ ∃ h : x ∈ s.B, s.l ⟨x, h⟩ = b := by
  simp [toFinset]

/-- The number of points does not change. -/
theorem card_toFinset (s : Sample X) : (toFinset s).card = s.B.card := by
  classical
  rw [toFinset, Finset.card_image_of_injective, Finset.card_attach]
  intro x y h
  exact Subtype.ext (Prod.mk.inj h).1

open Classical in
/-- The sample that belongs to a set of labelled points. A point with two labels gets the
label `1`. -/
noncomputable def ofFinset (S : Finset (X × Bool)) : Sample X :=
  ⟨S.image Prod.fst, fun x => decide ((x.1, true) ∈ S)⟩

/-- If a function agrees with a set of labelled points, then it gives the labels of the sample. -/
theorem ofFinset_l {S : Finset (X × Bool)} {c : X → Bool} (hc : Agrees c S) (x : (ofFinset S).B) :
    (ofFinset S).l x = c x := by
  classical
  obtain ⟨x, hx⟩ := x
  obtain ⟨⟨y, b⟩, hy, rfl⟩ := Finset.mem_image.1 hx
  have h1 : c y = b := hc _ hy
  have h2 : (y, true) ∈ S ↔ c y = true :=
    ⟨fun h => hc _ h, fun h => by rw [← h, h1]; exact hy⟩
  simp only [ofFinset, h2]
  cases c y <;> simp

theorem realizable_ofFinset {S : Finset (X × Bool)} (h : P0147.Realizable C S) :
    (ofFinset S).Realizable C := by
  obtain ⟨c, hc, hS⟩ := h
  exact ⟨c, hc, fun x => (ofFinset_l hS x).symm⟩

/-- For realizable samples, the two maps are inverse to each other. -/
theorem toFinset_ofFinset {S : Finset (X × Bool)} (h : P0147.Realizable C S) :
    toFinset (ofFinset S) = S := by
  classical
  obtain ⟨c, hc, hS⟩ := h
  ext ⟨x, b⟩
  rw [mem_toFinset]
  constructor
  · rintro ⟨hx, rfl⟩
    rw [ofFinset_l hS]
    obtain ⟨⟨y, b⟩, hy, rfl⟩ := Finset.mem_image.1 hx
    have : c y = b := hS _ hy
    simpa [this] using hy
  · intro hx
    exact ⟨Finset.mem_image.2 ⟨_, hx, rfl⟩, by rw [ofFinset_l hS]; exact hS _ hx⟩

theorem realizable_toFinset {s : Sample X} (h : s.Realizable C) :
    P0147.Realizable C (toFinset s) := by
  obtain ⟨c, hc, hs⟩ := h
  refine ⟨c, hc, fun ⟨x, b⟩ hp => ?_⟩
  obtain ⟨hx, rfl⟩ := mem_toFinset.1 hp
  exact hs ⟨x, hx⟩

/-- For realizable samples, the two maps are inverse to each other. -/
theorem ofFinset_toFinset {s : Sample X} (h : s.Realizable C) : ofFinset (toFinset s) = s := by
  classical
  obtain ⟨B, l⟩ := s
  have hB : (ofFinset (toFinset ⟨B, l⟩)).B = B := by
    ext x
    simp [ofFinset, toFinset]
  have hl : ∀ x (hx : x ∈ (ofFinset (toFinset ⟨B, l⟩)).B) (hx' : x ∈ B),
      (ofFinset (toFinset ⟨B, l⟩)).l ⟨x, hx⟩ = l ⟨x, hx'⟩ := by
    intro x hx hx'
    obtain ⟨c, hc, hs⟩ := realizable_toFinset h
    rw [ofFinset_l hs]
    exact hs (x, l ⟨x, hx'⟩) (mem_toFinset.2 ⟨hx', rfl⟩)
  generalize ofFinset (toFinset ⟨B, l⟩) = s' at hB hl
  obtain ⟨B', l'⟩ := s'
  dsimp only at hB hl
  subst hB
  congr 1
  exact funext fun x => hl x.1 x.2 x.2

/-! ### The comparison -/

open Classical in
/-- A proper scheme in the sense of Chernikov gives one in the sense of `P0147.Scheme`. -/
theorem Scheme.IsProper.exists_scheme (hC : C.Nonempty) {σ : Scheme C k I} (hσ : σ.IsProper) :
    ∃ τ : P0147.Scheme C k I, τ.IsProper := by
  let i₀ : I := (σ.κ ⟨⟨∅, fun _ => false⟩, hC.some, hC.some_mem,
    fun x => absurd x.2 (Finset.notMem_empty _)⟩).2
  let κ : Finset (X × Bool) → Finset (X × Bool) × I := fun S =>
    if h : P0147.Realizable C S then (toFinset (σ.κ ⟨ofFinset S, realizable_ofFinset h⟩).1.1,
      (σ.κ ⟨ofFinset S, realizable_ofFinset h⟩).2) else (∅, i₀)
  let ρ : Finset (X × Bool) → I → X → Bool := fun T i =>
    if h : (ofFinset T).Realizable C ∧ (ofFinset T).B.card ≤ k then σ.ρ (⟨ofFinset T, h⟩, i)
    else hC.some
  have hκ : ∀ S (h : P0147.Realizable C S),
      ρ (κ S).1 (κ S).2 = σ.ρ (σ.κ ⟨ofFinset S, realizable_ofFinset h⟩) := by
    intro S h
    simp only [κ, h, ↓reduceDIte]
    have h1 := (σ.κ ⟨ofFinset S, realizable_ofFinset h⟩).1.2
    have h2 := ofFinset_toFinset h1.1
    simp only [ρ]
    rw [dite_eq_left (by rw [h2]; exact h1)]
    congr 1
    exact Prod.ext (Subtype.ext h2) rfl
  refine ⟨⟨κ, ρ, fun S hS => ?_, fun S hS => ?_, fun S hS => ?_⟩, fun S hS => ?_⟩
  · simp only [κ, hS, ↓reduceDIte]
    obtain ⟨h1, h2⟩ := σ.subsample ⟨ofFinset S, realizable_ofFinset hS⟩
    intro ⟨x, b⟩ hx
    obtain ⟨hx', rfl⟩ := mem_toFinset.1 hx
    rw [h2]
    have h3 : (x, (ofFinset S).l ⟨x, h1 hx'⟩) ∈ toFinset (ofFinset S) :=
      mem_toFinset.2 ⟨h1 hx', rfl⟩
    rwa [toFinset_ofFinset hS] at h3
  · simp only [κ, hS, ↓reduceDIte]
    rw [card_toFinset]
    exact (σ.κ ⟨ofFinset S, realizable_ofFinset hS⟩).1.2.2
  · rw [hκ S hS]
    obtain ⟨c, hc, hcS⟩ := id hS
    intro ⟨x, b⟩ hx
    have h1 : x ∈ (ofFinset S).B := Finset.mem_image.2 ⟨_, hx, rfl⟩
    rw [σ.agrees ⟨ofFinset S, realizable_ofFinset hS⟩ ⟨x, h1⟩, ofFinset_l hcS]
    exact hcS _ hx
  · change ρ (κ S).1 (κ S).2 ∈ C
    rw [hκ S hS]
    exact hσ _

/-- A proper scheme in the sense of `P0147.Scheme` gives one in the sense of Chernikov. -/
theorem exists_scheme (hC : C.Nonempty) {σ : P0147.Scheme C k I} (hσ : σ.IsProper) :
    ∃ τ : Scheme C k I, τ.IsProper := by
  obtain ⟨τ, -, hτ⟩ := hσ.exists_forall_reconstruct_mem hC
  have key : ∀ s : {s : Sample X // s.Realizable C},
      P0147.Realizable C (τ.compress (toFinset s.1)).1 := fun s => by
    obtain ⟨c, hc, hcS⟩ := realizable_toFinset s.2
    exact ⟨c, hc, fun p hp => hcS p (τ.compress_subset _ (realizable_toFinset s.2) hp)⟩
  have hcard : ∀ s : {s : Sample X // s.Realizable C},
      (ofFinset (τ.compress (toFinset s.1)).1).B.card ≤ k := fun s => by
    rw [← card_toFinset, toFinset_ofFinset (key s)]
    exact τ.card_compress_le _ (realizable_toFinset s.2)
  refine ⟨⟨fun s => (⟨ofFinset (τ.compress (toFinset s.1)).1, realizable_ofFinset (key s),
    hcard s⟩, (τ.compress (toFinset s.1)).2), fun p => τ.reconstruct (toFinset p.1.1) p.2,
    fun s => ?_, fun s x => ?_⟩, fun p => hτ _ _⟩
  · have hsub := τ.compress_subset _ (realizable_toFinset s.2)
    have h1 : ∀ x ∈ (ofFinset (τ.compress (toFinset s.1)).1).B, x ∈ s.1.B := fun x hx => by
      classical
      obtain ⟨⟨y, b⟩, hy, rfl⟩ := Finset.mem_image.1 hx
      exact (mem_toFinset.1 (hsub hy)).1
    refine ⟨h1, fun x => ?_⟩
    have h2 : (x.1, (ofFinset (τ.compress (toFinset s.1)).1).l x) ∈
        toFinset (ofFinset (τ.compress (toFinset s.1)).1) := mem_toFinset.2 ⟨x.2, rfl⟩
    rw [toFinset_ofFinset (key s)] at h2
    exact (mem_toFinset.1 (hsub h2)).2.symm
  · dsimp only
    rw [toFinset_ofFinset (key s)]
    exact τ.agrees _ (realizable_toFinset s.2) (x.1, s.1.l x) (mem_toFinset.2 ⟨x.2, rfl⟩)

/-- **The two definitions of proper schemes agree.** A nonempty class has a proper labelled sample
compression scheme as in Definition 1.1 of Chernikov if and only if it has one as in
`Formalized.P0147.Defs`, with the same `k` and the same `I`. -/
theorem exists_isProper_iff (hC : C.Nonempty) :
    (∃ σ : Scheme C k I, σ.IsProper) ↔ ∃ σ : P0147.Scheme C k I, σ.IsProper :=
  ⟨fun ⟨_, hσ⟩ => hσ.exists_scheme hC, fun ⟨_, hσ⟩ => exists_scheme hC hσ⟩

end P0147.Literal
