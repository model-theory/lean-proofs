module

public import Formalized.P0081.Defs
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# P0081: graphs with a colour for every block

This is the general construction behind the first upper bound. It starts from a graph `B`, the base,
and a family of blocks, that is, of sets of vertices of `B`. The blocks are indexed by a type `ι`,
and `F x τ` says that the vertex `x` of `B` belongs to the block `τ`. In addition there is a graph
`K`, whose vertices we call colours.

* `P0081.blowup`: a vertex of `blowup B F K` is a vertex of `B` together with a colour for every
  block to which it belongs. Two vertices are adjacent if they are adjacent in `B` and if, for every
  block to which both of them belong, their two colours are adjacent in `K`.
* `P0081.cliqueFree_blowup`: if every complete graph on `k` vertices in `B` lies in a block, and if
  `K` contains no complete graph on `k` vertices, then `blowup B F K` contains none either.
* `P0081.hasWitness_blowup`: conditions under which `blowup B F K` is an EPPA witness for `G`.
* `P0081.card_blowup`: the number of vertices of `blowup B F K`.
-/

@[expose] public section

namespace P0081

open SimpleGraph

variable {V β ι κ : Type*} {k N : ℕ}

/-- The vertices of `blowup B F K`: a vertex `x` of the base with a colour for every block `τ` to
which it belongs. -/
abbrev Blowup (F : β → ι → Prop) (κ : Type*) : Type _ := Σ x : β, ({τ : ι // F x τ} → κ)

/-- The graph on the vertices `x` of `B` with a colour for every block to which `x` belongs. Two
vertices are adjacent if they are adjacent in `B`, and their colours for every common block are
adjacent in `K`. -/
def blowup (B : SimpleGraph β) (F : β → ι → Prop) (K : SimpleGraph κ) :
    SimpleGraph (Blowup F κ) where
  Adj x y := B.Adj x.1 y.1 ∧
    ∀ (τ : ι) (hx : F x.1 τ) (hy : F y.1 τ), K.Adj (x.2 ⟨τ, hx⟩) (y.2 ⟨τ, hy⟩)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun τ hx hy => (h.2 τ hy hx).symm⟩⟩
  loopless := ⟨fun _ h => B.irrefl h.1⟩

variable {B : SimpleGraph β} {F : β → ι → Prop} {K : SimpleGraph κ}

/-- Two vertices are equal if they lie over the same vertex of the base and have the same
colours. -/
theorem Blowup.ext' {x y : Blowup F κ} (h₁ : x.1 = y.1)
    (h₂ : ∀ (τ : ι) (hx : F x.1 τ) (hy : F y.1 τ), x.2 ⟨τ, hx⟩ = y.2 ⟨τ, hy⟩) : x = y := by
  obtain ⟨x, c⟩ := x
  obtain ⟨y, d⟩ := y
  obtain rfl : x = y := h₁
  exact congrArg (Sigma.mk x) (funext fun τ => h₂ τ.1 τ.2 τ.2)

/-! ### Complete subgraphs -/

/-- If the vertices of every complete graph on `k` vertices in `B` belong to a common block, and if
`K` contains no complete graph on `k` vertices, then `blowup B F K` contains none either: the
colours of its vertices for the common block would be pairwise adjacent in `K`. -/
theorem cliqueFree_blowup (hK : K.CliqueFree k)
    (hfit : ∀ g : Fin k → β, (∀ i j, i ≠ j → B.Adj (g i) (g j)) → ∃ τ, ∀ i, F (g i) τ) :
    (blowup B F K).CliqueFree k := by
  by_contra h
  let g := topEmbeddingOfNotCliqueFree h
  have hg : ∀ i j, i ≠ j → (blowup B F K).Adj (g i) (g j) := fun i j hij => g.map_adj_iff.2 hij
  obtain ⟨τ, hτ⟩ := hfit (fun i => (g i).1) fun i j hij => (hg i j hij).1
  let c : completeGraph (Fin k) →g K :=
    ⟨fun i => (g i).2 ⟨τ, hτ i⟩, fun {i j} hij => (hg i j hij).2 τ (hτ i) (hτ j)⟩
  exact IsContained.not_cliqueFree ⟨⟨c, c.injective_of_top_hom⟩⟩ hK

/-! ### Automorphisms -/

/-- The permutation of the vertices of the blowup that is given by a permutation `φ` of the vertices
of the base, a permutation `ρ` of the blocks, and a permutation `σ τ` of the colours for every block
`τ`. -/
def Blowup.perm (φ : Equiv.Perm β) (ρ : Equiv.Perm ι) (h : ∀ x τ, F (φ x) (ρ τ) ↔ F x τ)
    (σ : ι → Equiv.Perm κ) : Equiv.Perm (Blowup F κ) :=
  Equiv.sigmaCongr φ fun x => (ρ.subtypeEquiv fun τ => (h x τ).symm).piCongr fun τ => σ τ.1

/-- The new colour for the block `ρ τ` is the image of the old colour for the block `τ`. -/
theorem Blowup.perm_snd (φ : Equiv.Perm β) (ρ : Equiv.Perm ι) (h : ∀ x τ, F (φ x) (ρ τ) ↔ F x τ)
    (σ : ι → Equiv.Perm κ) (x : Blowup F κ) (τ : ι) (hx : F x.1 τ)
    (hx' : F (Blowup.perm φ ρ h σ x).1 (ρ τ)) :
    (Blowup.perm φ ρ h σ x).2 ⟨ρ τ, hx'⟩ = σ τ (x.2 ⟨τ, hx⟩) :=
  Equiv.piCongr_apply_apply (W := fun _ => κ) (Z := fun _ => κ)
    (ρ.subtypeEquiv fun τ => (h x.1 τ).symm) (fun τ => σ τ.1) x.2 ⟨τ, hx⟩

/-- The automorphism of the blowup that is given by an automorphism `φ` of the base, a permutation
`ρ` of the blocks that is compatible with `φ`, and an automorphism `σ τ` of `K` for every block
`τ`. -/
def blowupIso (φ : B ≃g B) (ρ : Equiv.Perm ι) (h : ∀ x τ, F (φ x) (ρ τ) ↔ F x τ)
    (σ : ι → (K ≃g K)) : blowup B F K ≃g blowup B F K where
  toEquiv := Blowup.perm φ.toEquiv ρ h fun τ => (σ τ).toEquiv
  map_rel_iff' {x y} := by
    let θ := Blowup.perm φ.toEquiv ρ h fun τ => (σ τ).toEquiv
    refine and_congr φ.map_adj_iff ⟨fun H τ hx hy => ?_, fun H τ' hx hy => ?_⟩
    · have hx' : F (θ x).1 (ρ τ) := (h _ _).2 hx
      have hy' : F (θ y).1 (ρ τ) := (h _ _).2 hy
      have := H (ρ τ) hx' hy'
      rw [Blowup.perm_snd _ _ _ _ x τ hx, Blowup.perm_snd _ _ _ _ y τ hy] at this
      exact (σ τ).map_adj_iff.1 this
    · obtain ⟨τ, rfl⟩ := ρ.surjective τ'
      have hx' : F x.1 τ := (h _ _).1 hx
      have hy' : F y.1 τ := (h _ _).1 hy
      rw [Blowup.perm_snd _ _ _ _ x τ hx', Blowup.perm_snd _ _ _ _ y τ hy']
      exact (σ τ).map_adj_iff.2 (H τ hx' hy')

/-! ### The blowup as an EPPA witness -/

/-- Conditions under which `blowup B F K` is an EPPA witness for `G` without a complete graph on `k`
vertices.

* `hK`, `hfit`: the conditions of `cliqueFree_blowup`.
* `hb`, `hadj`: we map the vertex `i` of `G` to the vertex `b i` of the base, with the colour
  `c τ i` for every block `τ` to which `b i` belongs, and this is an embedding of `G` into
  `blowup B F K`.
* `hext`: for every isomorphism `p` between two induced subgraphs of `G` there are an automorphism
  `φ` of the base that extends `p`, a permutation `ρ` of the blocks that is compatible with `φ`, and
  for every block `τ` an automorphism `σ` of `K` that maps the colour of `a` for `τ` to the colour
  of `p a` for `ρ τ`. -/
theorem hasWitness_blowup [Finite β] [Finite ι] [Finite κ] {G : SimpleGraph V}
    (hK : K.CliqueFree k)
    (hfit : ∀ g : Fin k → β, (∀ i j, i ≠ j → B.Adj (g i) (g j)) → ∃ τ, ∀ i, F (g i) τ)
    (b : V → β) (c : ι → V → κ) (hb : Function.Injective b)
    (hadj : ∀ i j, i ≠ j → (G.Adj i j ↔
      B.Adj (b i) (b j) ∧ ∀ τ, F (b i) τ → F (b j) τ → K.Adj (c τ i) (c τ j)))
    (hext : ∀ (A A' : Set V) (p : G.induce A ≃g G.induce A'), ∃ (φ : B ≃g B) (ρ : Equiv.Perm ι),
      (∀ x τ, F (φ x) (ρ τ) ↔ F x τ) ∧ (∀ a : A, φ (b a) = b (p a)) ∧
      ∀ τ, ∃ σ : K ≃g K, ∀ a : A, F (b a) τ → σ (c τ a) = c (ρ τ) (p a)) :
    HasWitness k G (Nat.card (Blowup F κ)) := by
  let f : G ↪g blowup B F K :=
    { toFun := fun i => ⟨b i, fun τ => c τ.1 i⟩
      inj' := fun i j h => hb (congrArg Sigma.fst h)
      map_rel_iff' := by
        intro i j
        by_cases hij : i = j
        · subst hij
          simp
        · exact (hadj i j hij).symm }
  have := Fintype.ofFinite (Blowup F κ)
  rw [Nat.card_eq_fintype_card]
  refine HasWitness.of_isWitness f (cliqueFree_blowup hK hfit) fun A A' p => ?_
  obtain ⟨φ, ρ, h, hφ, hσ⟩ := hext A A' p
  choose σ hσ using hσ
  refine ⟨blowupIso φ ρ h σ, fun a => Blowup.ext' (hφ a) fun τ' hx hy => ?_⟩
  obtain ⟨τ, rfl⟩ := ρ.surjective τ'
  have hx' : F (b a) τ := (h _ _).1 hx
  exact (Blowup.perm_snd φ.toEquiv ρ h (fun τ => (σ τ).toEquiv) (f a) τ hx' hx).trans (hσ τ a hx')

/-! ### The number of vertices -/

/-- If every vertex of the base belongs to exactly `N` blocks, then the blowup has `|β| * |κ| ^ N`
vertices. -/
theorem card_blowup [Finite β] [Finite ι] [Finite κ] (h : ∀ x, Nat.card {τ : ι // F x τ} = N) :
    Nat.card (Blowup F κ) = Nat.card β * Nat.card κ ^ N := by
  have := Fintype.ofFinite β
  simp [Nat.card_sigma, Nat.card_fun, h]

end P0081
