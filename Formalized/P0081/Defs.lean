module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Order.Lattice.Nat

/-!
# P0081: EPPA witnesses for graphs and their sizes

* `P0081.IsWitness`: the graph `H`, into which `G` is embedded, is an EPPA witness for `G`: every
  isomorphism between two induced subgraphs of `G` extends to an automorphism of `H`.
* `P0081.HasWitness`: the graph `G` has an EPPA witness with `m` vertices that contains no complete
  graph on `k` vertices.
* `P0081.eppaNumber`: the least number of vertices of such a witness.
* `P0081.E`: the maximum of these numbers over all graphs with `n` vertices that contain no complete
  graph on `k` vertices.

The last two numbers are defined as an infimum and a supremum of sets of natural numbers. If the
graph has a witness at all, then the infimum is a minimum (`P0081.hasWitness_eppaNumber`). For
`k ≥ 2`, the supremum is a maximum (`P0081.isGreatest_E`).
-/

@[expose] public section

namespace P0081

variable {V V' W : Type*} {k m n N : ℕ}

/-- The graph `H`, into which the graph `G` is embedded by `f`, is an *EPPA witness* for `G`: every
isomorphism `p` between two induced subgraphs of `G` extends to an automorphism `θ` of `H`. -/
def IsWitness (G : SimpleGraph V) (H : SimpleGraph W) (f : G ↪g H) : Prop :=
  ∀ (A B : Set V) (p : G.induce A ≃g G.induce B), ∃ θ : H ≃g H, ∀ a : A, θ (f a) = f (p a)

/-- The graph `G` has an EPPA witness with `m` vertices that is `K_k`-free. -/
def HasWitness (k : ℕ) (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ (H : SimpleGraph (Fin m)) (f : G ↪g H), H.CliqueFree k ∧ IsWitness G H f

/-- The number `e_k(G)`: the least number of vertices of a `K_k`-free EPPA witness for `G`. -/
noncomputable def eppaNumber (k : ℕ) (G : SimpleGraph V) : ℕ := sInf {m | HasWitness k G m}

/-- The number `E_k(n)`: the maximum of `e_k(G)` over all `K_k`-free graphs `G` with `n` vertices.
-/
noncomputable def E (k n : ℕ) : ℕ :=
  sSup {m | ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ eppaNumber k G = m}

/-- An EPPA witness may have any finite set of vertices. -/
theorem HasWitness.of_isWitness [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    (hH : H.CliqueFree k) (h : IsWitness G H f) : HasWitness k G (Fintype.card W) := by
  let e : H ≃g H.map (Fintype.equivFin W).toEmbedding := SimpleGraph.Iso.map (Fintype.equivFin W) H
  refine ⟨_, e.toEmbedding.comp f, hH.comap ⟨e.symm.toCopy⟩, fun A B p => ?_⟩
  obtain ⟨θ, hθ⟩ := h A B p
  refine ⟨(e.symm.trans θ).trans e, fun a => ?_⟩
  change e (θ (e.symm (e (f a)))) = e (f (p a))
  rw [e.symm_apply_apply, hθ]

theorem eppaNumber_le {G : SimpleGraph V} (h : HasWitness k G m) : eppaNumber k G ≤ m :=
  Nat.sInf_le h

/-- If the graph `G` has a `K_k`-free EPPA witness at all, then it has one with `e_k(G)` vertices.
-/
theorem hasWitness_eppaNumber {G : SimpleGraph V} (h : ∃ m, HasWitness k G m) :
    HasWitness k G (eppaNumber k G) :=
  Nat.sInf_mem (s := {m | HasWitness k G m}) h

theorem bddAbove_eppaNumber (k n : ℕ) :
    BddAbove {m | ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ eppaNumber k G = m} :=
  ((Set.toFinite {G : SimpleGraph (Fin n) | G.CliqueFree k}).image (eppaNumber k)).bddAbove

theorem eppaNumber_le_E {G : SimpleGraph (Fin n)} (hG : G.CliqueFree k) : eppaNumber k G ≤ E k n :=
  le_csSup (bddAbove_eppaNumber k n) ⟨G, hG, rfl⟩

/-- There is a `K_k`-free graph `G` with `n` vertices such that `e_k(G) = E_k(n)`. Indeed, there are
only finitely many graphs with the set of vertices `Fin n`, and the edgeless graph is `K_k`-free. -/
theorem exists_eppaNumber_eq_E (hk : 2 ≤ k) (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ eppaNumber k G = E k n :=
  Nat.sSup_mem (s := {m | ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ eppaNumber k G = m})
    ⟨_, ⊥, SimpleGraph.cliqueFree_bot hk, rfl⟩ (bddAbove_eppaNumber k n)

/-- The number `E_k(n)` is a maximum: it is the greatest one of the numbers `e_k(G)` for the
`K_k`-free graphs `G` with `n` vertices. -/
theorem isGreatest_E (hk : 2 ≤ k) (n : ℕ) :
    IsGreatest {m | ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ eppaNumber k G = m} (E k n) :=
  ⟨exists_eppaNumber_eq_E hk n, fun _ ⟨_, hG, h⟩ => h ▸ eppaNumber_le_E hG⟩

theorem E_le (h : ∀ G : SimpleGraph (Fin n), G.CliqueFree k → ∃ m ≤ N, HasWitness k G m) :
    E k n ≤ N := by
  refine csSup_le' ?_
  rintro _ ⟨G, hG, rfl⟩
  obtain ⟨m, hm, hw⟩ := h G hG
  exact (eppaNumber_le hw).trans hm

end P0081
