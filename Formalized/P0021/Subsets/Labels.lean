module

public import Formalized.P0021.Burden

/-!
# Labels for the elements of a small ball

Let `K` be an algebraically closed valued field, and let `M` be a strongly minimal structure that is
a sort of `K`. This file has the interface between the two halves of the proof that `M` interprets
an infinite field: the structure `P0021.Labels`.

The elements of three small balls in the additive group of `K` have *labels* in `M`: there is a map
`lab : K → M`, definable in `K` and injective on these balls. The labels show two operations of `K`
in the structure `M`, up to a bounded finite number of possibilities:

* the addition: the label of `x + y` is algebraic in `M` over the labels of `x` and `y`, for all `x`
  in a ball around `ξ` and all `y` in a ball around `η`, by one relation `R` that is definable in
  `M`;
* the multiplication by scalars: for infinitely many `l : K`, the map `x ↦ l * x` is given near `0`,
  up to translations, by a relation `S c` between labels, which belongs to one family of relations
  that is definable in `M`.

In addition we need that `M` has dimension one as a subset of a power of `K`. We say this with the
burden: `M` has no pattern with two rows (`P0021.HasPattern`).

The labels are constructed from the plane curves of `M` that contain a fixed generic point `(p, q)`
(`P0021.BigPair.exists_labels`). Let `b = (b₁, b₂)` be the parameter of a generic curve through this
point. At an element of `M` that is infinitely near to `p` one can choose an affine coordinate for
the values of the curves such that the value of the curve with the parameter `b` is infinitely near
to an element `c` of `K` that is not algebraic over the coordinates of `p` and `q`
(`P0021.BigPair.Flag.Chart`). The label of an element `x` of `K` near `0` is the first entry of the
parameter near `b` that corresponds to `c + x` in the same way as `b` corresponds to `c`
(`P0021.BigPair.Flag.IsLabel`). It is enough to find the relations `R` and `S c` for one generic
point, because then they hold in a neighbourhood of this point.

The second half of the proof uses only this structure (`P0021.Labels.nonempty_interpRing`). It
constructs a strongly minimal group from the relation `R`, and then the field `K` itself as a field
of correspondences of this group, in which the relations `S c` give infinitely many elements.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u u' v' w'

namespace P0021

/-- **Labels** in the strongly minimal structure `M` for the elements of small balls in the additive
group of the valued field `K`. The addition of `K` and the multiplication by infinitely many scalars
are algebraic in `M` for the labels, by relations with bounded finite fibres. *Definable* means
definable with parameters. -/
structure Labels (K : Type u) [Field K] [ValuedField K] (L' : Language.{u', v'}) (M : Type w')
    [L'.Structure M] [PlotSpace valLang K M] where
  /-- The label of an element of `K`. It has a meaning only in the balls with radius `ρ` around `ξ`,
  `η` and `ξ + η`. -/
  lab : K → M
  definable_lab : Def[K] lab
  /-- The centre of the first ball. -/
  ξ : K
  /-- The centre of the second ball. -/
  η : K
  /-- The radius of the balls. -/
  ρ : Γ K
  ρ_ne_zero : ρ ≠ 0
  injOn_fst : InjOn lab {x | v (x - ξ) < ρ}
  injOn_snd : InjOn lab {x | v (x - η) < ρ}
  injOn_add : InjOn lab {x | v (x - (ξ + η)) < ρ}
  /-- A bound for the numbers of elements in the fibres of the relations. -/
  N : ℕ
  /-- The relation for the addition. It is definable in `M`. -/
  R : Set ((M × M) × M)
  definable_R : L'.IsDefinableSetOver (univ : Set M) R
  encard_fst_le : ∀ s t, {r | ((r, s), t) ∈ R}.encard ≤ N
  encard_snd_le : ∀ r t, {s | ((r, s), t) ∈ R}.encard ≤ N
  encard_add_le : ∀ r s, {t | ((r, s), t) ∈ R}.encard ≤ N
  /-- The labels of `x`, `y` and `x + y` are in the relation `R`. -/
  add_mem : ∀ x y, v (x - ξ) < ρ → v (y - η) < ρ → ((lab x, lab y), lab (x + y)) ∈ R
  /-- The number of the parameters in `M` of the relations for the multiplication. -/
  m : ℕ
  /-- The family of relations for the multiplication by scalars. It is definable in `M`. -/
  S : (Fin m → M) → Set (M × M)
  definable_S : L'.DefinableOver (univ : Set M) S
  encard_mul_le : ∀ c r, {s | (r, s) ∈ S c}.encard ≤ N
  /-- For infinitely many scalars `l` there are a member `S c` of the family and two points `ζ` and
  `θ` of the first ball such that the labels of `ζ + x` and `θ + l * x` are in the relation `S c`,
  for all `x` near `0`. -/
  infinite_mul : {l : K | ∃ (c : Fin m → M) (ζ θ : K) (δ : Γ K), v (ζ - ξ) < ρ ∧ v (θ - ξ) < ρ ∧
    δ ≠ 0 ∧ ∀ x, v x < δ → (lab (ζ + x), lab (θ + l * x)) ∈ S c}.Infinite
  /-- The structure `M` has dimension one in `K`. -/
  not_hasPattern : ¬ HasPattern K (univ : Set M) 2

end P0021
