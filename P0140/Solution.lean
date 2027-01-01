module

public import Formalized.P0140

/-!
# Randomly generically stable Keisler measures are generically stable

The theorem of `P0140.Challenge` with its proof. The definitions come from the files in
`Formalized.Common.ContinuousLogic` and from `Formalized.P0140.Defs`, and the proof from
`Formalized.P0140`. The comparison of the two files checks that the definitions there and those in
`P0140.Challenge` are the same.
-/

@[expose] public section

open FirstOrder Set Filter Topology MeasureTheory Cardinal

universe u v w w₁ w₂

open ContinuousLogic

namespace P0140

variable {L : Language.{u, v}} {U : Type w} [Structure L U] {x : Type} [Nonempty U]

theorem rgs_implies_fim [Finite x] {κ : Cardinal.{w}} {M : Set U} {μ : KeislerMeasure L U x}
    (hU : IsMonster L κ U) (hκ : ℵ₀ ≤ κ) (hM : #M < κ)
    (hμ : IsRandomlyGenericallyStable.{u, v, w, w₁, w₂} μ M) : μ.IsFim M :=
  isFim_of_isRandomlyGenericallyStable hU hκ hM hμ

end P0140
