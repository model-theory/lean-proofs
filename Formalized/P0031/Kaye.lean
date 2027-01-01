module

public import Formalized.P0031.Cuts

/-!
# P0031: closed normal subgroups

This file corresponds to Section 5 of the paper. Let `M` be a countable recursively saturated model
of Peano arithmetic, and let `b` be an element of `M`. The theorem of Kaye describes the closed
normal subgroups `K` of the stabilizer of `b` (`P0031.exists_isExpCut_mem_iff`): there is a cut `J`,
closed under exponentiation, such that `K` consists of all automorphisms that fix `b` and all
elements of `J`. The paper treats `b` as a constant of the language.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0031

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-! ### Greedy sequences -/

/-- The sequence `s` is chosen **greedily** up to the place `X`: for every `x < X` its entry at `x`
is the least `v` such that `R y (s y) v` is true for all `y < x`. -/
def IsGreedy (R : M → M → M → Prop) (s X : M) : Prop :=
  ∀ x < X, (∀ y < x, R y (znth s y) (znth s x)) ∧
    ∀ v < znth s x, ¬∀ y < x, R y (znth s y) v

/-- Two greedy sequences for the same relation agree. -/
theorem IsGreedy.unique {R : M → M → M → Prop} {s s' X X' : M} (h : IsGreedy R s X)
    (h' : IsGreedy R s' X') : ∀ x, x < X → x < X' → znth s x = znth s' x := by
  refine isInductiveFamily_definable.strong_induction (DefPred.predicate
    (P := fun w : Fin 5 → M ↦ w 0 < w 3 → w 0 < w 4 → znth (w 1) (w 0) = znth (w 2) (w 0))
      (by show_definable) ![s, s', X, X']) fun x ih hx hx' ↦ ?_
  have key {s s' X X' : M} (h : IsGreedy R s X) (h' : IsGreedy R s' X') (hx : x < X) (hx' : x < X')
      (ih : ∀ y < x, znth s y = znth s' y) : znth s x ≤ znth s' x := by
    refine not_lt.mp fun hlt ↦ (h x hx).2 _ hlt fun y hy ↦ ?_
    rw [ih y hy]
    exact (h' x hx').1 y hy
  exact (key h h' hx hx' fun y hy ↦ ih y hy (hy.trans hx) (hy.trans hx')).antisymm
    (key h' h hx' hx fun y hy ↦ (ih y hy (hy.trans hx) (hy.trans hx')).symm)

/-- An automorphism that respects the relation `R` maps greedy sequences to greedy sequences. -/
theorem IsGreedy.aut {R : M → M → M → Prop} {s x : M} (hs : IsGreedy R s x) {g : Equiv.Perm M}
    (hg : g ∈ aut M) (hR : ∀ y u v, R (g y) (g u) (g v) ↔ R y u v) :
    IsGreedy R (g s) (g x) := fun x' hx' ↦ by
  obtain ⟨x', rfl⟩ := g.surjective x'
  obtain ⟨h₁, h₂⟩ := hs x' ((aut_lt hg _ _).mp hx')
  have h₃ (v : M) : (∀ y < g x', R y (znth (g s) y) (g v)) ↔ ∀ y < x', R y (znth s y) v := by
    rw [← g.forall_congr_right]
    exact forall_congr' fun y ↦ by rw [aut_lt hg, ← aut_znth hg, hR]
  rw [← aut_znth hg, h₃]
  refine ⟨h₁, fun v hv ↦ ?_⟩
  obtain ⟨v, rfl⟩ := g.surjective v
  rw [h₃]
  exact h₂ v ((aut_lt hg _ _).mp hv)

/-- There is a greedy sequence, if some element `p` is always allowed as the next entry. -/
theorem exists_isGreedy {n : ℕ} {R : (Fin (n + 3) → M) → Prop} (hR : DefPred R) (w : Fin n → M)
    (X p : M) (hp : ∀ x ≤ X, ∀ s, IsGreedy (fun y u v ↦ R (y :> u :> v :> w)) s x →
      ∀ y < x, R (y :> znth s y :> p :> w)) :
    ∃ s, IsGreedy (fun y u v ↦ R (y :> u :> v :> w)) s X := by
  suffices h : ∀ x, x ≤ X → ∃ s, IsGreedy (fun y u v ↦ R (y :> u :> v :> w)) s x from h X le_rfl
  refine DefPred.ind (P := fun v : Fin (n + 2) → M ↦ v 0 ≤ v 1 →
    ∃ s, IsGreedy (fun y u z ↦ R (y :> u :> z :> fun i ↦ v i.succ.succ)) s (v 0))
      (by show_definable [IsGreedy, hR.comp]) (X :> w) (fun _ ↦ ⟨0, fun x hx ↦ by simp at hx⟩)
        fun x ih hx ↦ ?_
  replace hx : x + 1 ≤ X := hx
  obtain ⟨s, hs⟩ := ih ((lt_add_one x).le.trans hx)
  replace hs : IsGreedy (fun y u v ↦ R (y :> u :> v :> w)) s x := hs
  change ∃ s, IsGreedy (fun y u v ↦ R (y :> u :> v :> w)) s (x + 1)
  obtain ⟨v, hv, hmin⟩ := DefPred.exists_min (P := fun v : Fin (n + 3) → M ↦
      ∀ y < v 1, R (y :> znth (v 2) y :> v 0 :> fun i ↦ v i.succ.succ.succ))
    (by show_definable [hR.comp]) (x :> s :> w) ⟨p, hp x ((lt_add_one x).le.trans hx) s hs⟩
  -- the new sequence
  obtain ⟨s', -, -, hs'⟩ := exists_seq_forall (R := fun u : Fin 5 → M ↦
      (u 1 < u 2 ∧ u 0 = znth (u 3) (u 1)) ∨ (u 1 = u 2 ∧ u 0 = u 4)) (by show_definable)
    ![x, s, v] (x + 1) fun i hi ↦ by
      rcases (lt_succ_iff_le.mp hi).lt_or_eq with hi | rfl
      exacts [⟨znth s i, .inl ⟨hi, rfl⟩⟩, ⟨v, .inr ⟨rfl, rfl⟩⟩]
  replace hs' (i : M) (hi : i < x + 1) : (i < x ∧ znth s' i = znth s i) ∨
      (i = x ∧ znth s' i = v) := hs' i hi
  have h₁ (i : M) (hi : i < x) : znth s' i = znth s i :=
    (hs' i (hi.trans (lt_add_one x))).elim And.right fun h ↦ absurd h.1 hi.ne
  have h₂ : znth s' x = v :=
    (hs' x (lt_add_one x)).elim (fun h ↦ absurd h.1 (_root_.lt_irrefl x)) And.right
  have h₃ (i : M) (hi : i ≤ x) (z : M) : (∀ y < i, R (y :> znth s' y :> z :> w)) ↔
      ∀ y < i, R (y :> znth s y :> z :> w) :=
    forall₂_congr fun y hy ↦ by rw [h₁ y (hy.trans_le hi)]
  refine ⟨s', fun i hi ↦ ?_⟩
  simp only [h₃ i (lt_succ_iff_le.mp hi)]
  rcases (lt_succ_iff_le.mp hi).lt_or_eq with hi | rfl
  · rw [h₁ i hi]
    exact hs i hi
  · rw [h₂]
    exact ⟨hv, hmin⟩

/-! ### The relation `ρₙ` -/

/-- The relation `ρₙ(u, v)` of the paper, for `w = (u, v, b, p, q)`: there is a `z` such that, among
the formulas with the numbers `0, …, n`, the pair `(v, z)` satisfies the same formulas as `(p, q)`,
and `(u, v)` satisfies the same formulas as `(u, z)`. The element `b` is a parameter in all
formulas. -/
def Rho (n : ℕ) (w : Fin 5 → M) : Prop :=
  ∃ z, ∀ k ≤ n, (M ⊧/![⟪w 1, ⟪z, w 2⟫⟫] (nthFormula 1 k) ↔
      M ⊧/![⟪w 3, ⟪w 4, w 2⟫⟫] (nthFormula 1 k)) ∧
    (M ⊧/![⟪w 0, ⟪w 1, w 2⟫⟫] (nthFormula 1 k) ↔ M ⊧/![⟪w 0, ⟪z, w 2⟫⟫] (nthFormula 1 k))

/-- The relations `ρ₀, ρ₁, …` form a recursive list. -/
theorem recPred_rho : RecPred (Rho (M := M)) := by
  let A (k : ℕ) (w : Fin 6 → M) : Prop := (M ⊧/![⟪w 2, ⟪w 0, w 3⟫⟫] (nthFormula 1 k) ↔
      M ⊧/![⟪w 4, ⟪w 5, w 3⟫⟫] (nthFormula 1 k)) ∧
    (M ⊧/![⟪w 1, ⟪w 2, w 3⟫⟫] (nthFormula 1 k) ↔ M ⊧/![⟪w 1, ⟪w 0, w 3⟫⟫] (nthFormula 1 k))
  have hA : RecPred A := by show_definable
  exact (RecPred.ball hA).ex (P := fun n z (w : Fin 5 → M) ↦ ∀ k ≤ n, A k (z :> w))

@[definable_rule]
theorem defPred_rho (m : ℕ) {n : ℕ} {F : (Fin n → M) → Fin 5 → M}
    (hF : ∀ j, DefFun fun v ↦ F v j) : DefPred fun v ↦ Rho m (F v) :=
  (recPred_rho.defPred m).comp hF

@[definable_rule]
theorem recPred_rho_comp {n : ℕ} {F : ℕ → (Fin n → M) → Fin 5 → M}
    (hF : ∀ j, RecFun fun m v ↦ F m v j) : RecPred fun m v ↦ Rho m (F m v) :=
  recPred_rho.comp hF

theorem Rho.of_le {m n : ℕ} {w : Fin 5 → M} (h : Rho n w) (hmn : m ≤ n) : Rho m w :=
  h.imp fun _ hz k hk ↦ hz k (hk.trans hmn)

/-- The relation `ρₙ` depends on `p` and `q` only by the type of `(p, q, b)`. So it is invariant
under all automorphisms that fix `b`. -/
theorem rho_aut_iff {g : Equiv.Perm M} (hg : g ∈ aut M) {b : M} (hb : g b = b) (n : ℕ)
    (u v p q : M) : Rho n ![g u, g v, b, p, q] ↔ Rho n ![u, v, b, p, q] := by
  have h₁ := (recPred_rho.defPred n).aut hg ![u, v, b, p, q]
  rw [show g ∘ ![u, v, b, p, q] = ![g u, g v, b, g p, g q] from funext fun i ↦ by
    fin_cases i <;> simp [hb]] at h₁
  refine Iff.trans (exists_congr fun z ↦ forall₂_congr fun k _ ↦ ?_) h₁
  have h₂ := SameType.of_aut hg ⟪p, ⟪q, b⟫⟫ (nthFormula 1 k)
  rw [aut_pair hg, aut_pair hg, hb] at h₂
  exact and_congr_left' (iff_congr Iff.rfl h₂)

variable [Countable M] {b p q e : M}

/-- **Claim 5.2 of the paper.** Suppose that some element `k₀` of the normal subgroup `K` of the
stabilizer of `b` maps `v` to `u`, and that `ρₙ(u, v)` is true for all `n`. Then some element of `K`
maps `p` to `q`. -/
theorem exists_mem_apply_eq_of_rho (hM : RecursivelySaturated ℒₒᵣ M) {K : Subgroup (aut M)}
    (hn : ∀ g : aut M, (g : Equiv.Perm M) b = b → ∀ k ∈ K, g * k * g⁻¹ ∈ K) {u v : M}
    {k₀ : aut M} (hk₀ : k₀ ∈ K) (huv : (k₀ : Equiv.Perm M) v = u)
    (h : ∀ n, Rho n ![u, v, b, p, q]) : ∃ k ∈ K, (k : Equiv.Perm M) p = q := by
  obtain ⟨w, hw⟩ := exists_forall_of_recPred hM (P := fun k (w : Fin 6 → M) ↦
      (M ⊧/![⟪w 2, ⟪w 0, w 3⟫⟫] (nthFormula 1 k) ↔
        M ⊧/![⟪w 4, ⟪w 5, w 3⟫⟫] (nthFormula 1 k)) ∧
      (M ⊧/![⟪w 1, ⟪w 2, w 3⟫⟫] (nthFormula 1 k) ↔ M ⊧/![⟪w 1, ⟪w 0, w 3⟫⟫] (nthFormula 1 k)))
    (by show_definable) ![u, v, b, p, q] h
  have h₁ : SameType ⟪v, ⟪w, b⟫⟫ ⟪p, ⟪q, b⟫⟫ := fun φ ↦ by
    have := (hw (Encodable.encode φ)).1
    rwa [nthFormula_encode] at this
  have h₂ : SameType ⟪u, ⟪v, b⟫⟫ ⟪u, ⟪w, b⟫⟫ := fun φ ↦ by
    have := (hw (Encodable.encode φ)).2
    rwa [nthFormula_encode] at this
  obtain ⟨f', hf', hv', hw'⟩ := h₁.exists_aut_pair hM
  obtain ⟨f, hf, hu, hv⟩ := h₂.exists_aut_pair hM
  rw [aut_pair hf'] at hw'
  rw [aut_pair hf] at hv
  obtain ⟨hw', hb'⟩ := pair_ext_iff.mp hw'
  obtain ⟨hv, hb⟩ := pair_ext_iff.mp hv
  -- `v ↦ u ↦ w` under an element of `K`
  let F : aut M := ⟨f, hf⟩
  let F' : aut M := ⟨f', hf'⟩
  have h₃ : (F * k₀ * F⁻¹)⁻¹ * k₀ ∈ K := K.mul_mem (K.inv_mem (hn F hb k₀ hk₀)) hk₀
  refine ⟨_, hn F' hb' _ h₃, ?_⟩
  change f' ((f * (k₀ : Equiv.Perm M) * f⁻¹)⁻¹ ((k₀ : Equiv.Perm M) (f'⁻¹ p))) = q
  have h₄ : f'⁻¹ p = v := by rw [Equiv.Perm.inv_eq_iff_eq, hv']
  have h₅ : (f * (k₀ : Equiv.Perm M) * f⁻¹)⁻¹ u = w := by
    rw [Equiv.Perm.inv_eq_iff_eq, ← hv]
    simp [huv, hu]
  rw [h₄, huv, h₅, hw']

/-- **Claim 5.3 of the paper.** Let `(p, b)` and `(q, b)` satisfy the same formulas with parameters
up to `e`. Let `R` be a relation that all automorphisms fixing `b` respect, for example one of the
relations `ρₙ`, and let `s` be a greedy sequence for `R` that is defined at the place `y ≤ e`. Then
`ρₙ(s y, p)` is true for all `n`. -/
theorem rho_of_isGreedy (hM : RecursivelySaturated ℒₒᵣ M)
    (hpq : SameOver (Set.Iic e) ⟪p, b⟫ ⟪q, b⟫) {R : M → M → M → Prop}
    (hR : ∀ g ∈ aut M, g b = b → ∀ y u v, R (g y) (g u) (g v) ↔ R y u v) {s x y : M}
    (hs : IsGreedy R s x) (hy : y < x) (hye : y ≤ e) (n : ℕ) :
    Rho n ![znth s y, p, b, p, q] := by
  -- an automorphism that fixes `b` and `y` and maps `p` to `q`
  obtain ⟨g, hg, hgp, hgy⟩ := SameType.exists_aut_pair hM (a := ⟪p, b⟫) (b := y) (a' := ⟪q, b⟫)
    (b' := y) fun φ ↦ hpq.pred (P := fun v ↦ M ⊧/![⟪v 0, v 1⟫] φ) (by show_definable) hye
  rw [aut_pair hg] at hgp
  obtain ⟨hgp, hgb⟩ := pair_ext_iff.mp hgp
  -- it maps `s` to a greedy sequence for the same relation, and so it fixes the entry at `y`
  have h₂ : g (znth s y) = znth s y := by
    have h₃ := hs.unique (hs.aut hg (hR g hg hgb)) y hy (hgy ▸ (aut_lt hg y x).mpr hy)
    rw [aut_znth hg, hgy, h₃]
  refine ⟨q, fun k _ ↦ ⟨Iff.rfl, ?_⟩⟩
  have h₃ := SameType.of_aut hg ⟪znth s y, ⟪p, b⟫⟫ (nthFormula 1 k)
  rwa [aut_pair hg, aut_pair hg, h₂, hgp, hgb] at h₃

/-- **The first case** in the proof of Theorem 5.1 of the paper: the automorphism `g` fixes
arbitrarily small nonstandard elements. -/
theorem exists_mem_apply_eq_of_fixed (hM : RecursivelySaturated ℒₒᵣ M) {K : Subgroup (aut M)}
    (hb : ∀ k ∈ K, (k : Equiv.Perm M) b = b)
    (hn : ∀ g : aut M, (g : Equiv.Perm M) b = b → ∀ k ∈ K, g * k * g⁻¹ ∈ K)
    (hpq : SameOver (Set.Iic e) ⟪p, b⟫ ⟪q, b⟫) (he : IsNonstandardElement e) {g : aut M}
    (hg : g ∈ K) {r : M} (hr : r ≤ e) (hgr : (g : Equiv.Perm M) r < r)
    (hfix : ∀ ν, IsNonstandardElement ν →
      ∃ n ≤ ν, IsNonstandardElement n ∧ (g : Equiv.Perm M) n = n) :
    ∃ k ∈ K, (k : Equiv.Perm M) p = q := by
  have hinv (n : ℕ) (f : Equiv.Perm M) (hf : f ∈ aut M) (hfb : f b = b) (_ u v : M) :
      Rho n ![f u, f v, b, p, q] ↔ Rho n ![u, v, b, p, q] := rho_aut_iff hf hfb n u v p q
  -- the sequence `s` with the entries `lₙ(x)` for `x ≤ r`, for each `n`
  have hex (n : ℕ) : ∃ s, IsGreedy (fun _ u v ↦ Rho n ![u, v, b, p, q]) s (r + 1) :=
    exists_isGreedy (R := fun w : Fin 6 → M ↦ Rho n ![w 1, w 2, w 3, w 4, w 5])
      (by show_definable) ![b, p, q] (r + 1) p
      fun x hx s hs y hy ↦ rho_of_isGreedy hM hpq (hinv n) hs hy
        ((lt_succ_iff_le.mp (hy.trans_le hx)).trans hr) n
  -- all these sequences are entries of one sequence `d`
  obtain ⟨d, hd⟩ := exists_forall_of_recPred hM (P := fun n (w : Fin 5 → M) ↦
      IsGreedy (fun _ u v ↦ Rho n ![u, v, w 1, w 2, w 3]) (znth (w 0) n) (w 4 + 1))
    (by show_definable [IsGreedy]) ![b, p, q, r] fun m ↦ by
      choose s hs using hex
      obtain ⟨d, -, -, hd⟩ := exists_code_nat (M := M) (m + 1) s
      refine ⟨d, fun n hn ↦ ?_⟩
      have := hs n
      rw [← hd n (Nat.lt_succ_of_le hn)] at this
      exact this
  replace hd (n : ℕ) : IsGreedy (fun _ u v ↦ Rho n ![u, v, b, p, q]) (znth d n) (r + 1) := hd n
  have hgb := hb g hg
  set f : Equiv.Perm M := (g : Equiv.Perm M) with hf
  have hfa : f ∈ aut M := g.2
  have hdf (n x : M) : f (znth (znth d n) x) = znth (znth (f d) (f n)) (f x) := by
    rw [aut_znth hfa, aut_znth hfa]
  have hstd (n : ℕ) :
      Rho n ![znth (znth (f d) n) (f r), znth (znth d n) r, b, p, q] := by
    have h₁ := (hd n).aut hfa (hinv n f hfa hgb)
    rw [hfa.1, aut_one hfa, aut_znth hfa, aut_natCast hfa] at h₁
    rw [h₁.unique (hd n) (f r) (lt_add_one _) (hgr.trans (lt_add_one r))]
    exact (hd n r (lt_add_one r)).1 _ hgr
  obtain ⟨ν, -, hν, hψ⟩ := exists_nonstandard_forall hM (ψ := fun j (w : Fin 8 → M) ↦
      Rho j ![znth (znth (w 2) (w 0)) (w 4), znth (znth (w 1) (w 0)) (w 3), w 5, w 6, w 7])
    (by show_definable) ![d, f d, r, f r, b, p, q] he
      fun j m hjm ↦ (hstd m).of_le hjm
  obtain ⟨n, hnν, hn', hfn⟩ := hfix ν hν
  refine exists_mem_apply_eq_of_rho hM hn hg (v := znth (znth d n) r) rfl fun j ↦ ?_
  have h₁ : Rho j ![znth (znth (f d) n) (f r), znth (znth d n) r, b, p, q] :=
    hψ j n hnν (hn' j).le
  change Rho j ![f (znth (znth d n) r), znth (znth d n) r, b, p, q]
  rwa [hdf, hfn]

/-- **The second case** in the proof of Theorem 5.1 of the paper: the automorphism `g` moves all
nonstandard elements up to some nonstandard element `μ`. -/
theorem exists_mem_apply_eq_of_moved (hM : RecursivelySaturated ℒₒᵣ M) {K : Subgroup (aut M)}
    (hb : ∀ k ∈ K, (k : Equiv.Perm M) b = b)
    (hn : ∀ g : aut M, (g : Equiv.Perm M) b = b → ∀ k ∈ K, g * k * g⁻¹ ∈ K)
    (hpq : SameOver (Set.Iic e) ⟪p, b⟫ ⟪q, b⟫) (he : IsNonstandardElement e) {g : aut M}
    (hg : g ∈ K) {μ : M} (hμ : IsNonstandardElement μ)
    (hmove : ∀ n ≤ μ, IsNonstandardElement n → (g : Equiv.Perm M) n ≠ n) :
    ∃ k ∈ K, (k : Equiv.Perm M) p = q := by
  -- the relations `ρₘ` for `m < N` together; the number `m` is the place of the first element
  let R (N : ℕ) (y u v : M) : Prop := ∀ m : Fin N, y = ((m : ℕ) : M) → Rho m ![u, v, b, p, q]
  have hR (N : ℕ) (f : Equiv.Perm M) (hf : f ∈ aut M) (hfb : f b = b) (y u v : M) :
      R N (f y) (f u) (f v) ↔ R N y u v := forall_congr' fun m ↦ by
    have h₁ : f y = ((m : ℕ) : M) ↔ y = ((m : ℕ) : M) := by
      conv_lhs => rw [← aut_natCast hf (m : ℕ)]
      exact f.injective.eq_iff
    rw [h₁, rho_aut_iff hf hfb]
  have hex (N : ℕ) : ∃ s, IsGreedy (R N) s N :=
    exists_isGreedy (R := fun w : Fin 6 → M ↦ ∀ m : Fin N, w 0 = ((m : ℕ) : M) →
        Rho m ![w 1, w 2, w 3, w 4, w 5])
      (by show_definable) ![b, p, q] N p
      fun x hx s hs y hy m _ ↦ rho_of_isGreedy hM hpq (hR N) hs hy
        ((hy.trans_le hx).trans (he N)).le m
  -- all these conditions together, for one sequence `d`
  let Q (n : ℕ) (w : Fin 5 → M) : Prop := ∀ m < n, Rho m ![znth (w 1) m, w 0, w 2, w 3, w 4]
  have hQ : RecPred Q := recPred_ball_lt (P := fun m (w : Fin 5 → M) ↦
    Rho m ![znth (w 1) m, w 0, w 2, w 3, w 4]) (by show_definable)
  have hQR {n N : ℕ} (hnN : n ≤ N) (s z : M) :
      Q n ![z, s, b, p, q] ↔ ∀ y < (n : M), R N y (znth s y) z := by
    constructor
    · rintro h y hy m rfl
      exact h m (by exact_mod_cast hy)
    · exact fun h m hm ↦ h m (by exact_mod_cast hm) ⟨m, hm.trans_le hnN⟩ rfl
  obtain ⟨d, hd⟩ := exists_forall_of_recPred hM (P := fun n (w : Fin 4 → M) ↦
      Q n ![znth (w 0) n, w 0, w 1, w 2, w 3] ∧
        ∀ z < znth (w 0) n, ¬Q n ![z, w 0, w 1, w 2, w 3])
    (by show_definable [hQ.comp]) ![b, p, q] fun m ↦ by
      obtain ⟨s, hs⟩ := hex (m + 1)
      refine ⟨s, fun n hnm ↦ ?_⟩
      have hnm' : n < m + 1 := Nat.lt_succ_of_le hnm
      have h₁ := hs n (by exact_mod_cast hnm')
      simp only [← hQR hnm'.le] at h₁
      exact h₁
  replace hd (n : ℕ) : Q n ![znth d n, d, b, p, q] ∧ ∀ z < znth d n, ¬Q n ![z, d, b, p, q] := hd n
  have hdR (N : ℕ) : IsGreedy (R N) d N := fun x hx ↦ by
    obtain ⟨n, rfl⟩ := eq_nat_of_lt_nat hx
    simp only [← hQR (Nat.le_of_lt (by exact_mod_cast hx : n < N))]
    exact hd n
  have hgb := hb g hg
  set f : Equiv.Perm M := (g : Equiv.Perm M) with hf
  have hfa : f ∈ aut M := g.2
  have hstd (n : ℕ) : znth (f d) n = znth d n := by
    have h₁ := (hdR (n + 1)).aut hfa (hR (n + 1) f hfa hgb)
    rw [aut_natCast hfa] at h₁
    have h₂ : (n : M) < ((n + 1 : ℕ) : M) := by exact_mod_cast Nat.lt_succ_self n
    exact h₁.unique (hdR (n + 1)) n h₂ h₂
  obtain ⟨ν, hνμ, hν, hψ⟩ := exists_nonstandard_forall hM (ψ := fun j (w : Fin 6 → M) ↦
      znth (w 2) (w 0) = znth (w 1) (w 0) ∧ ∀ m < w 0, (j : M) ≤ m →
        Rho j ![znth (w 1) m, znth (w 1) (w 0), w 3, w 4, w 5])
    (by show_definable) ![d, f d, b, p, q] hμ fun j n _ ↦ by
      refine ⟨hstd n, fun m hm hjm ↦ ?_⟩
      obtain ⟨m, rfl⟩ := eq_nat_of_lt_nat hm
      replace hm : (m : M) < (n : M) := hm
      exact ((hd n).1 m (by exact_mod_cast hm)).of_le (by exact_mod_cast hjm)
  replace hψ (j : ℕ) (n : M) (hnν : n ≤ ν) (hjn : (j : M) ≤ n) : znth (f d) n = znth d n ∧
    ∀ m < n, (j : M) ≤ m → Rho j ![znth d m, znth d n, b, p, q] := hψ j n hnν hjn
  -- the elements `x` and `f x` are two different places up to `ν`
  obtain ⟨x, hx, hxν, hfxν⟩ : ∃ x, IsNonstandardElement x ∧ x ≤ ν ∧ f x ≤ ν := by
    rcases le_total (f ν) ν with h | h
    · exact ⟨ν, hν, le_rfl, h⟩
    · have h₁ : f (f⁻¹ ν) = ν := by simp
      refine ⟨f⁻¹ ν, fun n ↦ ?_, ?_, h₁.le⟩
      · rw [← aut_lt hfa, aut_natCast hfa, h₁]
        exact hν n
      · rwa [← aut_le hfa, h₁]
  have hfx (j : ℕ) : (j : M) < f x := by
    rw [← aut_natCast hfa j, aut_lt hfa]
    exact hx j
  have hfd : f (znth d x) = znth d (f x) := by
    rw [aut_znth hfa]
    exact (hψ 0 (f x) hfxν (hfx 0).le).1
  rcases lt_or_gt_of_ne (hmove x (hxν.trans hνμ) hx) with h | h
  · exact exists_mem_apply_eq_of_rho hM hn hg hfd
      fun j ↦ (hψ j x hxν (hx j).le).2 _ h (hfx j).le
  · refine exists_mem_apply_eq_of_rho hM hn (K.inv_mem hg) (v := znth d (f x)) (u := znth d x) ?_
      fun j ↦ (hψ j (f x) hfxν (hfx j).le).2 _ h (hx j).le
    change f⁻¹ (znth d (f x)) = znth d x
    rw [← hfd]
    simp

/-- **Theorem 5.1 of the paper** (Kaye). Let `K` be a closed normal subgroup of the stabilizer of
`b`. Then there is a cut `J`, closed under exponentiation, such that `K` is the group of all
automorphisms that fix `b` and all elements of `J`. The hypothesis `hc` says that `K` is closed in
the topology of pointwise convergence. (The paper also says that the automorphisms that fix `b` map
`J` to itself. This follows because `K` is normal; we do not need it.) -/
theorem exists_isExpCut_mem_iff (hM : RecursivelySaturated ℒₒᵣ M) (b : M) (K : Subgroup (aut M))
    (hb : ∀ k ∈ K, (k : Equiv.Perm M) b = b)
    (hn : ∀ g : aut M, (g : Equiv.Perm M) b = b → ∀ k ∈ K, g * k * g⁻¹ ∈ K)
    (hc : ∀ h : aut M, (∀ p, ∃ k ∈ K, (k : Equiv.Perm M) p = (h : Equiv.Perm M) p) → h ∈ K) :
    ∃ J, IsExpCut J ∧ ∀ h : aut M, h ∈ K ↔
      (h : Equiv.Perm M) b = b ∧ ∀ x ∈ J, (h : Equiv.Perm M) x = x := by
  -- the set of all `x` such that `K` fixes all elements up to `x`
  let J : Set M := {x | ∀ k ∈ K, ∀ y ≤ x, (k : Equiv.Perm M) y = y}
  have hJ : IsExpCut J :=
    { zero_mem := fun k _ y hy ↦ by
        rw [nonpos_iff_eq_zero.mp hy, aut_zero k.2]
      le_mem := fun hy hxy k hk z hz ↦ hy k hk z (hz.trans hxy)
      exp_mem := fun {x} hx k hk y hy ↦ aut_apply_of_lt_exp k.2 (e := x + 1)
        (fun z hz ↦ hx k hk z (lt_succ_iff_le.mp hz))
          (hy.trans_lt (exp_monotone.mpr (lt_add_one x))) }
  refine ⟨J, hJ, fun h ↦ ⟨fun hk ↦ ⟨hb h hk, fun x hx ↦ hx h hk x le_rfl⟩, fun ⟨hhb, hhJ⟩ ↦ ?_⟩⟩
  by_cases hJM : ∃ c, c ∉ J
  swap
  · -- if `J = M`, then `h = 1`
    have h₁ : h = 1 := Subtype.ext (Equiv.ext fun x ↦ hhJ x (not_not.mp fun hx ↦ hJM ⟨x, hx⟩))
    exact h₁ ▸ K.one_mem
  obtain ⟨c, hc'⟩ := hJM
  refine hc h fun p ↦ ?_
  obtain ⟨e, he, hpq⟩ := exists_sameOver_of_mem_stab hM hJ hc' (mem_stab_iff.mpr ⟨h.2, hhJ⟩) ⟪p, b⟫
  rw [aut_pair h.2, hhb] at hpq
  have hen := hJ.isNonstandardElement he
  obtain ⟨g, hg, r, hr, hgr⟩ : ∃ g ∈ K, ∃ r ≤ e, (g : Equiv.Perm M) r < r := by
    simp only [J, Set.mem_ofPred_eq, not_forall] at he
    obtain ⟨g, hg, r, hr, hgr⟩ := he
    rcases lt_or_gt_of_ne hgr with h₁ | h₁
    · exact ⟨g, hg, r, hr, h₁⟩
    · refine ⟨g⁻¹, K.inv_mem hg, r, hr, ?_⟩
      rw [← aut_lt g.2]
      change (g : Equiv.Perm M) ((g : Equiv.Perm M)⁻¹ r) < _
      simpa using h₁
  by_cases hfix : ∀ ν, IsNonstandardElement ν →
      ∃ n ≤ ν, IsNonstandardElement n ∧ (g : Equiv.Perm M) n = n
  · exact exists_mem_apply_eq_of_fixed hM hb hn hpq hen hg hr hgr hfix
  · push Not at hfix
    obtain ⟨μ, hμ, hmove⟩ := hfix
    exact exists_mem_apply_eq_of_moved hM hb hn hpq hen hg hμ hmove

end P0031
