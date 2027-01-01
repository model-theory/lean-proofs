module

public import Formalized.P0158.Dependence
public import Formalized.Common.GenericallyStable.Independent
public import Formalized.Common.MutualExtraction
public import Formalized.Common.CoheirCopy

/-!
# No indiscernible sequence of realizations with a fixed bound of independence

Let `p` be a partial type of dp-rank at most one in a theory without the independence property,
and let `P` be a global type that is generically stable over a model `M` and whose realizations
over `M` satisfy `p`. Then there is no sequence `u₀, u₁, …` that is indiscernible over `M`, whose
first `t ≥ 2` members are independent realizations of `P` over `M`, and whose next member does not
realize `P` over `M` and the first `t` members (`P0158.not_exists_line`).

This is the main step in the proof that a realization of `P` over `M` that does not realize `P`
over a larger model depends on a realization of `p` in the larger model.

The proof takes a second copy of the sequence in general position, makes the two sequences
mutually indiscernible, and finds a realization of `P` that is related to the first members of
the two tails. Then neither tail is indiscernible over this realization.
-/

@[expose] public section

universe u v

open Cardinal FirstOrder FirstOrder.Language

namespace P0158

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type (max u v)} [L.Structure 𝕄] [Nonempty 𝕄]
  [𝕄 ⊨ T] {κ : Cardinal.{max u v}} {l : ℕ} {p : Set (L.Formula (Fin l))}

/-- The indices of some members of two sequences and, if `W` holds, of one more tuple. -/
def pointSet (I K : Set ℕ) (W : Prop) : Set (ℕ ⊕ (ℕ ⊕ Unit)) :=
  {z | Sum.elim (fun i => i ∈ I) (Sum.elim (fun k => k ∈ K) fun _ => W) z}

theorem pointSet_subset {I I' K K' : Set ℕ} {W W' : Prop} (hI : I ⊆ I') (hK : K ⊆ K')
    (hW : W → W') : pointSet I K W ⊆ pointSet I' K' W' := by
  rintro (i | k | _) hz
  exacts [hI hz, hK hz, hW hz]

/-- Independent realizations of a generically stable type and a realization of a type of dp-rank
at most one: if the members with indices `i₁`, `i₂` and in `X` are independent and `c` realizes
`p`, then one of the two members realizes the type over `A`, the members in `X` and `c`. -/
theorem realizes_or_realizes_of_isIndepOn (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄)
    (h : T.DpRankLE p 1) {A : Set 𝕄} (hA : #A < κ) {P : L.GlobalType 𝕄 (Fin l)}
    (hP : P.IsGenericallyStableOver A)
    (hNIP : ∀ (γ : Type) [Finite γ] (θ : L.Formula (γ ⊕ Fin l)),
      ∃ n, ¬ θ.HasIndependencePropertyAt 𝕄 n)
    {ι : Type} [Countable ι] {pt : ι → Fin l → 𝕄} {X : Set ι} {i₁ i₂ : ι} (h₁₂ : i₁ ≠ i₂)
    (h₁ : i₁ ∉ X) (h₂ : i₂ ∉ X) (hind : P.IsIndepOn A pt (insert i₁ (insert i₂ X)))
    {c : Fin l → 𝕄} (hc : ∀ χ ∈ p, χ.Realize c) :
    P.Realizes (A ∪ entries pt X ∪ Set.range c) (pt i₁) ∨
      P.Realizes (A ∪ entries pt X ∪ Set.range c) (pt i₂) := by
  have hsub : entries pt X ⊆ Set.range fun z : ι × Fin l => pt z.1 z.2 :=
    (entries_mono (Set.subset_univ X)).trans (entries_univ pt).subset
  have hB : #(A ∪ entries pt X : Set 𝕄) < κ :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le hA
      (((Set.countable_range _).mono hsub).le_aleph0.trans_lt hκ))
  have hP' := hP.mono (Set.subset_union_left (s := A) (t := entries pt X))
  have ha : P.Realizes (A ∪ entries pt X) (pt i₁) :=
    hind.realizes_entries (Set.mem_insert _ _)
      (fun z hz => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz)) h₁
  have hb : P.Realizes (A ∪ entries pt X ∪ Set.range (pt i₁)) (pt i₂) := by
    refine (hind.realizes_entries (i := i₂) (X := insert i₁ X)
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) ?_ ?_).mono ?_
    · rintro z (rfl | hz)
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz)
    · rintro (h' | h')
      · exact h₁₂ h'.symm
      · exact h₂ h'
    · rw [entries_insert]
      rintro x ((hx | hx) | hx)
      · exact Or.inl hx
      · exact Or.inr (Or.inr hx)
      · exact Or.inr (Or.inl hx)
  exact realizes_or_realizes hκ h𝕄 h hc hB hP'.1.isInvariant hP' hNIP ha hb

omit [Nonempty 𝕄] in
/-- If the type of a sequence `v` over `M` and a sequence `u` is finitely satisfiable in `M`, and
any `t` members of each of the two sequences are independent realizations of a type that is
generically stable over `M`, then any `t` members of `v` together with any `t` members of `u` are
independent. -/
theorem isIndepOn_sumElim_of_finitelySatisfiable {M : Set 𝕄} {P : L.GlobalType 𝕄 (Fin l)}
    (hP : P.IsGenericallyStableOver M) {t : ℕ} {v u : ℕ → Fin l → 𝕄}
    (hv : ∀ K : Finset ℕ, K.card ≤ t → P.IsIndepOn M v ↑K)
    (hu : ∀ K : Finset ℕ, K.card ≤ t → P.IsIndepOn M u ↑K)
    (hfs : ∀ (δ : Type) (φ : L.Formula ((ℕ × Fin l) ⊕ δ)) (d : δ → 𝕄),
      (∀ i, d i ∈ M ∪ Set.range (Function.uncurry u)) →
      φ.Realize (Sum.elim (Function.uncurry v) d) →
        ∃ m' : ℕ × Fin l → 𝕄, (∀ i, m' i ∈ M) ∧ φ.Realize (Sum.elim m' d))
    (I K : Finset ℕ) (hI : I.card ≤ t) (hK : K.card ≤ t) :
    P.IsIndepOn M (Sum.elim v u) (Sum.inl '' (↑I : Set ℕ) ∪ Sum.inr '' (↑K : Set ℕ)) := by
  classical
  have key : ∀ K' : Finset ℕ, K' ⊆ K → P.IsIndepOn M (Sum.elim v u)
      (Sum.inl '' (↑I : Set ℕ) ∪ Sum.inr '' (↑K' : Set ℕ)) := by
    intro K'
    induction K' using Finset.induction_on with
    | empty =>
      intro _
      have h0 : P.IsIndepOn M (Sum.elim v u ∘ Sum.inl) (↑I : Set ℕ) := hv I hI
      refine h0.image.mono_set ?_
      rintro z (hz | ⟨k, hk, rfl⟩)
      · exact hz
      · simp at hk
    | insert k K' hk ih =>
      intro hsub
      have hS := ih ((Finset.subset_insert k K').trans hsub)
      have hcard : (insert k K').card ≤ t := (Finset.card_le_card hsub).trans hK
      have hb : P.Realizes (M ∪ entries u (↑K' : Set ℕ)) (u k) :=
        (hu (insert k K') hcard).realizes_entries
          (Finset.mem_coe.2 (Finset.mem_insert_self k K'))
          (Finset.coe_subset.2 (Finset.subset_insert k K')) (by simpa using hk)
      have hr := hP.1.realizes_union_of_finitelySatisfiable (C := entries u (↑K' : Set ℕ))
        (w := fun z : I × Fin l => v z.1 z.2) hb (fun δ _ φ d hd hφ => by
          have hd' : ∀ i, d i ∈ M ∪ Set.range (Function.uncurry u) := by
            intro i
            rcases hd i with (h1 | ⟨j, -, y, h1⟩) | ⟨y, h1⟩
            · exact Or.inl h1
            · exact Or.inr ⟨(j, y), h1⟩
            · exact Or.inr ⟨(k, y), h1⟩
          obtain ⟨m', hm', hφ'⟩ := hfs δ
            (φ.relabel (Sum.map (fun z : I × Fin l => ((z.1 : ℕ), z.2)) id)) d hd' (by
              rw [Formula.realize_relabel, Sum.elim_comp_map]
              exact hφ)
          refine ⟨fun z => m' ((z.1 : ℕ), z.2), fun z => hm' _, ?_⟩
          rw [Formula.realize_relabel, Sum.elim_comp_map] at hφ'
          exact hφ')
      refine (hS.insert_of_realizes hP (i := Sum.inr k) (hr.mono ?_) ?_).mono_set ?_
      · rintro x (hx | ⟨z, hz, y, rfl⟩)
        · exact Or.inl (Or.inl hx)
        · rcases hz with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
          · exact Or.inr ⟨(⟨i, hi⟩, y), rfl⟩
          · exact Or.inl (Or.inr ⟨j, hj, y, rfl⟩)
      · rintro (⟨i, -, hi⟩ | ⟨j, hj, hjk⟩)
        · cases hi
        · exact hk (Sum.inr.inj hjk ▸ hj)
      · rintro z (hz | ⟨j, hj, rfl⟩)
        · exact Or.inr (Or.inl hz)
        · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hj) with rfl | hj
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
  exact key K subset_rfl

/-- **No line.** Let `P` be generically stable over a model `M`, with realizations over `M` that
satisfy `p`. There is no sequence that is indiscernible over `M`, whose first `s + 2` members are
independent realizations of `P` over `M`, and whose next member does not realize `P` over `M` and
these members: here `ρ` is a formula of `P` with these members as parameters that the next member
does not satisfy. -/
theorem not_exists_line (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄) (h : T.DpRankLE p 1) {M : Set 𝕄}
    [IsModelSet L M] (hM : #M < κ) {P : L.GlobalType 𝕄 (Fin l)}
    (hP : P.IsGenericallyStableOver M)
    (hNIP : ∀ (γ : Type) [Finite γ] (θ : L.Formula (γ ⊕ Fin l)),
      ∃ n, ¬ θ.HasIndependencePropertyAt 𝕄 n)
    (hpP : ∀ c : Fin l → 𝕄, P.Realizes M c → ∀ χ ∈ p, χ.Realize c) {s : ℕ}
    {u : ℕ → Fin l → 𝕄} (hu : L.IsIndiscernibleSeq M u)
    (hind : P.IsIndepOn M u {i | i < s + 2}) {δ : Type} [Finite δ]
    (ρ : L.Formula (Fin l ⊕ (Fin (s + 2) × Fin l ⊕ δ))) {m : δ → 𝕄} (hm : ∀ i, m i ∈ M)
    (hρP : P.Contains ρ (Sum.elim (fun x : Fin (s + 2) × Fin l => u x.1 x.2) m))
    (hρ : ¬ ρ.Realize (Sum.elim (u (s + 2))
      (Sum.elim (fun x : Fin (s + 2) × Fin l => u x.1 x.2) m))) : False := by
  classical
  have hPinv := hP.1.isInvariant
  have huK : ∀ K : Finset ℕ, K.card ≤ s + 2 → P.IsIndepOn M u ↑K := fun K hK =>
    GlobalType.IsIndepOn.of_isIndiscernibleSeq hPinv hu hind hK
  -- the formula `ρ` for a tuple of `s + 3` members
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : L.Formula ((Fin (s + 3) × Fin l) ⊕ δ),
      ∀ (z : ℕ → Fin l → 𝕄) (g : Fin (s + 3) → ℕ),
        ρ'.Realize (Sum.elim (fun x : Fin (s + 3) × Fin l => z (g x.1) x.2) m) ↔
          ρ.Realize (Sum.elim (z (g (Fin.last (s + 2))))
            (Sum.elim (fun x : Fin (s + 2) × Fin l => z (g x.1.castSucc) x.2) m)) := by
    refine ⟨ρ.relabel (Sum.elim (fun k => .inl (Fin.last (s + 2), k))
      (Sum.elim (fun x => .inl (x.1.castSucc, x.2)) .inr)), fun z g => ?_⟩
    rw [Formula.realize_relabel]
    refine iff_of_eq (congrArg _ ?_)
    funext w
    rcases w with w | w | w <;> rfl
  have huρ : ∀ g : Fin (s + 3) → ℕ, StrictMono g →
      ¬ ρ'.Realize (Sum.elim (fun x : Fin (s + 3) × Fin l => u (g x.1) x.2) m) := by
    intro g hg hR
    have hst := hu.sameTypeOver (e := g) (e' := fun i : Fin (s + 3) => (i : ℕ))
      (γ := Fin l) fun j j' => by rw [hg.lt_iff_lt]; rfl
    have h1 := (hst.realize_iff ρ' m hm).1 hR
    rw [hρ' u fun i => (i : ℕ)] at h1
    exact hρ (by simpa using h1)
  -- a copy of the sequence whose type over `M` and the sequence is finitely satisfiable in `M`
  have hC : #(Set.range (Function.uncurry u)) < κ :=
    (Set.countable_range _).le_aleph0.trans_lt hκ
  obtain ⟨v', hv'u, hfs⟩ : ∃ w : ℕ × Fin l → 𝕄, L.SameTypeOver M (Function.uncurry u) w ∧
      ∀ (δ : Type) (φ : L.Formula ((ℕ × Fin l) ⊕ δ)) (d : δ → 𝕄),
        (∀ i, d i ∈ M ∪ Set.range (Function.uncurry u)) → φ.Realize (Sum.elim w d) →
          ∃ m' : ℕ × Fin l → 𝕄, (∀ i, m' i ∈ M) ∧ φ.Realize (Sum.elim m' d) :=
    h𝕄.exists_sameTypeOver_finitelySatisfiable hκ.le hM hC (lift_mk_lt_of_countable hκ)
      (Function.uncurry u)
  let v : ℕ → Fin l → 𝕄 := fun n k => v' (n, k)
  have hvu : L.SameTypeOver M (Function.uncurry u) (Function.uncurry v) := hv'u
  have hvK : ∀ K : Finset ℕ, K.card ≤ s + 2 → P.IsIndepOn M v ↑K := fun K hK =>
    (huK K hK).of_sameTypeOver hPinv hvu
  have hvρ : ∀ g : Fin (s + 3) → ℕ, StrictMono g →
      ¬ ρ'.Realize (Sum.elim (fun x : Fin (s + 3) × Fin l => v (g x.1) x.2) m) := by
    intro g hg hR
    refine huρ g hg ?_
    have := hvu.realize_iff
      (ρ'.relabel (Sum.map (fun x : Fin (s + 3) × Fin l => (g x.1, x.2)) id)) m hm
    rw [Formula.realize_relabel, Formula.realize_relabel, Sum.elim_comp_map,
      Sum.elim_comp_map] at this
    exact this.2 hR
  have hcross₀ := isIndepOn_sumElim_of_finitelySatisfiable hP hvK huK hfs
  -- the two sequences are made mutually indiscernible
  obtain ⟨a, b, ha_ind, hb_ind, hEM⟩ := h𝕄.exists_mutuallyIndiscernible hκ hM
    (lift_mk_lt_of_finite hκ.le) (lift_mk_lt_of_finite hκ.le) v u
  have hbρ : ∀ g : Fin (s + 3) → ℕ, StrictMono g →
      ¬ ρ'.Realize (Sum.elim (fun x : Fin (s + 3) × Fin l => b (g x.1) x.2) m) := by
    intro g hg
    have e1 : ∀ (A' : Fin 0 × Fin l → 𝕄) (B' : Fin (s + 3) × Fin l → 𝕄),
        Sum.elim (fun c : M => (c : 𝕄)) (Sum.elim A' B') ∘
          Sum.elim (fun x => .inr (.inr x)) (fun d => .inl ⟨m d, hm d⟩) = Sum.elim B' m := by
      intro A' B'
      funext z
      rcases z with z | z <;> rfl
    have := hEM 0 (s + 3) (ρ'.not.relabel (Sum.elim (fun x => .inr (.inr x))
      fun d => .inl ⟨m d, hm d⟩)) (fun f' g' _ hg' _ => by
        rw [Formula.realize_relabel, Formula.realize_not, e1]
        exact huρ g' hg') (fun i => i.elim0) g (fun i => i.elim0) hg
    rw [Formula.realize_relabel, Formula.realize_not, e1] at this
    exact this
  have haρ : ∀ g : Fin (s + 3) → ℕ, StrictMono g →
      ¬ ρ'.Realize (Sum.elim (fun x : Fin (s + 3) × Fin l => a (g x.1) x.2) m) := by
    intro g hg
    have e1 : ∀ (A' : Fin (s + 3) × Fin l → 𝕄) (B' : Fin 0 × Fin l → 𝕄),
        Sum.elim (fun c : M => (c : 𝕄)) (Sum.elim A' B') ∘
          Sum.elim (fun x => .inr (.inl x)) (fun d => .inl ⟨m d, hm d⟩) = Sum.elim A' m := by
      intro A' B'
      funext z
      rcases z with z | z <;> rfl
    have := hEM (s + 3) 0 (ρ'.not.relabel (Sum.elim (fun x => .inr (.inl x))
      fun d => .inl ⟨m d, hm d⟩)) (fun f' g' hf' _ _ => by
        rw [Formula.realize_relabel, Formula.realize_not, e1]
        exact hvρ f' hf') g (fun i => i.elim0) hg (fun i => i.elim0)
    rw [Formula.realize_relabel, Formula.realize_not, e1] at this
    exact this
  -- any `s + 2` members of the one and any `s + 2` members of the other one are independent
  have hcross : ∀ I K : Finset ℕ, I.card ≤ s + 2 → K.card ≤ s + 2 →
      P.IsIndepOn M (Sum.elim a b) (Sum.inl '' (↑I : Set ℕ) ∪ Sum.inr '' (↑K : Set ℕ)) := by
    intro I K hI hK
    obtain ⟨I', hII', hI'⟩ := Infinite.exists_superset_card_eq I (s + 2) hI
    obtain ⟨K', hKK', hK'⟩ := Infinite.exists_superset_card_eq K (s + 2) hK
    have hf : StrictMono (I'.orderEmbOfFin hI') := (I'.orderEmbOfFin hI').strictMono
    have hg : StrictMono (K'.orderEmbOfFin hK') := (K'.orderEmbOfFin hK').strictMono
    have hfam : ∀ f' g' : Fin (s + 2) → ℕ, StrictMono f' → StrictMono g' →
        P.IsIndepOn M (Sum.elim (v ∘ f') (u ∘ g')) Set.univ := by
      intro f' g' hf' hg'
      have h1 := hcross₀ (Finset.univ.image f') (Finset.univ.image g')
        (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp))
      have h2 : P.IsIndepOn M (Sum.elim v u ∘ Sum.map f' g') Set.univ := by
        refine GlobalType.IsIndepOn.comp (h1.mono_set ?_)
          (Sum.map_injective.2 ⟨hf'.injective, hg'.injective⟩).injOn
        rintro _ ⟨z, -, rfl⟩
        rcases z with z | z
        · exact Or.inl ⟨f' z, by simp, rfl⟩
        · exact Or.inr ⟨g' z, by simp, rfl⟩
      have e : Sum.elim v u ∘ Sum.map f' g' = Sum.elim (v ∘ f') (u ∘ g') := by
        funext z
        rcases z with z | z <;> rfl
      rwa [e] at h2
    have hf₀ : StrictMono fun i : Fin (s + 2) => (i : ℕ) := fun i j hij => hij
    have hg₀ : StrictMono fun i : Fin (s + 2) => s + 2 + (i : ℕ) := fun i j hij =>
      Nat.add_lt_add_left hij _
    have href := hfam _ _ hf₀ hg₀
    have hnew : L.SameTypeOver M
        (Function.uncurry (Sum.elim (v ∘ fun i : Fin (s + 2) => (i : ℕ))
          (u ∘ fun i : Fin (s + 2) => s + 2 + (i : ℕ))))
        (Function.uncurry (Sum.elim (a ∘ I'.orderEmbOfFin hI') (b ∘ K'.orderEmbOfFin hK'))) := by
      let σ : ((Fin (s + 2) ⊕ Fin (s + 2)) × Fin l) ⊕ M →
          M ⊕ (Fin (s + 2) × Fin l ⊕ Fin (s + 2) × Fin l) :=
        Sum.elim (fun z => Sum.elim (fun i => .inr (.inl (i, z.2)))
          (fun j => .inr (.inr (j, z.2))) z.1) .inl
      have hσ : ∀ (a₁ b₁ : ℕ → Fin l → 𝕄) (f₁ g₁ : Fin (s + 2) → ℕ),
          Sum.elim (fun c : M => (c : 𝕄)) (Sum.elim (fun x => a₁ (f₁ x.1) x.2)
            fun x => b₁ (g₁ x.1) x.2) ∘ σ =
          Sum.elim (Function.uncurry (Sum.elim (a₁ ∘ f₁) (b₁ ∘ g₁))) (↑) := by
        intro a₁ b₁ f₁ g₁
        funext z
        rcases z with ⟨i | j, k⟩ | c <;> rfl
      have himp : ∀ φ : L.Formula (((Fin (s + 2) ⊕ Fin (s + 2)) × Fin l) ⊕ M),
          φ.Realize (Sum.elim (Function.uncurry (Sum.elim (v ∘ fun i : Fin (s + 2) => (i : ℕ))
            (u ∘ fun i : Fin (s + 2) => s + 2 + (i : ℕ)))) (↑)) →
          φ.Realize (Sum.elim (Function.uncurry (Sum.elim (a ∘ I'.orderEmbOfFin hI')
            (b ∘ K'.orderEmbOfFin hK'))) (↑)) := by
        intro φ hφ
        have := hEM (s + 2) (s + 2) (φ.relabel σ) (fun f' g' hf' hg' _ => by
          rw [Formula.realize_relabel, hσ]
          exact ((GlobalType.IsIndepOn.sameTypeOver h𝕄 hκ hM hPinv href
            (hfam f' g' hf' hg')) φ).1 hφ) _ _ hf hg
        rwa [Formula.realize_relabel, hσ] at this
      refine fun φ => ⟨himp φ, fun hφ => ?_⟩
      by_contra hcon
      exact (Formula.realize_not.1 (himp φ.not (Formula.realize_not.2 hcon))) hφ
    have h3 := href.of_sameTypeOver hPinv hnew
    have h4 : P.IsIndepOn M
        (Sum.elim a b ∘ Sum.map (I'.orderEmbOfFin hI') (K'.orderEmbOfFin hK')) Set.univ := by
      have e : Sum.elim a b ∘ Sum.map (I'.orderEmbOfFin hI') (K'.orderEmbOfFin hK') =
          Sum.elim (a ∘ I'.orderEmbOfFin hI') (b ∘ K'.orderEmbOfFin hK') := by
        funext z
        rcases z with z | z <;> rfl
      rwa [e]
    refine h4.image.mono_set ?_
    rintro z (⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩)
    · have : i ∈ Set.range (I'.orderEmbOfFin hI') := by
        rw [Finset.range_orderEmbOfFin]
        exact hII' hi
      obtain ⟨j, rfl⟩ := this
      exact ⟨Sum.inl j, trivial, rfl⟩
    · have : k ∈ Set.range (K'.orderEmbOfFin hK') := by
        rw [Finset.range_orderEmbOfFin]
        exact hKK' hk
      obtain ⟨j, rfl⟩ := this
      exact ⟨Sum.inr j, trivial, rfl⟩
  have haK : ∀ K : Finset ℕ, K.card ≤ s + 2 → P.IsIndepOn M a ↑K := fun K hK =>
    GlobalType.IsIndepOn.comp (a := Sum.elim a b) (e := Sum.inl)
      ((hcross K ∅ hK (by simp)).mono_set Set.subset_union_left) Sum.inl_injective.injOn
  have hbK : ∀ K : Finset ℕ, K.card ≤ s + 2 → P.IsIndepOn M b ↑K := fun K hK =>
    GlobalType.IsIndepOn.comp (a := Sum.elim a b) (e := Sum.inr)
      ((hcross ∅ K (by simp) hK).mono_set Set.subset_union_right) Sum.inr_injective.injOn
  -- the new tuple `w`: it is to `a₀, …, a_{s-1}, a_{s+2}, b_{s+2}` as `b_{s+2}` is to
  -- `b₀, …, b_{s+1}`
  let eT : ℕ → ℕ ⊕ ℕ := fun i => if i < s then .inl i else if i = s then .inl (s + 2)
    else .inr (s + 2)
  have heT : Set.InjOn eT {i | i < s + 2} := by
    intro i hi j hj hij
    have hi' : i < s + 2 := hi
    have hj' : j < s + 2 := hj
    simp only [eT] at hij
    split_ifs at hij with h1 h2 h3 h4 h5 h6 h7 h8 <;>
      first | omega | (cases hij; omega)
  have hT : P.IsIndepOn M (Sum.elim a b ∘ eT) {i | i < s + 2} := by
    refine GlobalType.IsIndepOn.comp
      ((hcross (Finset.range s ∪ {s + 2}) {s + 2} ?_ ?_).mono_set ?_) heT
    · exact (Finset.card_union_le _ _).trans (by simp)
    · simp
    · rintro _ ⟨i, -, rfl⟩
      simp only [eT]
      split_ifs with h1 h2
      · exact Or.inl ⟨i, by simp [h1], rfl⟩
      · exact Or.inl ⟨s + 2, by simp, rfl⟩
      · exact Or.inr ⟨s + 2, by simp, rfl⟩
  have hB : P.IsIndepOn M b {i | i < s + 2} :=
    (hbK (Finset.range (s + 2)) (by simp)).mono_set fun i hi => by simpa using hi
  have hBT := GlobalType.IsIndepOn.sameTypeOver_of_lt h𝕄 hκ hM hPinv hB hT
  obtain ⟨w, hw⟩ := h𝕄.exists_sameType_sumElim hκ.le (ι := (Fin (s + 2) × Fin l) ⊕ M)
    (J := Fin l) (lift_mk_sum_lt hκ.le (lift_mk_lt_of_finite hκ.le) (lift_lt.2 hM))
    (lift_mk_lt_of_finite hκ.le) hBT (b (s + 2))
  -- all tuples in one family
  let pt : ℕ ⊕ (ℕ ⊕ Unit) → Fin l → 𝕄 := Sum.elim a (Sum.elim b fun _ => w)
  let emb : ℕ ⊕ ℕ → ℕ ⊕ (ℕ ⊕ Unit) := Sum.map id Sum.inl
  have hpt : pt ∘ emb = Sum.elim a b := by
    funext z
    rcases z with z | z <;> rfl
  have hcrossG : ∀ I K : Finset ℕ, I.card ≤ s + 2 → K.card ≤ s + 2 →
      P.IsIndepOn M pt (pointSet ↑I ↑K False) := by
    intro I K hI hK
    have h1 : P.IsIndepOn M (pt ∘ emb) (Sum.inl '' (↑I : Set ℕ) ∪ Sum.inr '' (↑K : Set ℕ)) := by
      rw [hpt]
      exact hcross I K hI hK
    refine h1.image.mono_set ?_
    rintro (i | k | _) hz
    · exact ⟨.inl i, Or.inl ⟨i, hz, rfl⟩, rfl⟩
    · exact ⟨.inr k, Or.inr ⟨k, hz, rfl⟩, rfl⟩
    · exact hz.elim
  -- the new tuple is independent from any `s + 1` of the others
  let eW : Fin (s + 3) → ℕ ⊕ (ℕ ⊕ Unit) := fun i =>
    if (i : ℕ) < s + 2 then emb (eT i) else .inr (.inr ())
  have hWst : L.SameTypeOver M (Function.uncurry (b ∘ fun i : Fin (s + 3) => (i : ℕ)))
      (Function.uncurry (pt ∘ eW)) := by
    let σ : (Fin (s + 3) × Fin l) ⊕ M → ((Fin (s + 2) × Fin l) ⊕ M) ⊕ Fin l :=
      Sum.elim (fun z => if h : (z.1 : ℕ) < s + 2 then .inl (.inl (⟨z.1, h⟩, z.2)) else .inr z.2)
        fun c => .inl (.inr c)
    have := SameType.comp hw σ
    have e1 : Sum.elim (Sum.elim (fun x : Fin (s + 2) × Fin l => b x.1 x.2)
        (fun c : M => (c : 𝕄))) (b (s + 2)) ∘ σ =
        Sum.elim (Function.uncurry (b ∘ fun i : Fin (s + 3) => (i : ℕ))) (↑) := by
      funext z
      rcases z with ⟨i, k⟩ | c
      · by_cases hi : (i : ℕ) < s + 2
        · simp [σ, hi]
        · have : (i : ℕ) = s + 2 := by omega
          simp [σ, this]
      · rfl
    have e2 : Sum.elim (Sum.elim (fun x : Fin (s + 2) × Fin l => (Sum.elim a b ∘ eT) x.1 x.2)
        (fun c : M => (c : 𝕄))) w ∘ σ = Sum.elim (Function.uncurry (pt ∘ eW)) (↑) := by
      funext z
      rcases z with ⟨i, k⟩ | c
      · by_cases hi : (i : ℕ) < s + 2
        · simp only [σ, hi, dite_true, Function.comp_apply, Sum.elim_inl, Function.uncurry,
            eW, ite_true]
          exact (congrFun (congrFun hpt (eT i)) k).symm
        · simp [σ, hi, eW, pt]
      · rfl
    rw [e1, e2] at this
    exact this
  have hbS : ∀ S : Finset (Fin (s + 3)), S.card ≤ s + 2 →
      P.IsIndepOn M (pt ∘ eW) ↑S := by
    intro S hS
    have h1 : P.IsIndepOn M (b ∘ fun i : Fin (s + 3) => (i : ℕ)) ↑S := by
      refine GlobalType.IsIndepOn.comp ((hbK (S.image Fin.val)
        (Finset.card_image_le.trans hS)).mono_set ?_) Fin.val_injective.injOn
      rintro _ ⟨i, hi, rfl⟩
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi)
    exact h1.of_sameTypeOver hPinv hWst
  -- `a₀, …, a_{s-1}, a_{s+2}, w`
  have hT0a : P.IsIndepOn M pt (pointSet {i | i < s ∨ i = s + 2} ∅ True) := by
    refine (hbS (Finset.univ.erase ⟨s + 1, by omega⟩) (by simp)).image.mono_set ?_
    rintro (i | k | _) hz
    · rcases (hz : i < s ∨ i = s + 2) with hi | rfl
      · exact ⟨⟨i, by omega⟩, by simp [Fin.ext_iff]; omega, by simp [eW, eT, emb, hi]; omega⟩
      · exact ⟨⟨s, by omega⟩, by simp [Fin.ext_iff], by simp [eW, eT, emb]⟩
    · exact (hz : k ∈ (∅ : Set ℕ)).elim
    · exact ⟨⟨s + 2, by omega⟩, by simp [Fin.ext_iff], by simp [eW]⟩
  -- `a₀, …, a_{s-1}, b_{s+2}, w`
  have hT0b : P.IsIndepOn M pt (pointSet {i | i < s} {s + 2} True) := by
    refine (hbS (Finset.univ.erase ⟨s, by omega⟩) (by simp)).image.mono_set ?_
    rintro (i | k | _) hz
    · have hi : i < s := hz
      exact ⟨⟨i, by omega⟩, by simp [Fin.ext_iff]; omega, by simp [eW, eT, emb, hi]; omega⟩
    · have hk : k = s + 2 := hz
      subst hk
      exact ⟨⟨s + 1, by omega⟩, by simp [Fin.ext_iff], by simp [eW, eT, emb]⟩
    · exact ⟨⟨s + 2, by omega⟩, by simp [Fin.ext_iff], by simp [eW]⟩
  -- `ρ` fails for the new tuple and for the members with index `s + 2`
  have hbρ' : ¬ ρ.Realize (Sum.elim (b (s + 2))
      (Sum.elim (fun x : Fin (s + 2) × Fin l => b x.1 x.2) m)) := by
    have := hbρ (fun i => (i : ℕ)) fun i j hij => hij
    rw [hρ' b] at this
    simpa using this
  have haρ' : ¬ ρ.Realize (Sum.elim (a (s + 2))
      (Sum.elim (fun x : Fin (s + 2) × Fin l => a x.1 x.2) m)) := by
    have := haρ (fun i => (i : ℕ)) fun i j hij => hij
    rw [hρ' a] at this
    simpa using this
  have hwρ : ¬ ρ.Realize (Sum.elim w
      (Sum.elim (fun x : Fin (s + 2) × Fin l => (Sum.elim a b ∘ eT) x.1 x.2) m)) := by
    intro hR
    refine hbρ' ?_
    have := hw (ρ.relabel (Sum.elim .inr
      (Sum.elim (fun x => .inl (.inl x)) fun d => .inl (.inr ⟨m d, hm d⟩))))
    rw [Formula.realize_relabel, Formula.realize_relabel] at this
    have e : ∀ (X : Fin (s + 2) × Fin l → 𝕄) (z : Fin l → 𝕄),
        Sum.elim (Sum.elim X (fun c : M => (c : 𝕄))) z ∘ Sum.elim .inr
          (Sum.elim (fun x => .inl (.inl x)) fun d => .inl (.inr ⟨m d, hm d⟩)) =
        Sum.elim z (Sum.elim X m) := by
      intro X z
      funext y
      rcases y with y | y | y <;> rfl
    rw [e, e] at this
    exact this.2 hR
  -- a tuple that realizes `P` over `M` and `s + 2` independent members satisfies `ρ`
  have R : ∀ e : ℕ → ℕ ⊕ (ℕ ⊕ Unit), Set.InjOn e {i | i < s + 2} →
      P.IsIndepOn M pt (e '' {i | i < s + 2}) → ∀ z : Fin l → 𝕄,
      P.Realizes (M ∪ entries pt (e '' {i | i < s + 2})) z →
      ρ.Realize (Sum.elim z (Sum.elim (fun x : Fin (s + 2) × Fin l => pt (e x.1) x.2) m)) := by
    intro e he hindE z hz
    have h1 : P.IsIndepOn M (pt ∘ e) {i | i < s + 2} := GlobalType.IsIndepOn.comp hindE he
    have h2 := GlobalType.IsIndepOn.sameTypeOver_of_lt h𝕄 hκ hM hPinv hind h1
    have h3 : P.Contains ρ (Sum.elim (fun x : Fin (s + 2) × Fin l => pt (e x.1) x.2) m) :=
      (hPinv.contains_iff ρ (h2.sumElim hm)).1 hρP
    refine (hz.realize_iff ρ _ ?_).1 h3
    rintro (x | d)
    · exact Or.inr ⟨e x.1, ⟨x.1, x.1.2, rfl⟩, x.2, rfl⟩
    · exact Or.inl (hm d)
  have hNX : ¬ P.Realizes (M ∪ entries pt (pointSet {i | i < s + 2} ∅ False)) (a (s + 2)) := by
    intro hz
    refine haρ' (R (fun i => .inl i) (fun i _ j _ hij => Sum.inl.inj hij) ?_ _ (hz.mono ?_))
    · refine (hcrossG (Finset.range (s + 2)) ∅ (by simp) (by simp)).mono_set ?_
      rintro _ ⟨i, hi, rfl⟩
      exact (by simpa using hi : i ∈ (↑(Finset.range (s + 2)) : Set ℕ))
    · refine Set.union_subset_union_right _ (entries_mono ?_)
      rintro _ ⟨i, hi, rfl⟩
      exact hi
  have hNY : ¬ P.Realizes (M ∪ entries pt (pointSet ∅ {k | k < s + 2} False)) (b (s + 2)) := by
    intro hz
    refine hbρ' (R (fun i => .inr (.inl i))
      (fun i _ j _ hij => Sum.inl.inj (Sum.inr.inj hij)) ?_ _ (hz.mono ?_))
    · refine (hcrossG ∅ (Finset.range (s + 2)) (by simp) (by simp)).mono_set ?_
      rintro _ ⟨i, hi, rfl⟩
      exact (by simpa using hi : i ∈ (↑(Finset.range (s + 2)) : Set ℕ))
    · refine Set.union_subset_union_right _ (entries_mono ?_)
      rintro _ ⟨i, hi, rfl⟩
      exact hi
  have hNW : ¬ P.Realizes
      (M ∪ entries pt (pointSet {i | i < s ∨ i = s + 2} {s + 2} False)) w := by
    intro hz
    have himg : (fun i => emb (eT i)) '' {i | i < s + 2} ⊆
        pointSet {i | i < s ∨ i = s + 2} {s + 2} False := by
      rintro _ ⟨i, -, rfl⟩
      simp only [eT]
      split_ifs with h1 h2
      · exact (Or.inl h1 : i < s ∨ i = s + 2)
      · exact (Or.inr rfl : s + 2 < s ∨ s + 2 = s + 2)
      · exact (rfl : s + 2 = s + 2)
    have hR := R (fun i => emb (eT i))
      ((Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩).comp_injOn heT)
      ((hcrossG (Finset.range s ∪ {s + 2}) {s + 2}
        ((Finset.card_union_le _ _).trans (by simp)) (by simp)).mono_set
        (himg.trans (pointSet_subset
          (fun i hi => by have hi' : i < s ∨ i = s + 2 := hi; simp; omega)
          (fun k hk => by have hk' : k = s + 2 := hk; simp [hk']) id))) w
      (hz.mono (Set.union_subset_union_right _ (entries_mono himg)))
    refine hwρ ?_
    have e : (fun x : Fin (s + 2) × Fin l => pt (emb (eT x.1)) x.2) =
        fun x => (Sum.elim a b ∘ eT) x.1 x.2 :=
      funext fun x => congrFun (congrFun hpt (eT x.1)) x.2
    rw [← e]
    exact hR
  have hwM : P.Realizes M w := hT0a.realizes (i := (Sum.inr (Sum.inr ()))) trivial
  have hwp : ∀ χ ∈ p, χ.Realize w := hpP w hwM
  have W1 : ∀ (X : Set (ℕ ⊕ (ℕ ⊕ Unit))) (i₁ i₂ : ℕ ⊕ (ℕ ⊕ Unit)) (c : Fin l → 𝕄), i₁ ≠ i₂ →
      i₁ ∉ X → i₂ ∉ X → P.IsIndepOn M pt (insert i₁ (insert i₂ X)) → P.Realizes M c →
      P.Realizes (M ∪ entries pt X ∪ Set.range c) (pt i₁) ∨
        P.Realizes (M ∪ entries pt X ∪ Set.range c) (pt i₂) :=
    fun X i₁ i₂ c h12 h1 h2 hI hc =>
      realizes_or_realizes_of_isIndepOn hκ h𝕄 h hM hP hNIP h12 h1 h2 hI (hpP c hc)
  have hsubI : ∀ {S X : Set (ℕ ⊕ (ℕ ⊕ Unit))} {j : ℕ ⊕ (ℕ ⊕ Unit)}, S ⊆ insert j X →
      M ∪ entries pt S ⊆ M ∪ entries pt X ∪ Set.range (pt j) := by
    intro S X j hS x hx
    rcases hx with hx | hx
    · exact Or.inl (Or.inl hx)
    · have := entries_mono hS hx
      rw [entries_insert] at this
      rcases this with h1 | h1
      · exact Or.inr h1
      · exact Or.inl (Or.inr h1)
  have INS : ∀ {S X : Set (ℕ ⊕ (ℕ ⊕ Unit))} {i j : ℕ ⊕ (ℕ ⊕ Unit)}, P.IsIndepOn M pt S →
      i ∉ S → S ⊆ insert j X → P.Realizes (M ∪ entries pt X ∪ Set.range (pt j)) (pt i) →
      P.IsIndepOn M pt (insert i S) :=
    fun hS hi hsub hr => hS.insert_of_realizes hP (hr.mono (hsubI hsub)) hi
  -- D1: `w` is independent from `a₀, …, a_{s-1}, a_s, a_{s+2}`
  have hD1 : P.IsIndepOn M pt (insert (Sum.inl s) (pointSet {i | i < s ∨ i = s + 2} ∅ True)) := by
    have hI : P.IsIndepOn M pt (insert (Sum.inr (Sum.inl (s + 2))) (insert (Sum.inl s)
        (pointSet {i | i < s ∨ i = s + 2} ∅ False))) := by
      refine (hcrossG (Finset.range (s + 1) ∪ {s + 2}) {s + 2}
        ((Finset.card_union_le _ _).trans (by simp)) (by simp)).mono_set ?_
      rintro z (rfl | rfl | hz)
      · exact (by simp : s + 2 ∈ (↑({s + 2} : Finset ℕ) : Set ℕ))
      · exact (by simp : s ∈ (↑(Finset.range (s + 1) ∪ {s + 2}) : Set ℕ))
      · exact pointSet_subset (fun i hi => by have hi' : i < s ∨ i = s + 2 := hi; simp; omega)
          (fun k hk => (hk : k ∈ (∅ : Set ℕ)).elim) id hz
    have hsub : pointSet {i | i < s ∨ i = s + 2} ∅ True ⊆
        insert (Sum.inr (Sum.inr ())) (pointSet {i | i < s ∨ i = s + 2} ∅ False) := by
      rintro (i | k | _) hz
      · exact Or.inr hz
      · exact (hz : k ∈ (∅ : Set ℕ)).elim
      · exact Or.inl rfl
    have hns : (Sum.inl s : ℕ ⊕ (ℕ ⊕ Unit)) ∉ pointSet {i | i < s ∨ i = s + 2} ∅ False :=
      fun hz => by have : s < s ∨ s = s + 2 := hz; omega
    rcases W1 _ _ _ w (by simp) (fun hz => (hz : s + 2 ∈ (∅ : Set ℕ)).elim) hns hI hwM
      with hr | hr
    · have h1 := INS hT0a (fun hz => (hz : s + 2 ∈ (∅ : Set ℕ)).elim) hsub hr
      refine (hNW (h1.realizes_entries (i := (Sum.inr (Sum.inr ()))) (Or.inr trivial) ?_
          (fun hz => hz))).elim
      rintro (i | k | _) hz
      · exact Or.inr hz
      · exact Or.inl (congrArg (fun k => Sum.inr (Sum.inl k)) (hz : k = s + 2))
      · exact hz.elim
    · exact INS hT0a (fun hz => by have : s < s ∨ s = s + 2 := hz; omega) hsub hr
  -- D2: `w` is independent from `a₀, …, a_{s+1}`
  have hE1 : P.IsIndepOn M pt (pointSet {i | i < s + 2} ∅ False) :=
    (hcrossG (Finset.range (s + 2)) ∅ (by simp) (by simp)).mono_set
      (pointSet_subset (fun i hi => by simpa using hi) (fun k hk => (hk : k ∈ (∅ : Set ℕ)).elim) id)
  have hD2 : P.IsIndepOn M pt (insert (Sum.inr (Sum.inr ()))
      (pointSet {i | i < s + 2} ∅ False)) := by
    have hI : P.IsIndepOn M pt (insert (Sum.inl (s + 2)) (insert (Sum.inr (Sum.inr ()))
        (pointSet {i | i < s + 1} ∅ False))) := by
      refine hD1.mono_set ?_
      rintro z (rfl | rfl | hz)
      · exact Or.inr (Or.inr rfl : s + 2 < s ∨ s + 2 = s + 2)
      · exact Or.inr trivial
      · rcases z with i | k | _
        · have hi : i < s + 1 := hz
          by_cases his : i = s
          · exact Or.inl (congrArg Sum.inl his)
          · exact Or.inr (Or.inl (by omega) : i < s ∨ i = s + 2)
        · exact (hz : k ∈ (∅ : Set ℕ)).elim
        · exact hz.elim
    have hsub : (pointSet {i | i < s + 2} ∅ False) ⊆
        insert (Sum.inl (s + 1)) (pointSet {i | i < s + 1} ∅ False) := by
      rintro (i | k | _) hz
      · have hi : i < s + 2 := hz
        by_cases his : i = s + 1
        · exact Or.inl (congrArg Sum.inl his)
        · exact Or.inr (show i < s + 1 by omega)
      · exact (hz : k ∈ (∅ : Set ℕ)).elim
      · exact hz.elim
    have haM : P.Realizes M (a (s + 1)) :=
      hE1.realizes (i := Sum.inl (s + 1)) (show s + 1 < s + 2 by omega)
    rcases W1 _ _ _ (a (s + 1)) (by simp) (fun hz => by have : s + 2 < s + 1 := hz; omega)
      (fun hz => hz) hI haM with hr | hr
    · exact (hNX (hr.mono (hsubI hsub))).elim
    · exact INS hE1 (fun hz => hz) hsub hr
  -- D2': `w` is independent from `a₀, …, a_{s-1}, b₀, …, b_{s+1}`
  have hCi : ∀ i, i ≤ s + 1 →
      P.IsIndepOn M pt (pointSet {j | j < s} {k | k < i ∨ k = s + 2} True) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact hT0b.mono_set (pointSet_subset (fun j hj => hj)
        (fun k hk => by have : k < 0 ∨ k = s + 2 := hk; exact (by omega : k = s + 2)) id)
    | succ i ih =>
      intro hi
      have hS := ih (by omega)
      have hI : P.IsIndepOn M pt (insert (Sum.inl (s + 2)) (insert (Sum.inr (Sum.inl i))
          (pointSet {j | j < s} {k | k < i ∨ k = s + 2} False))) := by
        refine (hcrossG (Finset.range s ∪ {s + 2}) (Finset.range (i + 1) ∪ {s + 2})
          ((Finset.card_union_le _ _).trans (by simp))
          ((Finset.card_union_le _ _).trans (by simp; omega))).mono_set ?_
        rintro z (rfl | rfl | hz)
        · exact (by simp : s + 2 ∈ (↑(Finset.range s ∪ {s + 2}) : Set ℕ))
        · exact (by simp : i ∈ (↑(Finset.range (i + 1) ∪ {s + 2}) : Set ℕ))
        · exact pointSet_subset (fun j hj => by have hj' : j < s := hj; simp; omega)
            (fun k hk => by have hk' : k < i ∨ k = s + 2 := hk; simp; omega) id hz
      have hsub : pointSet {j | j < s} {k | k < i ∨ k = s + 2} True ⊆
          insert (Sum.inr (Sum.inr ())) (pointSet {j | j < s} {k | k < i ∨ k = s + 2} False) := by
        rintro (j | k | _) hz
        · exact Or.inr hz
        · exact Or.inr hz
        · exact Or.inl rfl
      rcases W1 _ _ _ w (by simp) (fun hz => by have : s + 2 < s := hz; omega)
        (fun hz => by have : i < i ∨ i = s + 2 := hz; omega) hI hwM with hr | hr
      · have h1 := INS hS (fun hz => by have : s + 2 < s := hz; omega) hsub hr
        refine (hNW (h1.realizes_entries (i := (Sum.inr (Sum.inr ()))) (Or.inr trivial) ?_
            (fun hz => hz))).elim
        rintro (j | k | _) hz
        · rcases (hz : j < s ∨ j = s + 2) with hj | hj
          · exact Or.inr hj
          · exact Or.inl (congrArg Sum.inl hj)
        · exact Or.inr (Or.inr (hz : k = s + 2) : k < i ∨ k = s + 2)
        · exact hz.elim
      · refine (INS hS (fun hz => by have : i < i ∨ i = s + 2 := hz; omega) hsub hr).mono_set ?_
        rintro (j | k | _) hz
        · exact Or.inr hz
        · rcases (hz : k < i + 1 ∨ k = s + 2) with hk | hk
          · by_cases hki : k = i
            · exact Or.inl (congrArg (fun k => Sum.inr (Sum.inl k)) hki)
            · exact Or.inr (Or.inl (by omega) : k < i ∨ k = s + 2)
          · exact Or.inr (Or.inr hk : k < i ∨ k = s + 2)
        · exact Or.inr trivial
  have hE2 : P.IsIndepOn M pt (pointSet {j | j < s} {k | k < s + 2} False) :=
    (hcrossG (Finset.range s) (Finset.range (s + 2)) (by simp) (by simp)).mono_set
      (pointSet_subset (fun j hj => by simpa using hj) (fun k hk => by simpa using hk) id)
  have hD2' : P.IsIndepOn M pt (insert (Sum.inr (Sum.inr ()))
      (pointSet {j | j < s} {k | k < s + 2} False)) := by
    have hI : P.IsIndepOn M pt (insert (Sum.inr (Sum.inl (s + 2))) (insert (Sum.inr (Sum.inr ()))
        (pointSet {j | j < s} {k | k < s + 1} False))) := by
      refine (hCi (s + 1) le_rfl).mono_set ?_
      rintro z (rfl | rfl | hz)
      · exact (Or.inr rfl : s + 2 < s + 1 ∨ s + 2 = s + 2)
      · exact trivial
      · rcases z with j | k | _
        · exact hz
        · exact (Or.inl hz : k < s + 1 ∨ k = s + 2)
        · exact hz.elim
    have hsub : pointSet ∅ {k | k < s + 2} False ⊆
        insert (Sum.inr (Sum.inl (s + 1))) (pointSet {j | j < s} {k | k < s + 1} False) := by
      rintro (j | k | _) hz
      · exact (hz : j ∈ (∅ : Set ℕ)).elim
      · have hk : k < s + 2 := hz
        by_cases hks : k = s + 1
        · exact Or.inl (congrArg (fun k => Sum.inr (Sum.inl k)) hks)
        · exact Or.inr (show k < s + 1 by omega)
      · exact hz.elim
    have hsub' : (pointSet {j | j < s} {k | k < s + 2} False) ⊆
        insert (Sum.inr (Sum.inl (s + 1))) (pointSet {j | j < s} {k | k < s + 1} False) := by
      rintro (j | k | _) hz
      · exact Or.inr hz
      · have hk : k < s + 2 := hz
        by_cases hks : k = s + 1
        · exact Or.inl (congrArg (fun k => Sum.inr (Sum.inl k)) hks)
        · exact Or.inr (show k < s + 1 by omega)
      · exact hz.elim
    have hbM : P.Realizes M (b (s + 1)) :=
      hE2.realizes (i := Sum.inr (Sum.inl (s + 1))) (show s + 1 < s + 2 by omega)
    rcases W1 _ _ _ (b (s + 1)) (by simp) (fun hz => by have : s + 2 < s + 1 := hz; omega)
      (fun hz => hz) hI hbM with hr | hr
    · exact (hNY (hr.mono (hsubI hsub))).elim
    · exact INS hE2 (fun hz => hz) hsub' hr
  -- D3: `w` does not realize `P` over `a₀, …, a_{s-1}`, `b₀, …, b_{s+1}` and `a_{s+2}`
  have hD3 : ¬ P.Realizes (M ∪ entries pt (insert (Sum.inl (s + 2))
      (pointSet {j | j < s} {k | k < s + 2} False))) w := by
    intro hz
    have hS0 : P.IsIndepOn M pt (insert (Sum.inl (s + 2))
        (pointSet {j | j < s} {k | k < s + 2} False)) := by
      refine (hcrossG (Finset.range s ∪ {s + 2}) (Finset.range (s + 2))
        ((Finset.card_union_le _ _).trans (by simp)) (by simp)).mono_set ?_
      rintro z (rfl | hz)
      · exact (by simp : s + 2 ∈ (↑(Finset.range s ∪ {s + 2}) : Set ℕ))
      · exact pointSet_subset (fun j hj => by have hj' : j < s := hj; simp; omega)
          (fun k hk => by simpa using hk) id hz
    have hS' : P.IsIndepOn M pt (insert (Sum.inr (Sum.inr ())) (insert (Sum.inl (s + 2))
        (pointSet {j | j < s} {k | k < s + 2} False))) :=
      hS0.insert_of_realizes hP hz (by
        rintro (h' | h')
        · exact absurd h' (by simp)
        · exact h')
    have hI : P.IsIndepOn M pt (insert (Sum.inr (Sum.inl (s + 1))) (insert (Sum.inr (Sum.inr ()))
        (pointSet {j | j < s ∨ j = s + 2} {k | k < s + 1} False))) := by
      refine hS'.mono_set ?_
      rintro z (rfl | rfl | hz)
      · exact Or.inr (Or.inr (show s + 1 < s + 2 by omega))
      · exact Or.inl rfl
      · rcases z with j | k | _
        · rcases (hz : j < s ∨ j = s + 2) with hj | hj
          · exact Or.inr (Or.inr hj)
          · exact Or.inr (Or.inl (congrArg Sum.inl hj))
        · exact Or.inr (Or.inr (show k < s + 2 by have : k < s + 1 := hz; omega))
        · exact hz.elim
    have hbM : P.Realizes M (b (s + 2)) :=
      (hcrossG ∅ {s + 2} (by simp) (by simp)).realizes (i := Sum.inr (Sum.inl (s + 2)))
        (by simp : s + 2 ∈ (↑({s + 2} : Finset ℕ) : Set ℕ))
    rcases W1 _ _ _ (b (s + 2)) (by simp) (fun hz => by have : s + 1 < s + 1 := hz; omega)
      (fun hz => hz) hI hbM with hr | hr
    · have hY : P.IsIndepOn M pt (pointSet ∅ {k | k < s + 1 ∨ k = s + 2} False) :=
        (hcrossG ∅ (Finset.range (s + 1) ∪ {s + 2}) (by simp)
          ((Finset.card_union_le _ _).trans (by simp))).mono_set
          (pointSet_subset (fun j hj => (hj : j ∈ (∅ : Set ℕ)).elim)
            (fun k hk => by have hk' : k < s + 1 ∨ k = s + 2 := hk; simp; omega) id)
      have hsubY : pointSet ∅ {k | k < s + 1 ∨ k = s + 2} False ⊆
          insert (Sum.inr (Sum.inl (s + 2)))
            (pointSet {j | j < s ∨ j = s + 2} {k | k < s + 1} False) := by
        rintro (j | k | _) hz
        · exact (hz : j ∈ (∅ : Set ℕ)).elim
        · rcases (hz : k < s + 1 ∨ k = s + 2) with hk | hk
          · exact Or.inr hk
          · exact Or.inl (congrArg (fun k => Sum.inr (Sum.inl k)) hk)
        · exact hz.elim
      have h1 := INS hY (i := Sum.inr (Sum.inl (s + 1)))
        (fun hz => by have : s + 1 < s + 1 ∨ s + 1 = s + 2 := hz; omega) hsubY hr
      refine hNY (h1.realizes_entries (i := Sum.inr (Sum.inl (s + 2)))
        (Or.inr (Or.inr rfl : s + 2 < s + 1 ∨ s + 2 = s + 2)) ?_
        (fun hz => by have : s + 2 < s + 2 := hz; omega))
      rintro (j | k | _) hz
      · exact (hz : j ∈ (∅ : Set ℕ)).elim
      · have hk : k < s + 2 := hz
        by_cases hks : k = s + 1
        · exact Or.inl (congrArg (fun k => Sum.inr (Sum.inl k)) hks)
        · exact Or.inr (Or.inl (by omega) : k < s + 1 ∨ k = s + 2)
      · exact hz.elim
    · refine hNW (hr.mono (hsubI (j := Sum.inr (Sum.inl (s + 2))) ?_))
      rintro (j | k | _) hz
      · exact Or.inr hz
      · exact Or.inl (congrArg (fun k => Sum.inr (Sum.inl k)) (hz : k = s + 2))
      · exact hz.elim
  -- D4: `w` realizes `P` over the same set with `a_{s+2}` or with `a_{s+3}`
  have hD4 : P.Realizes (M ∪ entries pt (insert (Sum.inl (s + 2))
      (pointSet {j | j < s} {k | k < s + 2} False))) w ∨
      P.Realizes (M ∪ entries pt
          (insert (Sum.inl (s + 3)) (pointSet {j | j < s} {k | k < s + 2} False))) w := by
    have hI : P.IsIndepOn M pt (insert (Sum.inl (s + 2))
        (insert (Sum.inl (s + 3)) (pointSet {j | j < s} {k | k < s + 2} False))) := by
      refine (hcrossG (Finset.range s ∪ {s + 2, s + 3}) (Finset.range (s + 2))
        ((Finset.card_union_le _ _).trans (by simp)) (by simp)).mono_set ?_
      rintro z (rfl | rfl | hz)
      · exact (by simp : s + 2 ∈ (↑(Finset.range s ∪ {s + 2, s + 3}) : Set ℕ))
      · exact (by simp : s + 3 ∈ (↑(Finset.range s ∪ {s + 2, s + 3}) : Set ℕ))
      · exact pointSet_subset (fun j hj => by have hj' : j < s := hj; simp; omega)
          (fun k hk => by simpa using hk) id hz
    have key : ∀ i : ℕ, s + 2 ≤ i → P.Realizes (M ∪ entries pt
        (pointSet {j | j < s} {k | k < s + 2} False) ∪ Set.range w) (a i) →
        P.Realizes (M ∪ entries pt (insert (Sum.inl i)
            (pointSet {j | j < s} {k | k < s + 2} False))) w := by
      intro i hi hr
      have h1 := INS hD2' (i := Sum.inl i) (by
        rintro (h' | h')
        · exact absurd h' (by simp)
        · have : i < s := h'
          omega) subset_rfl hr
      refine h1.realizes_entries (i := (Sum.inr (Sum.inr ()))) (Or.inr (Or.inl rfl)) ?_ ?_
      · rintro z (rfl | hz)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hz)
      · rintro (h' | h')
        · exact absurd h' (by simp)
        · exact h'
    rcases W1 _ _ _ w (by simp) (fun hz => by have : s + 2 < s := hz; omega)
      (fun hz => by have : s + 3 < s := hz; omega) hI hwM with hr | hr
    · exact Or.inl (key (s + 2) le_rfl hr)
    · exact Or.inr (key (s + 3) (by omega) hr)
  -- D3': `w` does not realize `P` over `a₀, …, a_{s+1}` and `b_{s+2}`
  have hD3' : ¬ P.Realizes (M ∪ entries pt (insert (Sum.inr (Sum.inl (s + 2)))
      (pointSet {i | i < s + 2} ∅ False))) w := by
    intro hz
    have hS0 : P.IsIndepOn M pt (insert (Sum.inr (Sum.inl (s + 2)))
        (pointSet {i | i < s + 2} ∅ False)) := by
      refine (hcrossG (Finset.range (s + 2)) {s + 2} (by simp) (by simp)).mono_set ?_
      rintro z (rfl | hz)
      · exact (by simp : s + 2 ∈ (↑({s + 2} : Finset ℕ) : Set ℕ))
      · exact pointSet_subset (fun j hj => by simpa using hj)
          (fun k hk => (hk : k ∈ (∅ : Set ℕ)).elim) id hz
    have hS' : P.IsIndepOn M pt (insert (Sum.inr (Sum.inr ())) (insert (Sum.inr (Sum.inl (s + 2)))
        (pointSet {i | i < s + 2} ∅ False))) :=
      hS0.insert_of_realizes hP hz (by
        rintro (h' | h')
        · exact absurd h' (by simp)
        · exact h')
    have hI : P.IsIndepOn M pt (insert (Sum.inl (s + 1)) (insert (Sum.inr (Sum.inr ()))
        (pointSet {j | j < s + 1} {s + 2} False))) := by
      refine hS'.mono_set ?_
      rintro z (rfl | rfl | hz)
      · exact Or.inr (Or.inr (show s + 1 < s + 2 by omega))
      · exact Or.inl rfl
      · rcases z with j | k | _
        · exact Or.inr (Or.inr (show j < s + 2 by have : j < s + 1 := hz; omega))
        · exact Or.inr (Or.inl (congrArg (fun k => Sum.inr (Sum.inl k)) (hz : k = s + 2)))
        · exact hz.elim
    have haM : P.Realizes M (a (s + 2)) :=
      (hcrossG {s + 2} ∅ (by simp) (by simp)).realizes (i := Sum.inl (s + 2))
        (by simp : s + 2 ∈ (↑({s + 2} : Finset ℕ) : Set ℕ))
    rcases W1 _ _ _ (a (s + 2)) (by simp) (fun hz => by have : s + 1 < s + 1 := hz; omega)
      (fun hz => hz) hI haM with hr | hr
    · have hY : P.IsIndepOn M pt (pointSet {j | j < s + 1 ∨ j = s + 2} ∅ False) :=
        (hcrossG (Finset.range (s + 1) ∪ {s + 2}) ∅
          ((Finset.card_union_le _ _).trans (by simp)) (by simp)).mono_set
          (pointSet_subset (fun j hj => by have hj' : j < s + 1 ∨ j = s + 2 := hj; simp; omega)
            (fun k hk => (hk : k ∈ (∅ : Set ℕ)).elim) id)
      have hsubY : pointSet {j | j < s + 1 ∨ j = s + 2} ∅ False ⊆
          insert (Sum.inl (s + 2)) (pointSet {j | j < s + 1} {s + 2} False) := by
        rintro (j | k | _) hz
        · rcases (hz : j < s + 1 ∨ j = s + 2) with hj | hj
          · exact Or.inr hj
          · exact Or.inl (congrArg Sum.inl hj)
        · exact (hz : k ∈ (∅ : Set ℕ)).elim
        · exact hz.elim
      have h1 := INS hY (i := Sum.inl (s + 1))
        (fun hz => by have : s + 1 < s + 1 ∨ s + 1 = s + 2 := hz; omega) hsubY hr
      refine hNX (h1.realizes_entries (i := Sum.inl (s + 2))
        (Or.inr (Or.inr rfl : s + 2 < s + 1 ∨ s + 2 = s + 2)) ?_
        (fun hz => by have : s + 2 < s + 2 := hz; omega))
      rintro (j | k | _) hz
      · have hj : j < s + 2 := hz
        by_cases hjs : j = s + 1
        · exact Or.inl (congrArg Sum.inl hjs)
        · exact Or.inr (Or.inl (by omega) : j < s + 1 ∨ j = s + 2)
      · exact (hz : k ∈ (∅ : Set ℕ)).elim
      · exact hz.elim
    · refine hNW (hr.mono (hsubI (j := Sum.inl (s + 2)) ?_))
      rintro (j | k | _) hz
      · rcases (hz : j < s ∨ j = s + 2) with hj | hj
        · exact Or.inr (show j < s + 1 by omega)
        · exact Or.inl (congrArg Sum.inl hj)
      · exact Or.inr (hz : k = s + 2)
      · exact hz.elim
  -- D4': `w` realizes `P` over `a₀, …, a_{s+1}` with `b_{s+2}` or with `b_{s+3}`
  have hD4' : P.Realizes (M ∪ entries pt (insert (Sum.inr (Sum.inl (s + 2)))
      (pointSet {i | i < s + 2} ∅ False))) w ∨
      P.Realizes (M ∪ entries pt (insert (Sum.inr (Sum.inl (s + 3)))
          (pointSet {i | i < s + 2} ∅ False))) w := by
    have hI : P.IsIndepOn M pt (insert (Sum.inr (Sum.inl (s + 2)))
        (insert (Sum.inr (Sum.inl (s + 3))) (pointSet {i | i < s + 2} ∅ False))) := by
      refine (hcrossG (Finset.range (s + 2)) {s + 2, s + 3} (by simp)
        (by simp)).mono_set ?_
      rintro z (rfl | rfl | hz)
      · exact (by simp : s + 2 ∈ (↑({s + 2, s + 3} : Finset ℕ) : Set ℕ))
      · exact (by simp : s + 3 ∈ (↑({s + 2, s + 3} : Finset ℕ) : Set ℕ))
      · exact pointSet_subset (fun j hj => by simpa using hj)
          (fun k hk => (hk : k ∈ (∅ : Set ℕ)).elim) id hz
    have key : ∀ i : ℕ, P.Realizes (M ∪ entries pt (pointSet {i | i < s + 2} ∅ False)
        ∪ Set.range w) (b i) →
        P.Realizes (M ∪ entries pt (insert (Sum.inr (Sum.inl i))
            (pointSet {i | i < s + 2} ∅ False))) w := by
      intro i hr
      have h1 := INS hD2 (i := Sum.inr (Sum.inl i)) (by
        rintro (h' | h')
        · exact absurd h' (by simp)
        · exact (h' : i ∈ (∅ : Set ℕ)).elim) subset_rfl hr
      refine h1.realizes_entries (i := (Sum.inr (Sum.inr ()))) (Or.inr (Or.inl rfl)) ?_ ?_
      · rintro z (rfl | hz)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hz)
      · rintro (h' | h')
        · exact absurd h' (by simp)
        · exact h'
    rcases W1 _ _ _ w (by simp) (fun hz => (hz : s + 2 ∈ (∅ : Set ℕ)).elim)
      (fun hz => (hz : s + 3 ∈ (∅ : Set ℕ)).elim) hI hwM with hr | hr
    · exact Or.inl (key (s + 2) hr)
    · exact Or.inr (key (s + 3) hr)
  -- the two tails are mutually indiscernible over `M` and the first `s + 2` members
  have hsA : L.IsIndiscernibleSeq (M ∪ entries a (Set.Iio (s + 2)) ∪ entries b (Set.Iio (s + 2)) ∪
      Set.range (Function.uncurry fun i => b (s + 2 + i))) fun i => a (s + 2 + i) := by
    refine (ha_ind.tail (s + 2)).mono ?_
    rintro x (((hx | hx) | ⟨k, -, y, rfl⟩) | ⟨⟨i, y⟩, rfl⟩)
    · exact Or.inl (Or.inl hx)
    · exact Or.inr hx
    · exact Or.inl (Or.inr ⟨(k, y), rfl⟩)
    · exact Or.inl (Or.inr ⟨(s + 2 + i, y), rfl⟩)
  have hsB : L.IsIndiscernibleSeq (M ∪ entries a (Set.Iio (s + 2)) ∪ entries b (Set.Iio (s + 2)) ∪
      Set.range (Function.uncurry fun i => a (s + 2 + i))) fun i => b (s + 2 + i) := by
    refine (hb_ind.tail (s + 2)).mono ?_
    rintro x (((hx | ⟨k, -, y, rfl⟩) | hx) | ⟨⟨i, y⟩, rfl⟩)
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr ⟨(k, y), rfl⟩)
    · exact Or.inr hx
    · exact Or.inl (Or.inr ⟨(s + 2 + i, y), rfl⟩)
  have transfer : ∀ (X : Set (ℕ ⊕ (ℕ ⊕ Unit))) (c c' : Fin l → 𝕄),
      M ∪ entries pt X ⊆ M ∪ entries a (Set.Iio (s + 2)) ∪ entries b (Set.Iio (s + 2)) →
      L.SameTypeOver (M ∪ entries a (Set.Iio (s + 2)) ∪ entries b (Set.Iio (s + 2)) ∪ Set.range w)
        c c' →
      P.Realizes (M ∪ entries pt X ∪ Set.range c') w →
      P.Realizes (M ∪ entries pt X ∪ Set.range c) w := by
    intro X c c' hX hcc hz
    have h2 := (hcc.symm.sumElim (d := w) fun i => Or.inr ⟨i, rfl⟩).mono
      (hX.trans Set.subset_union_left)
    have h3 := SameType.comp h2 (Sum.map Sum.swap id)
    rw [Sum.elim_comp_map, Sum.elim_comp_map, Sum.elim_swap, Sum.elim_swap,
      Function.comp_id] at h3
    exact (hPinv.mono Set.subset_union_left).realizes_union_range_of_sameTypeOver h3 hz
  have hins : ∀ (X : Set (ℕ ⊕ (ℕ ⊕ Unit))) (j : ℕ ⊕ (ℕ ⊕ Unit)),
      M ∪ entries pt (insert j X) = M ∪ entries pt X ∪ Set.range (pt j) := by
    intro X j
    rw [entries_insert, Set.union_comm (Set.range (pt j)), Set.union_assoc]
  rcases sameTypeOver_or_of_indiscernible hκ h𝕄 h hwp (lift_mk_lt_of_finite hκ.le)
    (lift_mk_lt_of_finite hκ.le) hsA hsB with hx | hy
  · have hx' : L.SameTypeOver (M ∪ entries a (Set.Iio (s + 2)) ∪ entries b (Set.Iio (s + 2)) ∪
        Set.range w) (a (s + 2)) (a (s + 3)) := hx
    have hX : M ∪ entries pt (pointSet {j | j < s} {k | k < s + 2} False) ⊆
        M ∪ entries a (Set.Iio (s + 2)) ∪ entries b (Set.Iio (s + 2)) := by
      rintro x (hx'' | ⟨z, hz, y, rfl⟩)
      · exact Or.inl (Or.inl hx'')
      · rcases z with j | k | _
        · exact Or.inl (Or.inr ⟨j, (show j < s + 2 by have : j < s := hz; omega), y, rfl⟩)
        · exact Or.inr ⟨k, (hz : k < s + 2), y, rfl⟩
        · exact hz.elim
    rcases hD4 with h1 | h1
    · exact hD3 h1
    · rw [hins] at h1
      have := transfer _ _ _ hX hx' h1
      exact hD3 (this.mono (hins (pointSet {j | j < s} {k | k < s + 2} False)
        (Sum.inl (s + 2))).le)
  · have hy' : L.SameTypeOver (M ∪ entries a (Set.Iio (s + 2)) ∪ entries b (Set.Iio (s + 2)) ∪
        Set.range w) (b (s + 2)) (b (s + 3)) := hy
    have hX : M ∪ entries pt (pointSet {i | i < s + 2} ∅ False) ⊆
        M ∪ entries a (Set.Iio (s + 2)) ∪ entries b (Set.Iio (s + 2)) := by
      rintro x (hx'' | ⟨z, hz, y, rfl⟩)
      · exact Or.inl (Or.inl hx'')
      · rcases z with j | k | _
        · exact Or.inl (Or.inr ⟨j, (hz : j < s + 2), y, rfl⟩)
        · exact (hz : k ∈ (∅ : Set ℕ)).elim
        · exact hz.elim
    rcases hD4' with h1 | h1
    · exact hD3' h1
    · rw [hins] at h1
      have := transfer _ _ _ hX hy' h1
      exact hD3' (this.mono (hins (pointSet {i | i < s + 2} ∅ False)
        (Sum.inr (Sum.inl (s + 2)))).le)

end P0158
