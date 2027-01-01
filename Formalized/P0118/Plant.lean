module

public import Formalized.P0118.Stage

/-!
# P0118: centres of frequent types, and embeddings of words

* `P0118.exists_rare`: the points of a finite structure have finitely many types. They can be
  divided into rare types, which have altogether at most `N` points, and frequent types, each of
  which has as many points as we like, compared with the number of the points of rare types.
* `P0118.exists_centres`: for a finite family of frequent types there are points of these types that
  are far from each other and far from the points of rare types.
* `P0118.exists_colouring`: a colouring can be prescribed on the balls around these points.
* `P0118.exists_embedding`: if the colouring around the points is that of the pieces of a word, then
  the word can be embedded such that its pieces are the balls around the points.
-/

@[expose] public section

namespace P0118

universe u v w z

/-! ### Rare and frequent types -/

/-- Let `T` be a finite set of types and `g` a monotone function. There is a number `N` such that
for every finite structure with types in `T` for its points there is a set `F` of types, the
frequent ones, with the following properties. At most `N` points have a type outside `F`, and if
their number is `n`, then every type in `F` has at least `g n` points. The proof begins with all
types and takes away, one after the other, those which have too few points. -/
theorem exists_rare {T : Type v} [Finite T] {g : ℕ → ℕ} (hg : Monotone g) :
    ∃ N, ∀ (A : Type u) [Finite A] (ty : A → T), ∃ F : Set T,
      {x | ty x ∉ F}.ncard ≤ N ∧
        ∀ t ∈ F, g {x | ty x ∉ F}.ncard ≤ {x | ty x = t}.ncard := by
  classical
  have key : ∀ n K : ℕ, ∃ N, ∀ (A : Type u) [Finite A] (ty : A → T) (F : Finset T), F.card ≤ n →
      {x | ty x ∉ F}.ncard ≤ K → ∃ F' : Set T, {x | ty x ∉ F'}.ncard ≤ N ∧
        ∀ t ∈ F', g {x | ty x ∉ F'}.ncard ≤ {x | ty x = t}.ncard := by
    intro n
    induction n with
    | zero =>
      intro K
      refine ⟨K, fun A _ ty F hF hK => ⟨F, hK, fun t ht => ?_⟩⟩
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hF)] at ht
      exact absurd ht (by simp)
    | succ n ih =>
      intro K
      obtain ⟨N, hN⟩ := ih (K + g K)
      refine ⟨max K N, fun A _ ty F hF hK => ?_⟩
      by_cases hall : ∀ t ∈ F, g {x | ty x ∉ F}.ncard ≤ {x | ty x = t}.ncard
      · exact ⟨F, hK.trans (le_max_left _ _), hall⟩
      · push Not at hall
        obtain ⟨t, ht, hlt⟩ := hall
        obtain ⟨F', hF', h⟩ := hN A ty (F.erase t) (by rw [Finset.card_erase_of_mem ht]; omega) (by
          have hsub : {x | ty x ∉ F.erase t} ⊆ {x | ty x ∉ F} ∪ {x | ty x = t} := by
            intro x hx
            by_cases h : ty x = t
            · exact Or.inr h
            · exact Or.inl fun h' => hx (Finset.mem_erase.2 ⟨h, h'⟩)
          refine (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le _ _).trans ?_)
          exact Nat.add_le_add hK (hlt.le.trans (hg hK)))
        exact ⟨F', hF'.trans (le_max_right _ _), h⟩
  have := Fintype.ofFinite T
  obtain ⟨N, hN⟩ := key (Fintype.card T) 0
  refine ⟨N, fun A _ ty => hN A ty Finset.univ le_rfl ?_⟩
  simp

/-- Points of given types that are far from each other and from the set `F`. -/
theorem exists_centres {A : Type u} [Finite A] {G : SimpleGraph A} {d : ℕ}
    (hd : ∀ x, (G.neighborSet x).ncard ≤ d) {T : Type v} (ty : A → T) (F : Set A) (r : ℕ)
    {ι : Type w} [Finite ι] (t : ι → T)
    (ht : ∀ i, (F.ncard + Nat.card ι) * (d + 1) ^ r < {x | ty x = t i}.ncard) :
    ∃ x : ι → A, (∀ i, ty (x i) = t i) ∧ (∀ i, ∀ e ∈ F, ¬ Near G r e (x i)) ∧
      ∀ i j, Near G r (x i) (x j) → i = j := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ I : Finset ι, ∃ x : ι → A, (∀ i, ty (x i) = t i) ∧
      (∀ i ∈ I, ∀ e ∈ F, ¬ Near G r e (x i)) ∧ ∀ i ∈ I, ∀ j ∈ I, Near G r (x i) (x j) → i = j by
    obtain ⟨x, h1, h2, h3⟩ := h Finset.univ
    exact ⟨x, h1, fun i => h2 i (Finset.mem_univ i),
      fun i j => h3 i (Finset.mem_univ i) j (Finset.mem_univ j)⟩
  intro I
  induction I using Finset.induction_on with
  | empty =>
    have h0 : ∀ i, ∃ x, ty x = t i := fun i =>
      Set.nonempty_of_ncard_ne_zero (s := {x | ty x = t i})
        (Nat.ne_of_gt (Nat.zero_lt_of_lt (ht i)))
    choose x hx using h0
    exact ⟨x, hx, by simp, by simp⟩
  | insert i I hi ih =>
    obtain ⟨x, h1, h2, h3⟩ := ih
    have hcard : {y | ∃ e ∈ F ∪ x '' I, Near G r e y}.ncard ≤
        (F.ncard + Nat.card ι) * (d + 1) ^ r := by
      refine (ncard_near_le hd r _).trans (Nat.mul_le_mul_right _ ((Set.ncard_union_le _ _).trans
        (Nat.add_le_add_left ?_ _)))
      refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
      rw [Set.ncard_coe_finset, Nat.card_eq_fintype_card]
      exact Finset.card_le_univ I
    obtain ⟨y, hy, hyF⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (hcard.trans_lt (ht i))
    have hyF : ∀ e, e ∈ F ∨ (∃ j ∈ I, x j = e) → ¬ Near G r e y := fun e he h =>
      hyF ⟨e, he.imp id fun ⟨j, hj, hje⟩ => ⟨j, hj, hje⟩, h⟩
    have hne : ∀ j ∈ I, j ≠ i := fun j hj h => hi (h ▸ hj)
    refine ⟨Function.update x i y, fun j => ?_, fun j hj e he => ?_, fun j hj l hl h => ?_⟩
    · by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        exact hy
      · rw [Function.update_of_ne hj]
        exact h1 j
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [Function.update_self]
        exact hyF e (Or.inl he)
      · rw [Function.update_of_ne (hne j hj)]
        exact h2 j hj e he
    · rcases Finset.mem_insert.1 hj with rfl | hj' <;> rcases Finset.mem_insert.1 hl with rfl | hl'
      · rfl
      · rw [Function.update_self, Function.update_of_ne (hne l hl')] at h
        exact absurd h.symm (hyF _ (Or.inr ⟨l, hl', rfl⟩))
      · rw [Function.update_self, Function.update_of_ne (hne j hj')] at h
        exact absurd h (hyF _ (Or.inr ⟨j, hj', rfl⟩))
      · rw [Function.update_of_ne (hne j hj'), Function.update_of_ne (hne l hl')] at h
        exact h3 j hj' l hl' h

/-! ### Colourings that are prescribed around the centres -/

variable {σ : ℕ → Type w} {A : Type u} {a : Str σ A} {s D R : ℕ}

/-- Let `x i` be points that are far from each other, and for every `i` let `S i` be an isomorphism
of the ball of radius `r` around `x i` into a coloured structure. Then there is a colouring that
agrees on these balls with the given colourings. -/
theorem exists_colouring [Finite A] {d : ℕ} (hd : ∀ x, ((gaif a).neighborSet x).ncard ≤ d)
    (hs : (d + 1) ^ D < s) {ι : Type z} {A' : ι → Type v} {a' : ∀ i, Str σ (A' i)}
    {c' : ∀ i, A' i → Fin s} {x : ι → A} {S : ∀ i, Set (A × A' i)} {r : ℕ}
    (hS : ∀ i, Good D a (a' i) (S i))
    (hdom : ∀ i z, Near (gaif a) r (x i) z → ∃ z', (z, z') ∈ S i)
    (hsep : ∀ i j, Near (gaif a) (2 * r + D) (x i) (x j) → i = j)
    (hc' : ∀ i, Proper (gaif (a' i)) D (c' i) Set.univ) :
    ∃ c : A → Fin s, Proper (gaif a) D c Set.univ ∧
      ∀ i z z', Near (gaif a) r (x i) z → (z, z') ∈ S i → c z = c' i z' := by
  classical
  have h0 : 0 < s := Nat.zero_lt_of_lt hs
  let c₀ : A → Fin s := fun z =>
    if h : ∃ q, ∃ i z', Near (gaif a) r (x i) z ∧ (z, z') ∈ S i ∧ c' i z' = q then h.choose
    else ⟨0, h0⟩
  have hc₀ : ∀ i z z', Near (gaif a) r (x i) z → (z, z') ∈ S i → c₀ z = c' i z' := by
    intro i z z' hz hzz'
    have h : ∃ q, ∃ i z', Near (gaif a) r (x i) z ∧ (z, z') ∈ S i ∧ c' i z' = q :=
      ⟨_, i, z', hz, hzz', rfl⟩
    obtain ⟨j, w, hj, hw, hq⟩ := h.choose_spec
    obtain rfl : i = j := hsep i j (hz.trans (by omega) hj.symm)
    obtain rfl : z' = w := ((hS i).iso.eq_iff hzz' hw).1 rfl
    rw [hq]
    exact dite_eq_left h
  have hprop : Proper (gaif a) D c₀ {z | ∃ i, Near (gaif a) r (x i) z} := by
    rintro z ⟨i, hi⟩ w ⟨j, hj⟩ hzw hcol
    obtain rfl : i = j := hsep i j ((hi.trans le_rfl hzw).trans (by omega) hj.symm)
    obtain ⟨z', hz'⟩ := hdom i z hi
    obtain ⟨w', hw'⟩ := hdom i w hj
    rw [hc₀ i z z' hi hz', hc₀ i w w' hj hw'] at hcol
    exact ((hS i).iso.eq_iff hz' hw').2
      (hc' i z' trivial w' trivial (((hS i).near_iff le_rfl hz' hw').1 hzw) hcol)
  obtain ⟨c, hc, hcX⟩ := hprop.exists_extend hd hs
  exact ⟨c, hc, fun i z z' hz hzz' => (hcX z ⟨i, hz⟩).trans (hc₀ i z z' hz hzz')⟩

/-- Corresponding points have the same label if the colours of corresponding points near them are
equal. -/
theorem Good.lab_eq {B : Type v} {b : Str σ B} {S : Set (A × B)} (hS : Good D a b S) (hR : R ≤ D)
    {c : A → Fin s} {c' : B → Fin s} {x : A} {y : B} (hxy : (x, y) ∈ S)
    (hdom : ∀ x', Near (gaif a) R x x' → ∃ y', (x', y') ∈ S)
    (hc : ∀ x' y', Near (gaif a) R x x' → (x', y') ∈ S → c x' = c' y') :
    lab (gaif a) R c x = lab (gaif b) R c' y := by
  refine lab_congr fun r hr q => ⟨?_, ?_⟩
  · rintro ⟨x', hx', hq⟩
    obtain ⟨y', hy'⟩ := hdom x' (hx'.mono hr)
    exact ⟨y', (hS.near_iff (hr.trans hR) hxy hy').1 hx',
      (hc x' y' (hx'.mono hr) hy').symm.trans hq⟩
  · rintro ⟨y', hy', hq⟩
    obtain ⟨x', hx'⟩ := hS.back (hr.trans hR) hxy (fun x' h => hdom x' (h.mono hr)) y' hy'
    have h := (hS.near_iff (hr.trans hR) hxy hx').2 hy'
    exact ⟨x', h, (hc x' y' (h.mono hr) hx').trans hq⟩

/-- Let the pieces of `X` be isomorphic to pieces in coloured structures, and let `S i` be
isomorphisms of balls around points `x i` of `a` with balls around the centres of these pieces, such
that the colours agree. Then `X` can be embedded into `a` (without regard to the order) such that
the pieces are mapped onto the balls around the points `x i`. -/
theorem exists_embedding {X : OStr.{u} σ (Fin s → Fin (R + 2))} {I : Type z} {π : X.V → I}
    (hπ : ∀ (n : ℕ) (r : σ (n + 1)) (t : Fin (n + 1) → X.V), X.str _ r t →
      ∀ i j, π (t i) = π (t j))
    {A' : I → Type u} {a' : ∀ i, Str σ (A' i)} {c' : ∀ i, A' i → Fin s} {x' : ∀ i, A' i}
    {T : ∀ i, Set (X.V × A' i)}
    (hT : ∀ i, IsPiece D R X {v | π v = i} (a' i) (c' i) (x' i) (T i))
    {x : I → A} {S : ∀ i, Set (A × A' i)} (hS : ∀ i, Good D a (a' i) (S i)) (hD : 2 * R + 1 ≤ D)
    (hx : ∀ i, (x i, x' i) ∈ S i)
    (hdom : ∀ i z, Near (gaif a) (2 * R) (x i) z → ∃ z', (z, z') ∈ S i)
    (hsep : ∀ i j, Near (gaif a) (2 * R + 1) (x i) (x j) → i = j) {c : A → Fin s}
    (hc : ∀ i z z', Near (gaif a) (2 * R) (x i) z → (z, z') ∈ S i → c z = c' i z') :
    ∃ f : X.V → A, Function.Injective f ∧ (∀ v, X.lab v = lab (gaif a) R c (f v)) ∧
      (∀ (n : ℕ) (r : σ (n + 1)) t, X.str _ r t ↔ a _ r (f ∘ t)) ∧
      Set.range f = {z | ∃ i, Near (gaif a) R (x i) z} := by
  -- the relation which will be the graph of the embedding
  let E : X.V → A → Prop := fun v z =>
    ∃ i z', (v, z') ∈ T i ∧ (z, z') ∈ S i ∧ Near (gaif a) R (x i) z
  have hE : ∀ {v z}, E v z →
      ∃ z', (v, z') ∈ T (π v) ∧ (z, z') ∈ S (π v) ∧ Near (gaif a) R (x (π v)) z := by
    rintro v z ⟨i, z', h1, h2, h3⟩
    obtain rfl : π v = i := ((hT i).mem h1).1
    exact ⟨z', h1, h2, h3⟩
  have hleft : ∀ v, ∃ z, E v z := by
    intro v
    obtain ⟨z', hz'⟩ := (hT (π v)).left v rfl
    have hn := ((hT (π v)).mem hz').2
    obtain ⟨z, hz⟩ := (hS (π v)).back (by omega) (hx (π v))
      (fun w hw => hdom _ w (hw.mono (by omega))) z' hn
    exact ⟨z, _, z', hz', hz, ((hS (π v)).near_iff (by omega) (hx (π v)) hz).2 hn⟩
  choose f hf using hleft
  have hsep' : ∀ {v v'}, Near (gaif a) 1 (f v) (f v') → π v = π v' := by
    intro v v' h
    obtain ⟨-, -, -, h1⟩ := hE (hf v)
    obtain ⟨-, -, -, h2⟩ := hE (hf v')
    exact hsep _ _ ((h1.trans (t := R + 1) le_rfl h).trans (by omega) h2.symm)
  have heq : ∀ {v z v' z'}, E v z → E v' z' → (v = v' ↔ z = z') := by
    rintro v z v' z' ⟨i, w, h1, h2, h3⟩ ⟨i', w', h1', h2', h3'⟩
    constructor
    · rintro rfl
      obtain rfl : i = i' := ((hT i).mem h1).1.symm.trans ((hT i').mem h1').1
      exact ((hS i).iso.eq_iff h2 h2').2 (((hT i).iso.eq_iff h1 h1').1 rfl)
    · rintro rfl
      obtain rfl : i = i' := hsep _ _ (h3.trans (by omega) h3'.symm)
      exact ((hT i).iso.eq_iff h1 h1').2 (((hS i).iso.eq_iff h2 h2').1 rfl)
  have hrel : ∀ (n : ℕ) (r : σ (n + 1)) t, (∀ j, π (t j) = π (t 0)) →
      (X.str _ r t ↔ a _ r (f ∘ t)) := by
    intro n r t ht
    have h : ∀ j, ∃ z', (t j, z') ∈ T (π (t 0)) ∧ (f (t j), z') ∈ S (π (t 0)) := fun j => by
      have h0 := hE (hf (t j))
      rw [ht j] at h0
      exact h0.imp fun _ h => ⟨h.1, h.2.1⟩
    choose w h1 h2 using h
    exact ((hT _).iso.rel_iff r h1).trans ((hS _).iso.rel_iff r h2).symm
  refine ⟨f, fun v v' h => (heq (hf v) (hf v')).2 h, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨z, h1, h2, h3⟩ := hE (hf v)
    refine ((hT _).lab_eq h1).trans ((hS _).lab_eq (by omega) h2 (fun w hw => ?_)
      fun w w' hw hww' => ?_).symm
    · exact hdom _ w (h3.trans (by omega) hw)
    · exact hc _ w w' (h3.trans (by omega) hw) hww'
  · intro n r t
    constructor
    · intro h
      exact (hrel n r t fun j => hπ n r t h j 0).1 h
    · intro h
      exact (hrel n r t fun j => hsep' (near_of_rel (t := f ∘ t) h j 0)).2 h
  · refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      obtain ⟨-, -, -, h⟩ := hE (hf v)
      exact ⟨_, h⟩
    · rintro z ⟨i, hz⟩
      obtain ⟨z', hz'⟩ := hdom i z (hz.mono (by omega))
      obtain ⟨v, hv⟩ := (hT i).right z' (((hS i).near_iff (by omega) (hx i) hz').1 hz)
      exact ⟨v, (heq (hf v) ⟨i, z', hv, hz', hz⟩).1 rfl⟩

end P0118
