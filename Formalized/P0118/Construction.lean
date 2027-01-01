module

public import Formalized.P0118.Buffer
public import Formalized.P0118.Copy

/-!
# P0118: the two orders

This file puts all parts together. The result is `P0118.exists_orders_str`: for all `d` and `k`
there is a number `m` with the following property. Let two finite structures be given in which every
element has at most `d` neighbours. If Duplicator can go on for `m` rounds on them, then they have
linear orders with which she can go on for `k` rounds.

The constants are chosen in this order: the radius `R = 2 ^ k` and the distance `D = 2 R + 1`, at
which colours must be different; the number `s` of colours; the types of elements, for a number
`m₀` of rounds that is enough to compare balls of radius `2 R`; for every set `F` of types and every
colour a buffer, for pieces whose centres have a type in `F`; the largest number `n₁` of pieces in
the buffers; the distance `r` of the centres; the bound `N` for the number of elements of rare
types; and `m`, by which all placed elements with their neighbours can be copied.
-/

@[expose] public section

namespace P0118

universe u v w

variable {σ : ℕ → Type w} {A B : Type u} {s R D : ℕ}

/-- The colouring of `a` on the domain of an isomorphism `S` of neighbourhoods can be copied to `b`
and extended there. -/
theorem Good.exists_colouring [Finite B] {a : Str σ A} {b : Str σ B} {d : ℕ}
    (hd : ∀ y, ((gaif b).neighborSet y).ncard ≤ d) (hs : (d + 1) ^ D < s) {S : Set (A × B)}
    (hS : Good D a b S) {c : A → Fin s} (hc : Proper (gaif a) D c Set.univ) :
    ∃ c' : B → Fin s, Proper (gaif b) D c' Set.univ ∧ ∀ z w, (z, w) ∈ S → c z = c' w := by
  classical
  have h0 : 0 < s := Nat.zero_lt_of_lt hs
  have h : ∀ w, ∃ q : Fin s, ∀ z, (z, w) ∈ S → c z = q := by
    intro w
    by_cases hw : ∃ z, (z, w) ∈ S
    · obtain ⟨z, hz⟩ := hw
      exact ⟨c z, fun z' hz' => by rw [(hS.iso.eq_iff hz hz').2 rfl]⟩
    · exact ⟨⟨0, h0⟩, fun z hz => absurd ⟨z, hz⟩ hw⟩
  choose c₀ hc₀ using h
  have hprop : Proper (gaif b) D c₀ {w | ∃ z, (z, w) ∈ S} := by
    rintro w ⟨z, hz⟩ w' ⟨z', hz'⟩ hww hcol
    rw [← hc₀ w z hz, ← hc₀ w' z' hz'] at hcol
    exact (hS.iso.eq_iff hz hz').1
      (hc z trivial z' trivial ((hS.near_iff le_rfl hz hz').2 hww) hcol)
  obtain ⟨c', hc', h⟩ := hprop.exists_extend hd hs
  exact ⟨c', hc', fun z w hzw => (hc₀ w z hzw).trans (h w ⟨z, hzw⟩).symm⟩

/-- An isomorphism of the neighbourhood of a set `E`, from a strategy for enough rounds. -/
theorem exists_good [Finite A] {a : Str σ A} {b : Str σ B} {d : ℕ}
    (hd : ∀ x, ((gaif a).neighborSet x).ncard ≤ d) {E : Set A} {n r m : ℕ}
    (hE : E.ncard ≤ n) {S : Set (A × B)}
    (h : Game (FullIso a b) Set.univ Set.univ (n * (d + 1) ^ r + m) S) :
    ∃ T, S ⊆ T ∧ Game (FullIso a b) Set.univ Set.univ m T ∧
      ∀ e ∈ E, ∀ z, Near (gaif a) r e z → ∃ w, (z, w) ∈ T := by
  classical
  have hfin : {z | ∃ e ∈ E, Near (gaif a) r e z}.Finite := Set.toFinite _
  have hcard : hfin.toFinset.card ≤ n * (d + 1) ^ r := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact (ncard_near_le hd r E).trans (Nat.mul_le_mul_right _ hE)
  obtain ⟨T, hST, hT, hF, -⟩ := Game.exists_extend (j := m) hfin.toFinset
    (h.of_le (Nat.add_le_add_right hcard m))
  exact ⟨T, hST, hT, fun e he z hz => hF z (hfin.mem_toFinset.2 ⟨e, he, hz⟩)⟩

/-- A colouring and a layout of `a` for given words `J p`. Here `x p e i` are the centres of the
pieces of the two copies of `J p`. They are far from each other and from the set `F`, and the balls
around them are isomorphic to the balls around the centres of the pieces of `J p`. -/
theorem exists_layout_of_words [Finite A] {a : Str σ A} {d : ℕ}
    (hd : ∀ x, ((gaif a).neighborSet x).ncard ≤ d) (hs : (d + 1) ^ D < s) (hD : 2 * R + 1 ≤ D)
    {J : Fin s → OStr.{u} σ (Fin s → Fin (R + 2))} {kJ : ∀ p, (J p).V → ℕ}
    (hkJ : ∀ p, Function.Injective (kJ p)) (hlt : ∀ p v v', (J p).lt v v' ↔ kJ p v < kJ p v')
    {I : Fin s → Type u} {π : ∀ p, (J p).V → I p}
    (hπ : ∀ p (n : ℕ) (r : σ (n + 1)) (t : Fin (n + 1) → (J p).V), (J p).str _ r t →
      ∀ i j, π p (t i) = π p (t j))
    {A' : ∀ p, I p → Type u} {a' : ∀ p i, Str σ (A' p i)} {c' : ∀ p i, A' p i → Fin s}
    {x' : ∀ p i, A' p i} {T : ∀ p i, Set ((J p).V × A' p i)} (hx' : ∀ p i, c' p i (x' p i) = p)
    (hT : ∀ p i, IsPiece D R (J p) {v | π p v = i} (a' p i) (c' p i) (x' p i) (T p i))
    (F : Set A) {x : (Σ p, Bool × I p) → A} {S : ∀ j : Σ p, Bool × I p, Set (A × A' j.1 j.2.2)}
    (hS : ∀ j, Good D a (a' j.1 j.2.2) (S j)) (hx : ∀ j, (x j, x' j.1 j.2.2) ∈ S j)
    (hdom : ∀ j z, Near (gaif a) (2 * R) (x j) z → ∃ w, (z, w) ∈ S j)
    (hF : ∀ j, ∀ y ∈ F, ¬ Near (gaif a) (4 * R + D + 2 * R * s) y (x j))
    (hsep : ∀ i j, Near (gaif a) (4 * R + D + 2 * R * s) (x i) (x j) → i = j) :
    ∃ (c : A → Fin s) (f : ∀ p, Bool → (J p).V → A) (C : Fin s → Set A) (rk key : A → ℕ),
      Proper (gaif a) D c Set.univ ∧ Layout a c f C rk key ∧ (∀ p, F ⊆ C p) ∧
      ∀ p z, (z ∈ C p ∨ ∃ e v, f p e v = z) →
        ∃ y ∈ F ∪ Set.range x, Near (gaif a) (2 * R * s) y z := by
  obtain ⟨c, hc, hcx⟩ := exists_colouring hd hs hS hdom
    (fun i j h => hsep i j (h.mono (by omega))) fun j => (hT j.1 j.2.2).proper
  have hxc : ∀ j, c (x j) = j.1 := fun j =>
    (hcx j _ _ (Near.refl _ _ _) (hx j)).trans (hx' j.1 j.2.2)
  have hf : ∀ p e, ∃ f : (J p).V → A, Function.Injective f ∧
      (∀ v, (J p).lab v = lab (gaif a) R c (f v)) ∧
      (∀ (n : ℕ) (r : σ (n + 1)) t, (J p).str _ r t ↔ a _ r (f ∘ t)) ∧
      Set.range f = {z | ∃ i, Near (gaif a) R (x ⟨p, e, i⟩) z} := fun p e =>
    exists_embedding (hπ p) (hT p) (x := fun i => x ⟨p, e, i⟩) (S := fun i => S ⟨p, e, i⟩)
      (fun i => hS ⟨p, e, i⟩) hD (fun i => hx ⟨p, e, i⟩) (fun i => hdom ⟨p, e, i⟩)
      (fun i j h => by simpa using hsep ⟨p, e, i⟩ ⟨p, e, j⟩ (h.mono (by omega)))
      fun i => hcx ⟨p, e, i⟩
  choose f hfinj hflab hfstr hfrange using hf
  let X : Fin s → Bool → Set A := fun p e => Set.range fun i : I p => x ⟨p, e, i⟩
  have hfX : ∀ p e, Set.range (f p e) = discs a R (X p e) := by
    intro p e
    rw [hfrange]
    ext z
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, ⟨i, rfl⟩, hi⟩
    · rintro ⟨_, ⟨i, rfl⟩, hi⟩
      exact ⟨i, hi⟩
  obtain ⟨C, rk, key, hL, hFC, hnear⟩ := exists_layout hc hD hkJ hlt hfinj hflab hfstr F (X := X)
    (by rintro p e _ ⟨i, rfl⟩; exact hxc _) hfX (r := 4 * R + D + 2 * R * s) (by omega)
    (by rintro p e _ ⟨i, rfl⟩; exact hF _)
    (by
      rintro p e _ ⟨i, rfl⟩ p' e' _ ⟨i', rfl⟩ h
      have h1 := hsep _ _ h
      have h2 : p' = p := congrArg Sigma.fst h1
      subst h2
      have h3 := eq_of_heq (Sigma.mk.inj h1).2
      exact ⟨rfl, (congrArg Prod.fst h3).symm⟩)
  refine ⟨c, f, C, rk, key, hc, hL, hFC, ?_⟩
  rintro p z (hz | ⟨e, v, rfl⟩)
  · obtain ⟨y, hy | ⟨q, e, i, rfl⟩, hyz⟩ := hnear p z hz
    · exact ⟨y, Or.inl hy, hyz⟩
    · exact ⟨_, Or.inr ⟨_, rfl⟩, hyz⟩
  · have h : f p e v ∈ Set.range (f p e) := ⟨v, rfl⟩
    rw [hfrange] at h
    obtain ⟨i, hi⟩ := h
    have h1 : 2 * R * 1 ≤ 2 * R * s := Nat.mul_le_mul_left _ (Nat.zero_lt_of_lt hs)
    exact ⟨_, Or.inr ⟨_, rfl⟩, hi.mono (by omega)⟩

/-- The two linear orders, from a strategy on the labelled structures. Points with different labels
are compared by their labels, in any fixed order of the labels, and points with the same label by
the maps `key` and `key'`. -/
theorem exists_orders_of_labels {a : Str σ A} {b : Str σ B} {c : A → Fin s} {c' : B → Fin s}
    {key : A → ℕ} {key' : B → ℕ} (hkey : Function.Injective key)
    (hkey' : Function.Injective key')
    (h₀ : ∀ (r : σ 0) (x : Fin 0 → A) (y : Fin 0 → B), a 0 r x ↔ b 0 r y) {k : ℕ}
    (h : Game (Pos (colStr a R c key) (colStr b R c' key')) Set.univ Set.univ k ∅) :
    ∃ (_ : LinearOrder A) (_ : LinearOrder B),
      Game (fun S => FullIso a b S ∧ ∀ ⦃x y⦄, (x, y) ∈ S → ∀ ⦃x' y'⦄, (x', y') ∈ S →
        (x ≤ x' ↔ y ≤ y')) Set.univ Set.univ k ∅ := by
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat (Fin s → Fin (R + 2))
  let oA : LinearOrder A := LinearOrder.lift'
    (fun z => toLex (enc (lab (gaif a) R c z), key z)) fun z z' h =>
      hkey (congrArg (fun q => (ofLex q).2) h)
  let oB : LinearOrder B := LinearOrder.lift'
    (fun z => toLex (enc (lab (gaif b) R c' z), key' z)) fun z z' h =>
      hkey' (congrArg (fun q => (ofLex q).2) h)
  refine ⟨oA, oB, Game.weaken (fun S hS => ?_) h⟩
  refine ⟨⟨hS.iso, h₀⟩, fun x y hxy x' y' hxy' => ?_⟩
  have e1 : lab (gaif a) R c x = lab (gaif b) R c' y := hS.lab_eq hxy
  have e2 : lab (gaif a) R c x' = lab (gaif b) R c' y' := hS.lab_eq hxy'
  have e3 : lab (gaif a) R c x' = lab (gaif a) R c x → (key x' < key x ↔ key' y' < key' y) :=
    hS.lt_iff hxy' hxy
  rw [← not_lt, ← not_lt]
  refine not_congr ?_
  change toLex (enc (lab (gaif a) R c x'), key x') < toLex (enc (lab (gaif a) R c x), key x) ↔
    toLex (enc (lab (gaif b) R c' y'), key' y') < toLex (enc (lab (gaif b) R c' y), key' y)
  rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex, ← e1, ← e2]
  refine or_congr Iff.rfl (and_congr_right fun h => e3 (henc h))

/-- **Two orders.** For all numbers `d` and `k` there is a number `m` with the following property.
Let `a` and `b` be finite structures in which every element has at most `d` neighbours in the
Gaifman graph. If Duplicator can go on for `m` rounds on `a` and `b`, then there are linear orders
of their elements such that she can go on for `k` rounds on the structures with these orders. -/
theorem exists_orders_str (σ : ℕ → Type w) [Finite (Σ n, σ n)] (d k : ℕ) :
    ∃ m : ℕ, ∀ (A B : Type u) [Finite A] [Finite B] (a : Str σ A) (b : Str σ B),
      (∀ x, ((gaif a).neighborSet x).ncard ≤ d) → (∀ y, ((gaif b).neighborSet y).ncard ≤ d) →
      Game (FullIso a b) Set.univ Set.univ m ∅ →
      ∃ (_ : LinearOrder A) (_ : LinearOrder B),
        Game (fun S => FullIso a b S ∧ ∀ ⦃x y⦄, (x, y) ∈ S → ∀ ⦃x' y'⦄, (x', y') ∈ S →
          (x ≤ x' ↔ y ≤ y')) Set.univ Set.univ k ∅ := by
  classical
  -- the constants
  let R := 2 ^ k
  let D := 2 * R + 1
  let s := (d + 1) ^ D + 1
  have hs : (d + 1) ^ D < s := Nat.lt_succ_self _
  obtain ⟨M, hM⟩ : ∃ M, ∀ n, Nonempty (σ n) → n ≤ M := by
    obtain ⟨M, hM⟩ := (Set.finite_range (Sigma.fst : (Σ n, σ n) → ℕ)).bddAbove
    exact ⟨M, fun n ⟨r⟩ => hM ⟨⟨n, r⟩, rfl⟩⟩
  -- the types of points
  let m₀ := 1 * (d + 1) ^ (2 * R) + (M + D + 1)
  obtain ⟨T, _, ty', hty'⟩ := exists_types.{w, u} σ m₀ 1
  let ty : ∀ {A : Type u}, Str σ A → A → T := fun a x => ty' a fun _ => x
  have hty : ∀ {A B : Type u} (a : Str σ A) (b : Str σ B) (x : A) (y : B),
      ty a x = ty b y ↔ Game (FullIso a b) Set.univ Set.univ m₀ {(x, y)} := by
    intro A B a b x y
    rw [hty' a b, Set.range_const]
  -- the buffers
  have hJ : ∀ (F : Set T) (p : Fin s), ∃ J : OStr.{u} σ (Fin s → Fin (R + 2)),
      Word D R (fun a x => ty a x ∈ F) p J ∧
      ∀ M, Word D R (fun a x => ty a x ∈ F) p M → Similar k ((J.sum M).sum J) J := fun F p =>
    exists_buffer k _ (fun X Y hX hY => hX.sum hY) (exists_word D R _ p)
  choose J hJw hJb using hJ
  have h1 := fun F p => (hJw F p).2.1
  choose kJ hkJ hlt using h1
  have h2 := fun F p => (hJw F p).2.2
  choose I hI π hπ hpiece using h2
  choose A' a' c' x' T' hx' htyx' hT' using hpiece
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, ∀ F : Set T, Nat.card (Σ p : Fin s, Bool × I F p) ≤ n₁ := by
    obtain ⟨n₁, hn₁⟩ :=
      (Set.finite_range fun F : Set T => Nat.card (Σ p : Fin s, Bool × I F p)).bddAbove
    exact ⟨n₁, fun F => hn₁ ⟨F, rfl⟩⟩
  -- rare and frequent types
  let r := 4 * R + D + 2 * R * s
  obtain ⟨N, hN⟩ := exists_rare.{u} (T := T) (g := fun f => (f + n₁) * (d + 1) ^ r + 1)
    fun f f' h => Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.add_le_add_right h _))
  refine ⟨(N + n₁) * (d + 1) ^ (2 * R * s + 2 * R) + (m₀ + 1), fun A B _ _ a b hdA hdB hab => ?_⟩
  obtain ⟨F, hF, hfreq⟩ := hN A (ty a)
  let E : Set A := {x | ty a x ∉ F}
  -- the centres of the pieces
  obtain ⟨x, hx1, hx2, hx3⟩ := exists_centres hdA (ty a) E r
    (fun j : Σ p : Fin s, Bool × I F p => ty (a' F j.1 j.2.2) (x' F j.1 j.2.2)) (fun j => by
      refine lt_of_lt_of_le ?_ (hfreq _ (htyx' F j.1 j.2.2))
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.add_le_add_left (hn₁ F) _)))
  have hS : ∀ j : Σ p : Fin s, Bool × I F p, ∃ S : Set (A × A' F j.1 j.2.2),
      (x j, x' F j.1 j.2.2) ∈ S ∧ Good D a (a' F j.1 j.2.2) S ∧
      ∀ z, Near (gaif a) (2 * R) (x j) z → ∃ w, (z, w) ∈ S := by
    intro j
    obtain ⟨S, hxS, hS, hdom⟩ := exists_good hdA (E := {x j}) (n := 1)
      (Set.ncard_singleton _).le ((hty _ _ _ _).1 (hx1 j))
    exact ⟨S, hxS rfl, Good.of_game hM hS, hdom _ rfl⟩
  choose S' hxS hS' hdom' using hS
  -- the layout of `a`
  obtain ⟨c, f, C, rk, key, hc, hL, hEC, hnear⟩ := exists_layout_of_words hdA hs le_rfl (hkJ F)
    (hlt F) (hπ F) (hx' F) (hT' F) E hS' hxS hdom' hx2 hx3
  -- the placed points and their neighbourhood are copied to `b`
  have hcard : (E ∪ Set.range x).ncard ≤ N + n₁ := by
    refine (Set.ncard_union_le _ _).trans (Nat.add_le_add hF ?_)
    refine le_trans ?_ (hn₁ F)
    rw [← Set.image_univ, ← Set.ncard_univ]
    exact Set.ncard_image_le (Set.toFinite _)
  obtain ⟨S, -, hS, hdom⟩ := exists_good hdA hcard hab
  have hgood : Good D a b S := Good.of_game hM (hS.of_le (by omega))
  obtain ⟨c₁, hc₁, hcc⟩ := hgood.exists_colouring hdB hs hc
  have hplaced : ∀ p z, (z ∈ C p ∨ ∃ e v, f p e v = z) → ∀ z', Near (gaif a) (2 * R) z z' →
      ∃ w, (z', w) ∈ S := by
    intro p z hz z' hzz'
    obtain ⟨y, hy, hyz⟩ := hnear p z hz
    exact hdom y hy z' (hyz.trans le_rfl hzz')
  obtain ⟨f₁, rk₁, key₁, hL₁, hpos, hrk⟩ := hL.copy le_rfl hgood hcc hplaced
  refine exists_orders_of_labels (R := R) hL.key_inj hL₁.key_inj hab.pos.2 (c := c) (c' := c₁) ?_
  refine game_of_colours (X := colStr a R c key) (Y := colStr b R c₁ key₁) ?_ ?_
    (fun z => ⟨c z, lab_self _ _ _ _⟩) (fun z => ⟨c₁ z, lab_self _ _ _ _⟩) fun p => ?_
  · intro n r t ht i j q
    exact ⟨lab_le_lab_add_one (near_of_rel ht j i) q, lab_le_lab_add_one (near_of_rel ht i j) q⟩
  · intro n r t ht i j q
    exact ⟨lab_le_lab_add_one (near_of_rel ht j i) q, lab_le_lab_add_one (near_of_rel ht i j) q⟩
  have hreg : ∀ {A : Type u} (a : Str σ A) (c : A → Fin s) (key : A → ℕ),
      {z | ((colStr a R c key).lab z p : ℕ) ≤ 2 ^ k} = Reg a R c p := fun a c key =>
    Set.ext fun z => lab_le_iff_mem_reg
  rw [hreg, hreg]
  refine Layout.game hL hL₁ hc hc₁ le_rfl (Ty := fun a x => ty a x ∈ F) (fun z _ hz => ?_)
    (fun w _ hw => ?_) (hJb F p) hpos ?_ ?_ ?_ ?_
  · by_contra h
    exact hz (hEC p h)
  · obtain ⟨z, -, hz⟩ := hS.2.2 w trivial
    have h1 : ty a z = ty b w := (hty a b z w).2 (hz.anti_fullIso (by simp))
    change ty b w ∈ F
    rw [← h1]
    by_contra h
    obtain ⟨w', hw'⟩ := hplaced p z (Or.inl (hEC p h)) z (Near.refl _ _ _)
    have h2 := (hz.pos.1.eq_iff (Or.inl rfl) (Or.inr hw')).1 rfl
    rw [← h2] at hw'
    exact hw ⟨z, hEC p h, hw'⟩
  · rintro z w ⟨hzw, -⟩
    refine ⟨fun hz => ⟨z, hz, hzw⟩, ?_⟩
    rintro ⟨z', hz', hzw'⟩
    rwa [(hgood.iso.eq_iff hzw hzw').2 rfl]
  · intro z hz
    obtain ⟨w, hw⟩ := hplaced p z (Or.inl hz) z (Near.refl _ _ _)
    exact ⟨w, hw, p, Or.inl hz⟩
  · rintro w ⟨z, hz, hzw⟩
    exact ⟨z, hzw, p, Or.inl hz⟩
  · rintro z w ⟨hzw, hz⟩
    exact hrk z w hzw hz

end P0118
