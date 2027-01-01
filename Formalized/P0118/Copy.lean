module

public import Formalized.P0118.Layout
public import Formalized.P0118.Plant

/-!
# P0118: the layout of one structure, and its copy in the other one

A `P0118.Layout` of a structure `a` with a colouring `c` consists of an order and of a stage for
every colour: two copies of the buffer `J p` and a set `C p` of points that are placed before.

* `P0118.exists_layout`: there is a layout, if copies of the buffers are given whose pieces are far
  from each other.
* `P0118.Layout.copy`: if a set `S` of pairs is an isomorphism of a large neighbourhood of all
  placed points onto its image in a structure `b`, and the colouring of `b` is that of `a` on this
  image, then the layout can be copied to `b`. The points of `b` which are not in the image are put
  into the middle, in any order.
* `P0118.Layout.game`: then Duplicator can go on for `k` rounds on the points near any colour.
-/

@[expose] public section

namespace P0118

universe u v w

variable {σ : ℕ → Type w} {A B : Type u} {s R D : ℕ}
  {J : Fin s → OStr.{u} σ (Fin s → Fin (R + 2))}

/-- An order of a coloured structure with one stage for every colour `p`: the set `C p` of points
that are placed before, and two copies of `J p`. The number `rk z` is the number of the block
of `z`. -/
structure Layout (a : Str σ A) (c : A → Fin s) (f : ∀ p, Bool → (J p).V → A)
    (C : Fin s → Set A) (rk key : A → ℕ) : Prop where
  sat : ∀ p, Sat a R c p (C p)
  emb : ∀ p e, Emb (J p) (colStr a R c key) (f p e)
  sat_range : ∀ p e, Sat a R c p (Set.range (f p e))
  reg : ∀ p e v, f p e v ∈ Reg a R c p
  notMem : ∀ p e v, f p e v ∉ C p
  key_inj : Function.Injective key
  key_lt : ∀ z z', rk z < rk z' → key z < key z'
  rk_mem : ∀ p : Fin s, ∀ z ∈ C p, rk z ≤ 2 * p ∨ 4 * s + 2 ≤ rk z + 2 * p
  rk_false : ∀ (p : Fin s) v, rk (f p false v) = 2 * p + 1
  rk_true : ∀ (p : Fin s) v, rk (f p true v) + 2 * p = 4 * s
  rk_rest : ∀ (p : Fin s) z, z ∉ C p → z ∉ Set.range (f p false) → z ∉ Set.range (f p true) →
    2 * p + 2 ≤ rk z ∧ rk z + 2 * p + 2 ≤ 4 * s

/-- There is a layout. Here `X p e` is the set of the centres of the pieces of the copy `f p e` of
the buffer for `p`, and `F` is a set of points that have to be placed first. -/
theorem exists_layout [Finite A] {a : Str σ A} {c : A → Fin s}
    (hc : Proper (gaif a) D c Set.univ) (hD : 2 * R + 1 ≤ D) {kJ : ∀ p, (J p).V → ℕ}
    (hkJ : ∀ p, Function.Injective (kJ p)) (hlt : ∀ p v v', (J p).lt v v' ↔ kJ p v < kJ p v')
    {f : ∀ p, Bool → (J p).V → A} (hfinj : ∀ p e, Function.Injective (f p e))
    (hflab : ∀ p e v, (J p).lab v = lab (gaif a) R c (f p e v))
    (hfstr : ∀ p e (n : ℕ) (r : σ (n + 1)) t, (J p).str _ r t ↔ a _ r (f p e ∘ t))
    (F : Set A) {X : Fin s → Bool → Set A} (hXc : ∀ p e, ∀ x ∈ X p e, c x = p)
    (hfX : ∀ p e, Set.range (f p e) = discs a R (X p e)) {r : ℕ} (hr : 2 * R * s + 2 * R ≤ r)
    (hF : ∀ p e, ∀ x ∈ X p e, ∀ y ∈ F, ¬ Near (gaif a) r y x)
    (hX : ∀ p e, ∀ x ∈ X p e, ∀ p' e', ∀ x' ∈ X p' e', Near (gaif a) r x' x → p = p' ∧ e = e') :
    ∃ (C : Fin s → Set A) (rk key : A → ℕ), Layout a c f C rk key ∧ (∀ p, F ⊆ C p) ∧
      ∀ p, ∀ z ∈ C p, ∃ y, (y ∈ F ∨ ∃ q e, y ∈ X q e) ∧ Near (gaif a) (2 * R * s) y z := by
  classical
  obtain ⟨C, hFC, hsat, hCQ, hQC, hnear⟩ := exists_stages hc hD F X (r := r) (by omega) hF
    fun p e x hx p' e' x' hx' hpp h => hpp (hX p e x hx p' e' x' hx' h).1
  have hQ : ∀ p, ∀ z ∈ discs a R (X p false), z ∉ discs a R (X p true) := by
    rintro p z ⟨x, hx, hxz⟩ ⟨x', hx', hxz'⟩
    exact absurd (hX p _ x hx p _ x' hx' (hxz'.trans (by omega) hxz.symm)).2 (by decide)
  obtain ⟨rk, hrk⟩ := exists_rank hCQ hQC hQ
  simp only [← hfX] at hrk hQC
  have hmem : ∀ p e v, f p e v ∈ Set.range (f p e) := fun p e v => ⟨v, rfl⟩
  have rk₀ : ∀ (p : Fin s) v, rk (f p false v) = 2 * p + 1 := fun p v =>
    (hrk _).2.1 p (hmem p _ v)
  have rk₁ : ∀ (p : Fin s) v, rk (f p true v) + 2 * p = 4 * s := fun p v =>
    (hrk _).2.2.1 p (hmem p _ v)
  -- the numbers in the copies of the buffers
  have hsame : ∀ {p e v p' e' v'}, rk (f p e v) = rk (f p' e' v') → p = p' ∧ e = e' := by
    intro p e v p' e' v' h
    have hp := p.isLt
    have hp' := p'.isLt
    cases e <;> cases e'
    · have h1 := rk₀ p v
      have h2 := rk₀ p' v'
      exact ⟨Fin.ext (by omega), rfl⟩
    · have h1 := rk₀ p v
      have h2 := rk₁ p' v'
      omega
    · have h1 := rk₁ p v
      have h2 := rk₀ p' v'
      omega
    · have h1 := rk₁ p v
      have h2 := rk₁ p' v'
      exact ⟨Fin.ext (by omega), rfl⟩
  have ht : ∀ z, ∃ t : ℕ, ∀ p e v, f p e v = z → t = kJ p v := by
    intro z
    by_cases hz : ∃ p e v, f p e v = z
    · obtain ⟨p, e, v, rfl⟩ := hz
      refine ⟨kJ p v, fun p' e' v' h => ?_⟩
      obtain ⟨rfl, rfl⟩ := hsame (congrArg rk h)
      rw [hfinj _ _ h]
    · exact ⟨0, fun p e v h => absurd ⟨p, e, v, h⟩ hz⟩
  choose t ht using ht
  obtain ⟨key, hkey, hkeylt, hkeyt⟩ := exists_key rk {z | ∃ p e v, f p e v = z} t (by
    rintro _ ⟨p, e, v, rfl⟩ z' hz' h
    have hp := p.isLt
    have h1 : ∀ e, z' ∉ Set.range (f p e) := fun e ⟨v, hv⟩ => hz' ⟨p, e, v, hv⟩
    have h2 : 2 * (p : ℕ) + 1 = rk z' ∨ rk z' + 2 * p = 4 * s := by
      cases e
      · exact Or.inl ((rk₀ p v).symm.trans h)
      · exact Or.inr (h ▸ rk₁ p v)
    by_cases h3 : z' ∈ C p
    · have := (hrk z').1 p h3
      omega
    · have := (hrk z').2.2.2.1 p h3 (h1 _) (h1 _)
      omega) (by
    rintro _ ⟨p, e, v, rfl⟩ _ ⟨p', e', v', rfl⟩ h htt
    obtain ⟨rfl, rfl⟩ := hsame h
    rw [ht _ p e v rfl, ht _ p e v' rfl] at htt
    rw [hkJ p htt])
  refine ⟨C, rk, key, ?_, hFC, hnear⟩
  exact
    { sat := hsat
      emb := fun p e => ⟨hfinj p e, hflab p e, fun v v' => by
        refine (hlt p v v').trans ?_
        have h := hkeyt _ ⟨p, e, v, rfl⟩ _ ⟨p, e, v', rfl⟩ (by
          cases e
          · rw [rk₀, rk₀]
          · have h1 := rk₁ p v
            have h2 := rk₁ p v'
            omega)
        rw [ht _ p e v rfl, ht _ p e v' rfl] at h
        exact h.symm, hfstr p e⟩
      sat_range := fun p e => by
        rw [hfX]
        exact sat_discs hc hD (hXc p e)
      reg := fun p e v => by
        have h := hmem p e v
        rw [hfX] at h
        obtain ⟨x, hx, hxz⟩ := h
        exact ⟨x, hXc p e x hx, hxz⟩
      notMem := fun p e v => hQC p e _ (hmem p e v)
      key_inj := hkey
      key_lt := hkeylt
      rk_mem := fun p z => (hrk z).1 p
      rk_false := rk₀
      rk_true := rk₁
      rk_rest := fun p z => (hrk z).2.2.2.1 p }

namespace Layout

variable {a : Str σ A} {b : Str σ B} {c : A → Fin s} {c' : B → Fin s}
  {f : ∀ p, Bool → (J p).V → A} {f' : ∀ p, Bool → (J p).V → B} {C : Fin s → Set A}
  {C' : Fin s → Set B} {rk key : A → ℕ} {rk' key' : B → ℕ}

/-- The numbers of the blocks outside `C p`. -/
theorem rk_notMem (h : Layout a c f C rk key) {p : Fin s} {z : A} (hz : z ∉ C p) :
    2 * p + 1 ≤ rk z ∧ rk z + 2 * p ≤ 4 * s := by
  have hp := p.isLt
  by_cases h1 : z ∈ Set.range (f p false)
  · obtain ⟨v, rfl⟩ := h1
    have := h.rk_false p v
    omega
  · by_cases h2 : z ∈ Set.range (f p true)
    · obtain ⟨v, rfl⟩ := h2
      have := h.rk_true p v
      omega
    · have := h.rk_rest p z hz h1 h2
      omega

theorem stage (h : Layout a c f C rk key) {Ty : ∀ {A : Type u}, Str σ A → A → Prop} {p : Fin s}
    (hty : ∀ x, c x = p → x ∉ C p → Ty a x) : Stage R Ty p (J p) a c key (C p) (f p) :=
  stage_of_rank h.key_lt (h.sat p) (h.emb p) (h.sat_range p) (h.reg p) (h.notMem p) (h.rk_false p)
    (h.rk_true p) (h.rk_rest p) hty

/-- If two structures have layouts for the same buffers, and if the points that are placed before
the buffers are isomorphic and lie in the same blocks, then Duplicator can go on for `k` rounds on
the points near any colour `p`. -/
theorem game [Finite A] [Finite B] {k : ℕ} (hA : Layout a c f C rk key)
    (hB : Layout b c' f' C' rk' key') (hc : Proper (gaif a) D c Set.univ)
    (hc' : Proper (gaif b) D c' Set.univ) (hD : 2 * R + 1 ≤ D)
    {Ty : ∀ {A : Type u}, Str σ A → A → Prop} {p : Fin s}
    (htyA : ∀ x, c x = p → x ∉ C p → Ty a x) (htyB : ∀ x, c' x = p → x ∉ C' p → Ty b x)
    (hJ : ∀ M, Word D R Ty p M → Similar k (((J p).sum M).sum (J p)) (J p))
    {S : Set (A × B)} (hS : Pos (colStr a R c key) (colStr b R c' key') S)
    (hSC : ∀ z w, (z, w) ∈ S → (z ∈ C p ↔ w ∈ C' p)) (hl : ∀ z ∈ C p, ∃ w, (z, w) ∈ S)
    (hr : ∀ w ∈ C' p, ∃ z, (z, w) ∈ S) (hrk : ∀ z w, (z, w) ∈ S → rk' w = rk z) :
    Game (Pos (colStr a R c key) (colStr b R c' key')) (Reg a R c p) (Reg b R c' p) k ∅ := by
  refine game_of_stages hc hc' hD (hA.sat p) (hB.sat p)
    ((hA.stage htyA).game hc hD hA.key_inj hJ) ((hB.stage htyB).game hc' hD hB.key_inj hJ) hS hSC
    (fun z hz _ => hl z hz) (fun w hw _ => hr w hw) fun z w hzw hz q hq q' hq' => ?_
  have h1 := hA.rk_mem p z hz
  have h2 := hA.rk_notMem hq
  have h3 := hB.rk_notMem hq'
  have h4 := hrk z w hzw
  rcases h1 with h1 | h1
  · have h5 := hA.key_lt z q (by omega)
    have h6 := hB.key_lt w q' (by omega)
    omega
  · have h5 := hA.key_lt q z (by omega)
    have h6 := hB.key_lt q' w (by omega)
    omega

/-- The image of a saturated set under an isomorphism of a neighbourhood is saturated. -/
theorem sat_image {S : Set (A × B)} (hS : Good D a b S) (hD : 2 * R + 1 ≤ D)
    (hcc : ∀ z w, (z, w) ∈ S → c z = c' w) {p : Fin s} {Y : Set A} (hY : Sat a R c p Y)
    (hdom : ∀ z ∈ Y, ∀ z', Near (gaif a) (2 * R) z z' → ∃ w, (z', w) ∈ S) :
    Sat b R c' p {w | ∃ z ∈ Y, (z, w) ∈ S} := by
  rintro y hy w ⟨z, hz, hzw⟩ hyw w₁ hyw₁
  obtain ⟨x, hxy⟩ := hS.back (r := R) (by omega) hzw
    (fun z' h => hdom z hz z' (h.mono (by omega))) y hyw.symm
  obtain ⟨z₁, hz₁⟩ := hS.back (r := 2 * R) (by omega) hzw (hdom z hz) w₁
    (hyw.symm.trans (by omega) hyw₁)
  exact ⟨z₁, hY x ((hcc x y hxy).trans hy) z hz ((hS.near_iff (by omega) hxy hzw).2 hyw) z₁
    ((hS.near_iff (by omega) hxy hz₁).2 hyw₁), hz₁⟩

/-- A layout can be copied along an isomorphism of a neighbourhood of the placed points. -/
theorem copy [Finite B] (h : Layout a c f C rk key) (hD : 2 * R + 1 ≤ D) {S : Set (A × B)}
    (hS : Good D a b S) (hcc : ∀ z w, (z, w) ∈ S → c z = c' w)
    (hdom : ∀ p z, (z ∈ C p ∨ ∃ e v, f p e v = z) →
      ∀ z', Near (gaif a) (2 * R) z z' → ∃ w, (z', w) ∈ S) :
    ∃ (f' : ∀ p, Bool → (J p).V → B) (rk' key' : B → ℕ),
      Layout b c' f' (fun p => {w | ∃ z ∈ C p, (z, w) ∈ S}) rk' key' ∧
      Pos (colStr a R c key) (colStr b R c' key')
        {q | q ∈ S ∧ ∃ p, q.1 ∈ C p ∨ ∃ e v, f p e v = q.1} ∧
      ∀ z w, (z, w) ∈ S → (∃ p, z ∈ C p ∨ ∃ e v, f p e v = z) → rk' w = rk z := by
  classical
  let P : Set A := {z | ∃ p, z ∈ C p ∨ ∃ e v, f p e v = z}
  have hP : ∀ z ∈ P, ∀ z', Near (gaif a) (2 * R) z z' → ∃ w, (z', w) ∈ S :=
    fun z ⟨p, hp⟩ => hdom p z hp
  have hfP : ∀ p e v, f p e v ∈ P := fun p e v => ⟨p, Or.inr ⟨e, v, rfl⟩⟩
  have hex : ∀ p e v, ∃ w, (f p e v, w) ∈ S := fun p e v =>
    hP _ (hfP p e v) _ (Near.refl _ _ _)
  choose f' hf' using hex
  have hlab : ∀ z w, (z, w) ∈ S → z ∈ P → lab (gaif a) R c z = lab (gaif b) R c' w :=
    fun z w hzw hz => hS.lab_eq (by omega) hzw (fun z' h => hP z hz z' (h.mono (by omega)))
      fun z' w' _ => hcc z' w'
  -- the placed points are not in the middle block
  have hne : ∀ z ∈ P, rk z ≠ 2 * s := by
    rintro z ⟨p, hz | ⟨_ | _, v, rfl⟩⟩
    · have h1 := h.rk_mem p z hz
      have hp := p.isLt
      omega
    · have h1 := h.rk_false p v
      have hp := p.isLt
      omega
    · have h1 := h.rk_true p v
      have hp := p.isLt
      omega
  have hinj : ∀ {z z' w}, (z, w) ∈ S → (z', w) ∈ S → z = z' := fun h h' =>
    (hS.iso.eq_iff h h').2 rfl
  have h1 : ∀ w, ∃ m n : ℕ, (∀ z ∈ P, (z, w) ∈ S → m = rk z ∧ n = key z) ∧
      ((∀ z ∈ P, (z, w) ∉ S) → m = 2 * s) := by
    intro w
    by_cases hw : ∃ z ∈ P, (z, w) ∈ S
    · obtain ⟨z, hz, hzw⟩ := hw
      refine ⟨rk z, key z, fun z' _ hz' => ?_, fun h => absurd hzw (h z hz)⟩
      rw [hinj hzw hz']
      exact ⟨rfl, rfl⟩
    · exact ⟨2 * s, 0, fun z hz hzw => absurd ⟨z, hz, hzw⟩ hw, fun _ => rfl⟩
  choose rk' t hrk' hrk'' using h1
  have hrkS : ∀ z w, (z, w) ∈ S → z ∈ P → rk' w = rk z := fun z w hzw hz =>
    (hrk' w z hz hzw).1
  obtain ⟨key', hkey, hkeylt, hkeyt⟩ := exists_key rk' {w | ∃ z ∈ P, (z, w) ∈ S} t (by
    rintro w ⟨z, hz, hzw⟩ w' hw'
    rw [hrkS z w hzw hz, hrk'' w' fun z' hz' h => hw' ⟨z', hz', h⟩]
    exact hne z hz) (by
    rintro w ⟨z, hz, hzw⟩ w' ⟨z', hz', hzw'⟩ - htt
    rw [(hrk' w z hz hzw).2, (hrk' w' z' hz' hzw').2] at htt
    exact (hS.iso.eq_iff hzw hzw').1 (h.key_inj htt))
  have hkeyS : ∀ z w z' w', (z, w) ∈ S → (z', w') ∈ S → z ∈ P → z' ∈ P →
      (key z < key z' ↔ key' w < key' w') := by
    intro z w z' w' hzw hzw' hz hz'
    have e1 := hrkS z w hzw hz
    have e2 := hrkS z' w' hzw' hz'
    rcases lt_trichotomy (rk z) (rk z') with hlt | heq | hlt
    · exact iff_of_true (h.key_lt _ _ hlt) (hkeylt _ _ (by omega))
    · rw [hkeyt w ⟨z, hz, hzw⟩ w' ⟨z', hz', hzw'⟩ (by omega), (hrk' w z hz hzw).2,
        (hrk' w' z' hz' hzw').2]
    · exact iff_of_false (h.key_lt _ _ hlt).not_gt (hkeylt _ _ (by omega)).not_gt
  have hrange : ∀ p e, Set.range (f' p e) = {w | ∃ z ∈ Set.range (f p e), (z, w) ∈ S} := by
    intro p e
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨_, ⟨v, rfl⟩, hf' p e v⟩
    · rintro ⟨_, ⟨v, rfl⟩, hw⟩
      exact ⟨v, (hS.iso.eq_iff (hf' p e v) hw).1 rfl⟩
  refine ⟨f', rk', key', ?_, ⟨hS.iso.anti fun q hq => hq.1, fun z w hq => hlab z w hq.1 hq.2,
    fun z w hq z' w' hq' _ => hkeyS z w z' w' hq.1 hq'.1 hq.2 hq'.2⟩, hrkS⟩
  exact
    { sat := fun p => sat_image hS hD hcc (h.sat p) fun z hz => hdom p z (Or.inl hz)
      emb := fun p e => ⟨fun v v' hv => (h.emb p e).inj ((hS.iso.eq_iff (hf' p e v)
          (hf' p e v')).2 hv),
        fun v => ((h.emb p e).lab_eq v).trans (hlab _ _ (hf' p e v) (hfP p e v)),
        fun v v' => ((h.emb p e).lt_iff v v').trans (hkeyS _ _ _ _ (hf' p e v) (hf' p e v')
          (hfP p e v) (hfP p e v')),
        fun n r t => ((h.emb p e).str_iff n r t).trans (hS.iso.rel_iff r fun i => hf' p e (t i))⟩
      sat_range := fun p e => by
        rw [hrange]
        refine sat_image hS hD hcc (h.sat_range p e) ?_
        rintro _ ⟨v, rfl⟩
        exact hdom p _ (Or.inr ⟨e, v, rfl⟩)
      reg := fun p e v => by
        rw [← lab_le_iff_mem_reg, ← hlab _ _ (hf' p e v) (hfP p e v), lab_le_iff_mem_reg]
        exact h.reg p e v
      notMem := by
        rintro p e v ⟨z, hz, hzw⟩
        rw [hinj hzw (hf' p e v)] at hz
        exact h.notMem p e v hz
      key_inj := hkey
      key_lt := hkeylt
      rk_mem := by
        rintro p w ⟨z, hz, hzw⟩
        rw [hrkS z w hzw ⟨p, Or.inl hz⟩]
        exact h.rk_mem p z hz
      rk_false := fun p v => by
        rw [hrkS _ _ (hf' p false v) (hfP p false v)]
        exact h.rk_false p v
      rk_true := fun p v => by
        rw [hrkS _ _ (hf' p true v) (hfP p true v)]
        exact h.rk_true p v
      rk_rest := by
        intro p w hw h₀ h₁
        by_cases hwP : ∃ z ∈ P, (z, w) ∈ S
        · obtain ⟨z, hz, hzw⟩ := hwP
          rw [hrkS z w hzw hz]
          rw [hrange] at h₀ h₁
          exact h.rk_rest p z (fun hz => hw ⟨z, hz, hzw⟩) (fun hz => h₀ ⟨z, hz, hzw⟩)
            fun hz => h₁ ⟨z, hz, hzw⟩
        · rw [hrk'' w fun z hz hzw => hwP ⟨z, hz, hzw⟩]
          have hp := p.isLt
          omega }

end Layout

end P0118
