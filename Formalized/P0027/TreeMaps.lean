module

public import Formalized.P0027.Calculus
public import Formalized.P0027.Names

/-!
# P0027: names and tree maps in an arithmetically closed family

Let `R` be a family of sets of natural numbers with the closure properties of `P0027.PrimrecClosed`.

* `P0027.Names R` and `P0027.TreeMaps R` are the sets of all names and of all tree maps that belong
  to `R`. A name `F` belongs to `R` if the relation `v ∈ F m` does.
* `P0027.exists_treeMap`: the construction of tree maps by recursion. The value `φ m` is the least
  number with a property that may depend on all earlier values of `φ`. If this property belongs to
  `R`, then so does `φ`.
* `P0027.exists_root`: for every `a` there is a tree map `φ` in `R` with `φ 0 = a`.
* `P0027.exists_separate`, the *separation lemma*: let `G` be a name in `R` such that all sets `G m`
  are finite. Then there is a tree map `φ` in `R` such that the values of `G` at the branches
  `hat φ x` and `hat φ y` have a finite intersection, for all branches `x ≠ y`.

For the last statement, one chooses `φ m` larger than all elements of the sets `G (φ i)` with
`i < m`. Let `H m = G (φ m)`. Then the sets `H m` increase along every branch, and the elements that
are new in `H m` do not belong to any `H i` with `i < m`. So two branches have no common new
elements after they have parted.
-/

@[expose] public section

open Set Encodable

namespace P0027

/-! ### The tree belongs to every family -/

theorem primrec_par : Primrec par :=
  Primrec.fst.comp (Primrec.unpair.comp Primrec.pred)

macro_rules
  | `(tactic| prim) => `(tactic| (with_reducible refine primrec_par.comp ?_; prim))

theorem below_iff {p m : ℕ} : Below p m ↔ ∃ n, par^[n] m = p := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | step hm _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, hn⟩
  · rintro ⟨n, hn⟩
    induction n generalizing m with
    | zero => exact hn ▸ .refl _
    | succ n ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [Function.iterate_succ_apply, par_zero] at hn
        exact ih hn
      · exact .step hm (ih hn)

variable {R : Set (Set ℕ)} {α : Type*} [Primcodable α]

/-- The set of all names that belong to `R`. -/
def Names (R : Set (Set ℕ)) : Set (ℕ → Set ℕ) := {F | IsName F ∧ InS R F}

/-- The set of all tree maps that belong to `R`. -/
def TreeMaps (R : Set (Set ℕ)) : Set (ℕ → ℕ) := {φ | IsTreeMap φ ∧ InF R φ}

variable [PrimrecClosed R]

theorem in_below {f g : α → ℕ} (hf : InF R f) (hg : InF R g) :
    In R fun a => Below (f a) (g a) := by
  refine In.comp₂ (In.congr (In.ex (P := fun (p : ℕ × ℕ) n => par^[n] p.2 = p.1) (In.prim ?_))
    fun p => below_iff) hf hg
  exact Primrec.eq.comp (Primrec.nat_iterate Primrec.snd (Primrec.snd.comp Primrec.fst)
    (primrec_par.comp Primrec.snd).to₂) (Primrec.fst.comp Primrec.fst)

/-- Membership in the sets of a name that belongs to `R`. -/
theorem in_name {G : ℕ → Set ℕ} (hG : G ∈ Names R) {f g : α → ℕ} (hf : InF R f) (hg : InF R g) :
    In R fun a => g a ∈ G (f a) :=
  in_seq hG.2 hf hg

macro_rules
  | `(tactic| belongs_step) => `(tactic| first
    | with_reducible refine in_below ?_ ?_
    | (with_reducible refine in_name ?_ ?_ ?_; with_reducible assumption))

/-! ### Construction of tree maps by recursion -/

/-- **Construction of tree maps by recursion.** Here `C s y` is the condition for `y` to be the
value at `m`, where `m` is the length of the list `s`, and `s` consists of the values at the numbers
smaller than `m`. Suppose that there is always such a `y`, that every such `y` lies above a child
`a ≥ m` of the value at `par m`, and that the relation `C` belongs to `R`. Then there is a tree map
in `R` with these values and with any given value at `0`. -/
theorem exists_treeMap {C : List ℕ → ℕ → Prop} (hC : In R fun p : List ℕ × ℕ => C p.1 p.2)
    (q₀ : ℕ) (h : ∀ s : List ℕ, 0 < s.length → ∃ y, C s y)
    (hmap : ∀ s y, 0 < s.length → C s y →
      ∃ a, 0 < a ∧ par a = s.getD (par s.length) 0 ∧ s.length ≤ a ∧ Below a y) :
    ∃ φ ∈ TreeMaps R, φ 0 = q₀ ∧ ∀ m, 0 < m → ∃ s : List ℕ, s.length = m ∧
      (∀ i < m, s.getD i 0 = φ i) ∧ C s (φ m) := by
  let g : List ℕ → ℕ := fun s =>
    sInf {y | (s.length = 0 ∧ y = q₀) ∨ (0 < s.length ∧ C s y)}
  have hg : InF R g := InF.least
    (C := fun s y => (s.length = 0 ∧ y = q₀) ∨ (0 < s.length ∧ C s y)) (by belongs)
  have hgs (s : List ℕ) (hs : 0 < s.length) : C s (g s) := by
    obtain ⟨y, hy⟩ := h s hs
    have := Nat.sInf_mem (s := {y | (s.length = 0 ∧ y = q₀) ∨ (0 < s.length ∧ C s y)})
      ⟨y, .inr ⟨hs, hy⟩⟩
    rcases this with ⟨h0, -⟩ | ⟨-, h1⟩
    · omega
    · exact h1
  let φ : ℕ → ℕ := fun m => g (hist g m)
  have hφ (m : ℕ) (hm : 0 < m) : (hist g m).length = m ∧
      (∀ i < m, (hist g m).getD i 0 = φ i) ∧ C (hist g m) (φ m) :=
    ⟨hist_length g m, fun i hi => hist_getD g hi, hgs _ (by rwa [hist_length])⟩
  refine ⟨φ, ⟨fun m hm => ?_, InF.recursion hg⟩, ?_, fun m hm => ⟨_, hφ m hm⟩⟩
  · obtain ⟨h1, h2, h3⟩ := hφ m hm
    obtain ⟨a, ha, hpa, hma, hab⟩ := hmap _ _ (by rwa [h1]) h3
    rw [h1] at hpa hma
    exact ⟨a, ha, by rw [hpa, h2 _ (par_lt hm)], hma, hab⟩
  · show sInf {y | (([] : List ℕ).length = 0 ∧ y = q₀) ∨
      (0 < ([] : List ℕ).length ∧ C [] y)} = q₀
    simp

/-- There is a tree map in `R` with a given value at the root: let `φ m` be a child of `φ (par m)`
that is not smaller than `m`, for all `m > 0`. -/
theorem exists_root (a : ℕ) : ∃ φ ∈ TreeMaps R, φ 0 = a := by
  obtain ⟨φ, hφ, h0, -⟩ := exists_treeMap (R := R)
    (C := fun s y => par y = s.getD (par s.length) 0 ∧ 0 < y ∧ s.length ≤ y) (by belongs) a
    (fun s _ => by
      obtain ⟨y, h1, h2, h3⟩ := exists_child (s.getD (par s.length) 0) s.length
      exact ⟨y, h3, h2, h1.le⟩)
    (fun s y _ ⟨h1, h2, h3⟩ => ⟨y, h2, h1, h3, .refl _⟩)
  exact ⟨φ, hφ, h0⟩

/-! ### The separation lemma -/

/-- The combinatorial part of the separation lemma. Let `H` be a sequence of finite sets that
increase along the branches of the tree, such that the elements that are new in `H m` do not belong
to any `H i` with `i < m`. Then the values of `H` at two different branches have a finite
intersection. -/
theorem val_inter_finite {H : ℕ → Set ℕ} (hfin : ∀ m, (H m).Finite)
    (hmono : ∀ m, 0 < m → H (par m) ⊆ H m)
    (hdisj : ∀ m, 0 < m → ∀ i < m, ∀ v ∈ H m, v ∉ H (par m) → v ∉ H i) {x y : Set ℕ}
    (hx : IsBranch x) (hy : IsBranch y) (hxy : x ≠ y) : (val H x ∩ val H y).Finite := by
  classical
  -- the largest common element of the two branches
  obtain ⟨p, ⟨hpx, hpy⟩, hp⟩ :=
    (hx.inter_finite hy hxy).exists_maximalFor id _ ⟨0, hx.zero, hy.zero⟩
  have hp' : ∀ q ∈ x ∩ y, q ≤ p := fun q hq => by
    by_contra! h
    exact absurd (hp hq h.le) (not_le.2 h)
  have mono {a b : ℕ} (h : Below a b) : H a ⊆ H b := by
    induction h with
    | refl => exact subset_rfl
    | step hm _ ih => exact ih.trans (hmono _ hm)
  -- the place where an element of the value appears
  have first {z : Set ℕ} (hz : IsBranch z) (hpz : p ∈ z) {v : ℕ} (hv : v ∈ val H z)
      (hvp : v ∉ H p) : ∃ m ∈ z, p < m ∧ v ∈ H m ∧ v ∉ H (par m) := by
    obtain ⟨q, hq, -, hvq⟩ := hv
    have hex : ∃ m, m ∈ z ∧ v ∈ H m := ⟨q, hq, hvq⟩
    obtain ⟨h1, h2⟩ := Nat.find_spec hex
    have h3 : p < Nat.find hex := by
      by_contra! h
      exact hvp (mono (hz.chain _ h1 _ hpz h) h2)
    refine ⟨_, h1, h3, h2, fun h => ?_⟩
    have h0 := Nat.zero_lt_of_lt h3
    exact Nat.find_min hex (par_lt h0) ⟨hz.par_mem _ h1 h0, h⟩
  refine (hfin p).subset fun v ⟨h1, h2⟩ => ?_
  by_contra hv
  obtain ⟨m, hm, hpm, hvm, hvm'⟩ := first hx hpx h1 hv
  obtain ⟨i, hi, hpi, hvi, hvi'⟩ := first hy hpy h2 hv
  rcases lt_trichotomy i m with h | rfl | h
  · exact hdisj m (by omega) i h v hvm hvm' hvi
  · exact absurd (hp' i ⟨hm, hi⟩) (not_le.2 hpm)
  · exact hdisj i (by omega) m h v hvi hvi' hvm

/-- **The separation lemma.** Let `G` be a name in `R` such that all sets `G m` are finite. Then
there is a tree map `φ` in `R` such that the values of `G` at the branches `hat φ x` and `hat φ y`
have a finite intersection, for all branches `x ≠ y`. -/
theorem exists_separate {G : ℕ → Set ℕ} (hG : G ∈ Names R) (hfin : ∀ m, (G m).Finite) :
    ∃ φ ∈ TreeMaps R, ∀ x y, IsBranch x → IsBranch y → x ≠ y →
      (val G (hat φ x) ∩ val G (hat φ y)).Finite := by
  obtain ⟨φ, hφ, -, h⟩ := exists_treeMap (R := R)
    (C := fun s y => par y = s.getD (par s.length) 0 ∧ 0 < y ∧ s.length ≤ y ∧
      ∀ i, i < s.length → ∀ v, v ∈ G (s.getD i 0) → v < y) (by belongs) 0
    (fun s _ => by
      obtain ⟨N, hN⟩ := ((finite_lt_nat s.length).biUnion fun i _ => hfin (s.getD i 0)).bddAbove
      obtain ⟨y, h1, h2, h3⟩ := exists_child (s.getD (par s.length) 0) (max s.length N)
      refine ⟨y, h3, h2, (le_max_left _ _).trans h1.le, fun i hi v hv => ?_⟩
      exact lt_of_le_of_lt ((hN (mem_biUnion (show i ∈ {i | i < s.length} from hi) hv)).trans
        (le_max_right _ _)) h1)
    (fun s y _ ⟨h1, h2, h3, _⟩ => ⟨y, h2, h1, h3, .refl _⟩)
  refine ⟨φ, hφ, fun x y hx hy hxy => ?_⟩
  rw [← val_comp hG.1 hφ.1 hx, ← val_comp hG.1 hφ.1 hy]
  -- `φ m` is a child of `φ (par m)` that is larger than all elements of `G (φ i)`, `i < m`
  have key (m : ℕ) (hm : 0 < m) :
      0 < φ m ∧ par (φ m) = φ (par m) ∧ ∀ i < m, ∀ v ∈ G (φ i), v < φ m := by
    obtain ⟨s, hs, hsi, h1, h2, -, h4⟩ := h m hm
    rw [hs] at h1 h4
    exact ⟨h2, by rw [h1, hsi _ (par_lt hm)], fun i hi v hv => h4 i hi v (by rwa [hsi i hi])⟩
  refine val_inter_finite (fun m => hfin _) (fun m hm v hv => ?_)
    (fun m hm i hi v hv hv' hvi => ?_) hx hy hxy
  · obtain ⟨h1, h2, h3⟩ := key m hm
    exact (hG.1 _ h1 v (h3 _ (par_lt hm) v hv)).2 (by rwa [h2])
  · obtain ⟨h1, h2, h3⟩ := key m hm
    exact hv' (h2 ▸ (hG.1 _ h1 v (h3 i hi v hvi)).1 hv)

end P0027
