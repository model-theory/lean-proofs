module

public import Mathlib.Order.Ideal
public import Mathlib.Logic.Equiv.List
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Pairing

/-!
# A universal homogeneous coloring of finite sets

Color each nonempty finite set by two bits. In the countable example, the largest vertex
records the color of its union with every subset of an earlier finite set. A back-and-forth
argument extends finite partial isomorphisms. The forward steps alone embed any countable
coloring, including the ones we will prescribe on powers.
-/

@[expose] public section

namespace P0154

open Finset Function Order

/-- The first bit is the control, the second bit the data. -/
abbrev Color := Bool × Bool

/-- Values on the empty set are immaterial. -/
abbrev Coloring (α : Type) := Finset α → Color

namespace Coloring

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- Every prescription for the sets containing a new vertex can be realized. -/
def Rich (q : Coloring α) : Prop :=
  ∀ (s : Finset α) (p : Coloring α), ∃ x ∉ s, ∀ t ⊆ s, q (insert x t) = p t

/-- A universal and homogeneous example on ℕ. -/
theorem exists_rich : ∃ q : Coloring ℕ, Rich q := by
  let P := Finset (Finset ℕ) × Finset (Finset ℕ)
  obtain ⟨code, onto⟩ := exists_surjective_nat P
  let q (s : Finset ℕ) : Color :=
    let m := s.sup id
    let a := code (Nat.unpair m).1
    (decide (s.erase m ∈ a.1), decide (s.erase m ∈ a.2))
  refine ⟨q, fun s p => ?_⟩
  obtain ⟨n, hn⟩ := onto (s.powerset.filter (fun t => (p t).1),
    s.powerset.filter (fun t => (p t).2))
  let x := Nat.pair n (s.sup id + 1)
  have hlt : s.sup id < x := Nat.right_le_pair _ _
  have hx : x ∉ s := fun h => hlt.not_ge (le_sup (f := id) h)
  refine ⟨x, hx, fun t ht => ?_⟩
  have hmax : (insert x t).sup id = x := by
    rw [sup_insert]
    exact sup_eq_left.mpr ((sup_mono ht).trans hlt.le)
  have he : (insert x t).erase x = t := erase_insert fun h => hx (ht h)
  have hu : (Nat.unpair x).1 = n := by simp [x]
  simp [q, hmax, he, hu, hn, ht]

/-- Finite partial isomorphisms as graphs. -/
def Matches (q : Coloring α) (r : Coloring β) (u : Finset (α × β)) : Prop :=
  (∀ a ∈ u, ∀ b ∈ u, a.1 = b.1 ↔ a.2 = b.2) ∧
    ∀ v ⊆ u, v.Nonempty → q (v.image Prod.fst) = r (v.image Prod.snd)

variable {q : Coloring α} {r : Coloring β} {u : Finset (α × β)}

theorem Matches.swap (h : Matches q r u) : Matches r q (u.image Prod.swap) := by
  constructor
  · intro a ha b hb
    obtain ⟨a, hau, rfl⟩ := mem_image.mp ha
    obtain ⟨b, hbu, rfl⟩ := mem_image.mp hb
    exact (h.1 _ hau _ hbu).symm
  · intro v hv hne
    obtain ⟨w, hw, rfl⟩ := subset_image_iff.mp hv
    simpa [image_image, Function.comp_def] using
      (h.2 w hw (image_nonempty.mp hne)).symm

theorem Matches.extend (h : Matches q r u) (hr : Rich r) (x : α) :
    ∃ y, Matches q r (insert (x, y) u) := by
  by_cases hx : x ∈ u.image Prod.fst
  · obtain ⟨⟨a, b⟩, hu, ha⟩ := mem_image.mp hx
    change a = x at ha
    subst a
    exact ⟨b, by rwa [insert_eq_of_mem hu]⟩
  let back (s : Finset β) := u.filter (fun z => z.2 ∈ s)
  have back_eq (v : Finset (α × β)) (hv : v ⊆ u) : back (v.image Prod.snd) = v := by
    ext z
    unfold back
    rw [mem_filter]
    constructor
    · rintro ⟨hzu, hz⟩
      obtain ⟨w, hw, hwz⟩ := mem_image.mp hz
      have : w = z := Prod.ext ((h.1 _ (hv hw) _ hzu).mpr hwz) hwz
      exact this ▸ hw
    · exact fun hz => ⟨hv hz, mem_image_of_mem _ hz⟩
  obtain ⟨y, hy, hcolor⟩ := hr (u.image Prod.snd)
    (fun s => q (insert x ((back s).image Prod.fst)))
  have hne (z : α × β) (hz : z ∈ u) : z.1 ≠ x ∧ z.2 ≠ y :=
    ⟨fun hzx => hx (mem_image.mpr ⟨z, hz, hzx⟩), fun hzy => hy (mem_image.mpr ⟨z, hz, hzy⟩)⟩
  refine ⟨y, ?_, ?_⟩
  · intro a ha b hb
    rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
    · simp
    · simp [(hne b hb).1.symm, (hne b hb).2.symm]
    · simp [(hne a ha).1, (hne a ha).2]
    · exact h.1 _ ha _ hb
  · intro v hv hvne
    by_cases ht : (x, y) ∈ v
    · let w := v.erase (x, y)
      have hw : w ⊆ u := subset_insert_iff.mp hv
      have he : v = insert (x, y) w := (insert_erase ht).symm
      rw [he, image_insert, image_insert, hcolor _ (image_mono _ hw), back_eq w hw]
    · exact h.2 v ((subset_insert_iff_of_notMem ht).mp hv) hvne

/-- A genuine embedding of colorings. -/
def Embeds (q : Coloring α) (r : Coloring β) (f : α → β) : Prop :=
  Injective f ∧ ∀ s : Finset α, s.Nonempty → q s = r (s.image f)

/-- Finite approximations ordered by inclusion. -/
abbrev Part (q : Coloring α) (r : Coloring β) := {u // Matches q r u}

/-- The demand that x occurs in the domain is cofinal. -/
def left (q : Coloring α) (hr : Rich r) (x : α) : Cofinal (Part q r) where
  carrier := {u | ∃ y, (x, y) ∈ u.val}
  isCofinal u := by
    obtain ⟨y, hy⟩ := u.property.extend hr x
    exact ⟨⟨_, hy⟩, ⟨y, mem_insert_self _ _⟩, subset_insert _ _⟩

/-- Ask for the reverse demand only when the source is rich. -/
def right (q : Coloring α) (r : Coloring β) (y : β) : Cofinal (Part q r) where
  carrier := {u | Rich q → ∃ x, (x, y) ∈ u.val}
  isCofinal u := by
    by_cases hq : Rich q
    · obtain ⟨x, hx⟩ := u.property.swap.extend hq y
      have hh : Matches q r (insert (x, y) u.val) := by
        simpa [image_image, Function.comp_def] using hx.swap
      exact ⟨⟨_, hh⟩, fun _ => ⟨x, mem_insert_self _ _⟩, subset_insert _ _⟩
    · exact ⟨u, fun h => (hq h).elim, le_rfl⟩

/-- Directedness gives simultaneous membership of finitely many prescribed pairs. -/
theorem together (I : Ideal (Part q r)) (f : α → β)
    (hf : ∀ x, ∃ u ∈ I, (x, f x) ∈ u.val) (s : Finset α) :
    ∃ u ∈ I, ∀ x ∈ s, (x, f x) ∈ u.val := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨u, hu⟩ := I.nonempty
    exact ⟨u, hu, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨u, hu, hus⟩ := ih
    obtain ⟨v, hv, hvx⟩ := hf x
    obtain ⟨w, hw, huw, hvw⟩ := I.directed _ hu _ hv
    refine ⟨w, hw, fun z hz => ?_⟩
    rcases mem_insert.mp hz with rfl | h
    · exact (show v.val ⊆ w.val from hvw) hvx
    · exact (show u.val ⊆ w.val from huw) (hus z h)

/-- Extend a finite matching to an embedding. If the source is also rich, the embedding
can be chosen to contain any given countable set in its range. -/
theorem Matches.complete [Countable α] [Countable β] (h : Matches q r u) (hr : Rich r) :
    ∃ f, Embeds q r f ∧ (∀ a ∈ u, f a.1 = a.2) ∧ (Rich q → Surjective f) := by
  classical
  cases nonempty_encodable (α ⊕ β)
  let p : Part q r := ⟨u, h⟩
  let demands : α ⊕ β → Cofinal (Part q r) := Sum.elim (left q hr) (right q r)
  let I := idealOfCofinals p demands
  have all (x : α) : ∃ y, ∃ v ∈ I, (x, y) ∈ v.val := by
    obtain ⟨v, ⟨y, hy⟩, hv⟩ := cofinal_meets_idealOfCofinals p demands (Sum.inl x)
    exact ⟨y, v, hv, hy⟩
  choose f hf using all
  have agrees (v : Part q r) (hv : v ∈ I) (a : α × β) (ha : a ∈ v.val) :
      f a.1 = a.2 := by
    obtain ⟨w, hw, hwx⟩ := hf a.1
    obtain ⟨z, _, hwz, hvz⟩ := I.directed _ hw _ hv
    exact (z.property.1 _ ((show w.val ⊆ z.val from hwz) hwx) a
      ((show v.val ⊆ z.val from hvz) ha)).mp rfl
  refine ⟨f, ⟨?_, ?_⟩, agrees p (mem_idealOfCofinals _ _), ?_⟩
  · intro x y he
    obtain ⟨w, _, hw⟩ := together I f hf {x, y}
    exact (w.property.1 _ (hw x (by simp)) _ (hw y (by simp))).mpr he
  · intro s hs
    obtain ⟨w, _, hw⟩ := together I f hf s
    have hsub : s.image (fun x => (x, f x)) ⊆ w.val := image_subset_iff.mpr hw
    simpa [image_image, Function.comp_def] using w.property.2 _ hsub (hs.image _)
  · intro hq y
    obtain ⟨v, hv, hvI⟩ := cofinal_meets_idealOfCofinals p demands (Sum.inr y)
    obtain ⟨x, hx⟩ := (show Rich q → ∃ x, (x, y) ∈ v.val from hv) hq
    exact ⟨x, agrees v hvI (x, y) hx⟩

/-- Embed any countable coloring into a rich countable one. -/
theorem Rich.universal [Countable α] [Countable β] (hr : Rich r) (q : Coloring α) :
    ∃ f, Embeds q r f := by
  have h : Matches q r ∅ := by
    refine ⟨by simp, fun v hv hne => ?_⟩
    exact (hne.ne_empty (subset_empty.mp hv)).elim
  obtain ⟨f, hf, _⟩ := h.complete hr
  exact ⟨f, hf⟩

/-- The equality pattern and the colors of the subtuples determine the orbit. -/
theorem Rich.homogeneous [Countable β] (hr : Rich r) {ι : Type} (s : Finset ι)
    (f g : ι → β) (he : ∀ i ∈ s, ∀ j ∈ s, f i = f j ↔ g i = g j)
    (hc : ∀ t ⊆ s, t.Nonempty → r (t.image f) = r (t.image g)) :
    ∃ e : β ≃ β, Embeds r r e ∧ ∀ i ∈ s, e (f i) = g i := by
  have h : Matches r r (s.image (fun i => (f i, g i))) := by
    constructor
    · intro a ha b hb
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
      exact he i hi j hj
    · intro u hu hne
      obtain ⟨t, ht, rfl⟩ := subset_image_iff.mp hu
      simpa [image_image, Function.comp_def] using hc t ht (image_nonempty.mp hne)
  obtain ⟨e, he, hfg, onto⟩ := h.complete hr
  exact ⟨Equiv.ofBijective e ⟨he.1, onto hr⟩, he, fun i hi =>
    hfg (f i, g i) (mem_image_of_mem _ hi)⟩

end Coloring

end P0154
