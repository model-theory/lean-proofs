module

public import Formalized.Common.AEC
public import Formalized.P0083.Invariance

/-!
# P0083: the class is an abstract elementary class

We show that the structures of `P0083.Frame`, with the relation of strong substructure defined
there, form an abstract elementary class `P0083.aec Λ`. If there are at most `|Λ|` kinds, then its
Löwenheim–Skolem number is at most `|Λ|` (`P0083.LS_aec_le`).
-/

@[expose] public section

universe u

namespace P0083

open FirstOrder FirstOrder.Language Cardinal
open scoped symmDiff

variable {Λ : Type u} [HasKinds Λ] [DecidableEq Λ] {N : Type u} [(Lang Λ).Structure N]
  {S T U : (Lang Λ).Substructure N}

/-! ### Order and coherence -/

/-- A substructure of a frame is a frame if it contains columns with all marks and indices, and
readings with all rows and marks. -/
theorem FrameOn.of_le (hT : FrameOn T) (h : S ≤ T)
    (hc : ∀ a ∈ S, ∀ ν, Is Λ (.mark ν) a → ∀ u, ∃ i ∈ S, IsCol Λ i a u)
    (hr : ∀ x ∈ S, Is Λ .row x → ∀ a ∈ S, ∀ ν, Is Λ (.mark ν) a → ∃ e ∈ S, IsRd Λ e x a) :
    FrameOn S where
  sort x hx := hT.sort x (h hx)
  markOf_col i hi := hT.markOf_col i (h hi)
  markOf_rd e he := hT.markOf_rd e (h he)
  rowOf_rd e he := hT.rowOf_rd e (h he)
  markOf_mark a ha := hT.markOf_mark a (h ha)
  markOf_row x hx := hT.markOf_row x (h hx)
  rowOf_eq x hx := hT.rowOf_eq x (h hx)
  act_eq x hx := hT.act_eq x (h hx)
  act_rd e he := hT.act_rd e (h he)
  act_act e he := hT.act_act e (h he)
  act_free e he := hT.act_free e (h he)
  act_trans x a e he e' he' := hT.act_trans x a e (h he) e' (h he')
  exists_col := hc
  exists_rd := hr
  val_dom e he i hi := hT.val_dom e (h he) i (h hi)
  val_act e he i hi := hT.val_act e (h he) i (h hi)

/-- A frame inside of a member of the class is a member of the class. -/
theorem MemOn.of_le (hT : MemOn T) (h : S ≤ T) (hS : FrameOn S) : MemOn S := by
  obtain ⟨hF, R, Q, hP⟩ := hT
  refine ⟨hS, R ∩ S, Q, Set.inter_subset_right, fun x hx hr a ha ν hν => ?_, fun i hi a u hc => ?_,
    fun a ha a' ha' ν hν hν' hne => ?_⟩
  · obtain ⟨e, he, hr'⟩ := hP.exists_rd x (h hx) hr a (h ha) ν hν
    exact ⟨e, ⟨he, hS.rd_mem hF h hx hr ha hν (hP.subset he) hr'⟩, hr'⟩
  · refine (hP.finite i (h hi) a u hc).subset ?_
    rintro x ⟨e, he, hr⟩
    exact ⟨e, he.1, hr⟩
  · refine (Cardinal.mk_le_mk_of_subset ?_).trans (hP.small a (h ha) a' (h ha') ν hν hν' hne)
    rintro x ⟨⟨e, he, hr⟩, e', he', hr'⟩
    exact ⟨⟨e, he.1, hr⟩, e', he'.1, hr'⟩

theorem StrongOn.memOn_left (h : StrongOn S T) : MemOn S := h.mem.of_le h.le h.frame

theorem StrongOn.refl (h : MemOn T) : StrongOn T T where
  le := le_rfl
  mem := h
  frame := h.1
  const _ hx hx' := absurd hx hx'
  sel _ hx hx' := absurd hx hx'

/-- If a row has a reading at `a` that is constant on `T`, and selects the mark `a` of `S ≤ T`, then
it also selects the mark `a` of `T`. -/
theorem SelIn.of_const [Infinite Λ] (hU : FrameOn U) (hS : FrameOn S) (h : S ≤ T) (hTU : T ≤ U)
    {x a : N} {ν : Kind Λ} (ha : a ∈ S) (hν : Is Λ (.mark ν) a)
    (hc : ∃ e ∈ U, IsRd Λ e x a ∧ ∃ b : Prop, ∀ i ∈ T, ∀ u, IsCol Λ i a u → (Val Λ e i ↔ b))
    (hs : SelIn U S x a) : SelIn U T x a := by
  obtain ⟨e, he, hr', hv⟩ := hs
  obtain ⟨e₀, he₀, h₀, b, hb⟩ := hc
  obtain ⟨hbt, rfl⟩ := hU.const_unique hS (h.trans hTU) ha hν he he₀ hr' h₀
    (b := True) (fun i hi u hi' => iff_true_intro (hv i hi u hi'))
    fun i hi u hi' => hb i (h hi) u hi'
  exact ⟨e, he, hr', fun i hi u hi' => (hb i hi u hi').2 (hbt.1 trivial)⟩

/-- If `x` is new over `T` and selects the mark `a` of `S ≤ T` for `S`, then it selects `a` also for
`T`. (The converse is clear.) -/
theorem StrongOn.selIn_mono [Infinite Λ] (hTU : StrongOn T U) (hS : FrameOn S) (h : S ≤ T)
    {x a : N} {ν : Kind Λ} (hx : x ∈ U) (hxT : x ∉ T) (hr : Is Λ .row x) (ha : a ∈ S)
    (hν : Is Λ (.mark ν) a) (hs : SelIn U S x a) : SelIn U T x a :=
  hs.of_const hTU.mem.1 hS h hTU.le ha hν (hTU.const x hx hxT hr a (h ha) ν hν)

theorem StrongOn.trans [Infinite Λ] (h₁ : StrongOn S T) (h₂ : StrongOn T U) : StrongOn S U where
  le := h₁.le.trans h₂.le
  mem := h₂.mem
  frame := h₁.frame
  const x hx hxS hr a ha ν hν := by
    by_cases hxT : x ∈ T
    · obtain ⟨e, he, h⟩ := h₁.const x hxT hxS hr a ha ν hν
      exact ⟨e, h₂.le he, h⟩
    · obtain ⟨e, he, hr', b, hb⟩ := h₂.const x hx hxT hr a (h₁.le ha) ν hν
      exact ⟨e, he, hr', b, fun i hi => hb i (h₁.le hi)⟩
  sel x hx hxS hr ν a ha a' ha' hν hν' hs hs' := by
    by_cases hxT : x ∈ T
    · have key : ∀ b ∈ S, Is Λ (.mark ν) b → SelIn U S x b → SelIn T S x b := by
        rintro b hb hν ⟨e, he, hr', hv⟩
        exact ⟨e, h₂.frame.rd_mem h₂.mem.1 h₂.le hxT hr (h₁.le hb) hν he hr', hr', hv⟩
      exact h₁.sel x hxT hxS hr ν a ha a' ha' hν hν' (key a ha hν hs) (key a' ha' hν' hs')
    · exact h₂.sel x hx hxT hr ν a (h₁.le ha) a' (h₁.le ha') hν hν'
        (h₂.selIn_mono h₁.frame h₁.le hx hxT hr ha hν hs)
        (h₂.selIn_mono h₁.frame h₁.le hx hxT hr ha' hν' hs')

theorem StrongOn.coherence (h : S ≤ T) (h₁ : StrongOn S U) (h₂ : StrongOn T U) : StrongOn S T where
  le := h
  mem := h₂.memOn_left
  frame := h₁.frame
  const x hx hxS hr a ha ν hν := by
    obtain ⟨e, he, hr', hb⟩ := h₁.const x (h₂.le hx) hxS hr a ha ν hν
    exact ⟨e, h₂.frame.rd_mem h₂.mem.1 h₂.le hx hr (h ha) hν he hr', hr', hb⟩
  sel x hx hxS hr ν a ha a' ha' hν hν' hs hs' := by
    have key : ∀ b, SelIn T S x b → SelIn U S x b := by
      rintro b ⟨e, he, h⟩
      exact ⟨e, h₂.le he, h⟩
    exact h₁.sel x (h₂.le hx) hxS hr ν a ha a' ha' hν hν' (key a hs) (key a' hs')

/-! ### Unions of chains -/

omit [HasKinds Λ] [DecidableEq Λ] in
theorem mk_iUnion_finite_le [Infinite Λ] {α : Type u} {f : Λ → Set α} (hf : ∀ u, (f u).Finite) :
    #(⋃ u, f u) ≤ #Λ := by
  refine (Cardinal.mk_iUnion_le f).trans ?_
  refine (mul_le_mul_right (ciSup_le' fun u => (hf u).mk_lt_aleph0.le) _).trans ?_
  rw [Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk Λ)]

/-- The finite differences between two columns, for a member of the class. -/
theorem MemOn.finite_dif (hT : MemOn T) {i t a : N} {u : Λ} (hi : i ∈ T) (ht : t ∈ T)
    (hi' : IsCol Λ i a u) (ht' : IsCol Λ t a u) :
    {x | ∃ e ∈ T, IsRd Λ e x a ∧ ¬ (Val Λ e i ↔ Val Λ e t)}.Finite := by
  obtain ⟨hF, R, Q, hP⟩ := hT
  refine ((hP.finite i hi a u hi').union (hP.finite t ht a u ht')).subset ?_
  rintro x ⟨e, heT, he, hv⟩
  obtain ⟨ν, hν⟩ := hF.exists_kind_of_isRd heT he
  have hx : x ∈ T := he.2.1 ▸ rowOf_mem heT
  have ha : a ∈ T := hi'.2 ▸ markOf_mem hi
  obtain ⟨e₀, he₀, h₀⟩ := hP.exists_rd x hx (hF.isRow_of_isRd heT he) a ha ν hν
  rw [hF.val_congr heT (hP.subset he₀) hi ht he h₀ hi' ht'] at hv
  by_cases h : Val Λ e₀ i ↔ e₀ ∈ Q
  · exact .inr ⟨e₀, he₀, h₀, fun h' => hv (h.trans h'.symm)⟩
  · exact .inl ⟨e₀, he₀, h₀, h⟩

/-- For two presentations of the same mark, there are at most `|Λ|` rows at which the first one
prescribes the value `1` and the second one prescribes the value `0`. -/
theorem mk_disagree_le [Infinite Λ] (hU : FrameOn U) (hS : FrameOn S) (h : S ≤ U) {a : N}
    {ν : Kind Λ} (ha : a ∈ S) (hν : Is Λ (.mark ν) a) {R Q R' Q' : Set N} (hR : R ⊆ U)
    (hR' : R' ⊆ U)
    (hf : ∀ i ∈ S, ∀ u, IsCol Λ i a u → {x | ∃ e ∈ R, IsRd Λ e x a ∧ ¬ (Val Λ e i ↔ e ∈ Q)}.Finite)
    (hf' : ∀ i ∈ S, ∀ u, IsCol Λ i a u →
      {x | ∃ e ∈ R', IsRd Λ e x a ∧ ¬ (Val Λ e i ↔ e ∈ Q')}.Finite) :
    #{x | (∃ e ∈ R, e ∈ Q ∧ IsRd Λ e x a) ∧ ∃ e ∈ R', e ∉ Q' ∧ IsRd Λ e x a} ≤ #Λ := by
  choose t htS ht using hS.exists_col a ha ν hν
  refine (Cardinal.mk_le_mk_of_subset ?_).trans (mk_iUnion_finite_le (Λ := Λ)
    fun u => (hf (t u) (htS u) u (ht u)).union (hf' (t u) (htS u) u (ht u)))
  rintro x ⟨⟨e, he, hq, hr⟩, e', he', hq', hr'⟩
  by_contra hx
  simp only [Set.mem_iUnion, not_exists] at hx
  obtain ⟨D, rfl⟩ := hU.act_trans x a e (hR he) e' (hR' he') hr hr'
  obtain ⟨u, hu⟩ := exists_not_gam D
  have h1 : Val Λ e (t u) := by
    by_contra hv
    exact hx u (.inl ⟨e, he, hr, fun h => hv (h.2 hq)⟩)
  have h2 : Val Λ (act D e) (t u) := by
    rw [hU.val_act e (hR he) (t u) (h (htS u)) x a u hr (ht u) D]
    exact .inl ⟨h1, hu⟩
  exact hx u (.inr ⟨act D e, he', hr', fun h => hq' (h.1 h2)⟩)

section Chain

variable {ι : Type u} [LinearOrder ι] [Nonempty ι] {S : ι → (Lang Λ).Substructure N}

omit [DecidableEq Λ] in
theorem mem_iSup_iff (hmono : Monotone S) {x : N} : x ∈ (⨆ i, S i) ↔ ∃ i, x ∈ S i :=
  Substructure.mem_iSup_of_directed hmono.directed_le

/-- The union of a chain of frames is a frame. -/
theorem frameOn_iSup (hmono : Monotone S) (hF : ∀ i, FrameOn (S i)) : FrameOn (⨆ i, S i) := by
  have mem : ∀ {i : ι} {x : N}, x ∈ S i → x ∈ ⨆ i, S i := fun h => (mem_iSup_iff hmono).2 ⟨_, h⟩
  have mem₁ : ∀ {x : N}, x ∈ (⨆ i, S i) → ∃ i, x ∈ S i := fun h => (mem_iSup_iff hmono).1 h
  have mem₂ : ∀ {x y : N}, x ∈ (⨆ i, S i) → y ∈ (⨆ i, S i) → ∃ i, x ∈ S i ∧ y ∈ S i := by
    intro x y hx hy
    obtain ⟨i, hi⟩ := mem₁ hx
    obtain ⟨j, hj⟩ := mem₁ hy
    exact ⟨max i j, hmono (le_max_left i j) hi, hmono (le_max_right i j) hj⟩
  refine ⟨fun x hx => ?_, fun i hi => ?_, fun e he => ?_, fun e he => ?_, fun a ha => ?_,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun e he => ?_, fun e he => ?_,
    fun e he => ?_, fun x a e he e' he' => ?_, fun a ha ν hν u => ?_, fun x hx hr a ha ν hν => ?_,
    fun e he i hi => ?_, fun e he i hi => ?_⟩
  · obtain ⟨j, hj⟩ := mem₁ hx
    exact (hF j).sort x hj
  · obtain ⟨j, hj⟩ := mem₁ hi
    exact (hF j).markOf_col i hj
  · obtain ⟨j, hj⟩ := mem₁ he
    exact (hF j).markOf_rd e hj
  · obtain ⟨j, hj⟩ := mem₁ he
    exact (hF j).rowOf_rd e hj
  · obtain ⟨j, hj⟩ := mem₁ ha
    exact (hF j).markOf_mark a hj
  · obtain ⟨j, hj⟩ := mem₁ hx
    exact (hF j).markOf_row x hj
  · obtain ⟨j, hj⟩ := mem₁ hx
    exact (hF j).rowOf_eq x hj
  · obtain ⟨j, hj⟩ := mem₁ hx
    exact (hF j).act_eq x hj
  · obtain ⟨j, hj⟩ := mem₁ he
    exact (hF j).act_rd e hj
  · obtain ⟨j, hj⟩ := mem₁ he
    exact (hF j).act_act e hj
  · obtain ⟨j, hj⟩ := mem₁ he
    exact (hF j).act_free e hj
  · obtain ⟨j, hj, hj'⟩ := mem₂ he he'
    exact (hF j).act_trans x a e hj e' hj'
  · obtain ⟨j, hj⟩ := mem₁ ha
    obtain ⟨i, hi, hc⟩ := (hF j).exists_col a hj ν hν u
    exact ⟨i, mem hi, hc⟩
  · obtain ⟨j, hj, hj'⟩ := mem₂ hx ha
    obtain ⟨e, he, hr'⟩ := (hF j).exists_rd x hj hr a hj' ν hν
    exact ⟨e, mem he, hr'⟩
  · obtain ⟨j, hj, hj'⟩ := mem₂ he hi
    exact (hF j).val_dom e hj i hj'
  · obtain ⟨j, hj, hj'⟩ := mem₂ he hi
    exact (hF j).val_act e hj i hj'

theorem StrongOn.iSup_left [Infinite Λ] (hmono : Monotone S) (hS : ∀ i, StrongOn (S i) U) :
    StrongOn (⨆ i, S i) U where
  le := iSup_le fun i => (hS i).le
  mem := (hS (Classical.arbitrary ι)).mem
  frame := frameOn_iSup hmono fun i => (hS i).frame
  const x hx hxS hr a ha ν hν := by
    have hx' : ∀ i, x ∉ S i := fun i h => hxS ((mem_iSup_iff hmono).2 ⟨i, h⟩)
    obtain ⟨j, hj⟩ := (mem_iSup_iff hmono).1 ha
    obtain ⟨e, he, hr', b, hb⟩ := (hS j).const x hx (hx' j) hr a hj ν hν
    refine ⟨e, he, hr', b, fun t ht u hc => ?_⟩
    obtain ⟨k, hk⟩ := (mem_iSup_iff hmono).1 ht
    have hjm : S j ≤ S (max j k) := hmono (le_max_left j k)
    obtain ⟨e', he', hr'', b', hb'⟩ := (hS (max j k)).const x hx (hx' _) hr a (hjm hj) ν hν
    obtain ⟨hbb, rfl⟩ := (hS j).mem.1.const_unique (hS j).frame (hS j).le hj hν he he' hr' hr'' hb
      fun i hi => hb' i (hjm hi)
    exact (hb' t (hmono (le_max_right j k) hk) u hc).trans hbb.symm
  sel x hx hxS hr ν a ha a' ha' hν hν' hs hs' := by
    obtain ⟨j, hj⟩ := (mem_iSup_iff hmono).1 ha
    obtain ⟨k, hk⟩ := (mem_iSup_iff hmono).1 ha'
    have key : ∀ b, SelIn U (⨆ i, S i) x b → SelIn U (S (max j k)) x b := by
      rintro b ⟨e, he, hr', hv⟩
      exact ⟨e, he, hr', fun i hi => hv i ((mem_iSup_iff hmono).2 ⟨_, hi⟩)⟩
    exact (hS (max j k)).sel x hx (fun h => hxS ((mem_iSup_iff hmono).2 ⟨_, h⟩)) hr ν a
      (hmono (le_max_left j k) hj) a' (hmono (le_max_right j k) hk) hν hν' (key a hs) (key a' hs')

/-- The union of a chain is a strong extension of all members of the chain. -/
theorem StrongOn.iSup_of_chain [Infinite Λ] (hmono : Monotone S)
    (hS : ∀ i j, i ≤ j → StrongOn (S i) (S j)) (i : ι) : StrongOn (S i) (⨆ i, S i) := by
  set U := ⨆ i, S i with hUdef
  have mem : ∀ {i : ι} {x : N}, x ∈ S i → x ∈ U := fun h => (mem_iSup_iff hmono).2 ⟨_, h⟩
  have hle : ∀ i, S i ≤ U := fun i x hx => mem hx
  have hU : FrameOn U := frameOn_iSup hmono fun i => (hS i i le_rfl).frame
  -- A row that is new over `S i` lies in some `S j` with `i ≤ j`.
  have hnew : ∀ {i : ι} {x : N}, x ∈ U → x ∉ S i → ∃ j, i ≤ j ∧ x ∈ S j := by
    intro i x hx hxi
    obtain ⟨j, hj⟩ := (mem_iSup_iff hmono).1 hx
    exact ⟨j, le_of_not_ge fun h => hxi (hmono h hj), hj⟩
  have hconst : ∀ i, ∀ x ∈ U, x ∉ S i → Is Λ .row x → ∀ a ∈ S i, ∀ ν, Is Λ (.mark ν) a →
      ∃ e ∈ U, IsRd Λ e x a ∧ ∃ b : Prop, ∀ t ∈ S i, ∀ u, IsCol Λ t a u → (Val Λ e t ↔ b) := by
    intro i x hx hxi hr a ha ν hν
    obtain ⟨j, hij, hj⟩ := hnew hx hxi
    obtain ⟨e, he, h⟩ := (hS i j hij).const x hj hxi hr a ha ν hν
    exact ⟨e, mem he, h⟩
  have hsel : ∀ i, ∀ x ∈ U, x ∉ S i → Is Λ .row x → ∀ ν, ∀ a ∈ S i, ∀ a' ∈ S i,
      Is Λ (.mark ν) a → Is Λ (.mark ν) a' → SelIn U (S i) x a → SelIn U (S i) x a' →
      a = a' := by
    intro i x hx hxi hr ν a ha a' ha' hν hν' hs hs'
    obtain ⟨j, hij, hj⟩ := hnew hx hxi
    have key : ∀ b ∈ S i, Is Λ (.mark ν) b → SelIn U (S i) x b → SelIn (S j) (S i) x b := by
      rintro b hb hν ⟨e, he, hr', hv⟩
      exact ⟨e, (hS j j le_rfl).frame.rd_mem hU (hle j) hj hr (hmono hij hb) hν he hr', hr', hv⟩
    exact (hS i j hij).sel x hj hxi hr ν a ha a' ha' hν hν' (key a ha hν hs) (key a' ha' hν' hs')
  refine ⟨hle i, ?_, (hS i i le_rfl).frame, hconst i, hsel i⟩
  -- It remains to find a presentation of the union.
  choose R' Q' hP using fun i => (hS i i le_rfl).mem.2
  have hα : ∃ α : N → ι, ∀ a ∈ U, a ∈ S (α a) := by
    choose α hα using fun a : N => (by
      by_cases ha : a ∈ U
      · obtain ⟨i, hi⟩ := (mem_iSup_iff hmono).1 ha
        exact ⟨i, fun _ => hi⟩
      · exact ⟨Classical.arbitrary ι, fun h => absurd h ha⟩ : ∃ i, a ∈ U → a ∈ S i)
    exact ⟨α, hα⟩
  obtain ⟨α, hα⟩ := hα
  let R : Set N := {e | e ∈ U ∧ Is Λ .rd e ∧
    (rowOf Λ e ∈ S (α (markOf Λ e)) → e ∈ R' (α (markOf Λ e))) ∧
    (rowOf Λ e ∉ S (α (markOf Λ e)) → ∃ b : Prop, ∀ t ∈ S (α (markOf Λ e)), ∀ u,
      IsCol Λ t (markOf Λ e) u → (Val Λ e t ↔ b))}
  let Q : Set N := {e | (rowOf Λ e ∈ S (α (markOf Λ e)) → e ∈ Q' (α (markOf Λ e))) ∧
    (rowOf Λ e ∉ S (α (markOf Λ e)) → ∀ t ∈ S (α (markOf Λ e)), ∀ u,
      IsCol Λ t (markOf Λ e) u → Val Λ e t)}
  have hRold : ∀ {e x a : N}, IsRd Λ e x a → x ∈ S (α a) → (e ∈ R ↔ e ∈ R' (α a)) := by
    rintro e x a ⟨h1, rfl, rfl⟩ hx
    exact ⟨fun h => h.2.2.1 hx, fun h => ⟨hle _ ((hP _).subset h), h1, fun _ => h,
      fun h' => absurd hx h'⟩⟩
  have hQold : ∀ {e x a : N}, IsRd Λ e x a → x ∈ S (α a) → (e ∈ Q ↔ e ∈ Q' (α a)) := by
    rintro e x a ⟨h1, rfl, rfl⟩ hx
    exact ⟨fun h => h.1 hx, fun h => ⟨fun _ => h, fun h' => absurd hx h'⟩⟩
  have hRnew : ∀ {e x a : N}, IsRd Λ e x a → x ∉ S (α a) → (e ∈ R ↔ e ∈ U ∧ ∃ b : Prop,
      ∀ t ∈ S (α a), ∀ u, IsCol Λ t a u → (Val Λ e t ↔ b)) := by
    rintro e x a ⟨h1, rfl, rfl⟩ hx
    exact ⟨fun h => ⟨h.1, h.2.2.2 hx⟩, fun h => ⟨h.1, h1, fun h' => absurd h' hx, fun _ => h.2⟩⟩
  have hQnew : ∀ {e x a : N}, IsRd Λ e x a → x ∉ S (α a) → (e ∈ Q ↔
      ∀ t ∈ S (α a), ∀ u, IsCol Λ t a u → Val Λ e t) := by
    rintro e x a ⟨h1, rfl, rfl⟩ hx
    exact ⟨fun h => h.2 hx, fun h => ⟨fun h' => absurd h' hx, fun _ => h⟩⟩
  have hRU : R ⊆ U := fun e he => he.1
  have hfin : ∀ i ∈ U, ∀ a u, IsCol Λ i a u →
      {x | ∃ e ∈ R, IsRd Λ e x a ∧ ¬ (Val Λ e i ↔ e ∈ Q)}.Finite := by
    intro i hi a u hc
    have ha : a ∈ U := hc.2 ▸ markOf_mem hi
    obtain ⟨ν, hν⟩ := hU.exists_kind_of_isCol hi hc
    obtain ⟨t, ht, htc⟩ := (hS (α a) _ le_rfl).frame.exists_col a (hα a ha) ν hν u
    have hdif : {x | ∃ e ∈ U, IsRd Λ e x a ∧ ¬ (Val Λ e i ↔ Val Λ e t)}.Finite := by
      obtain ⟨k, hk⟩ := (mem_iSup_iff hmono).1 hi
      have hiβ : i ∈ S (max (α a) k) := hmono (le_max_right _ _) hk
      have htβ : t ∈ S (max (α a) k) := hmono (le_max_left _ _) ht
      refine ((hS _ _ le_rfl).mem.finite_dif hiβ htβ hc htc).subset ?_
      rintro x ⟨e, he, hr, hv⟩
      have hx : x ∈ U := hr.2.1 ▸ rowOf_mem he
      have hrow := hU.isRow_of_isRd he hr
      have haβ : a ∈ S (max (α a) k) := hmono (le_max_left _ _) (hα a ha)
      have hxβ : x ∈ S (max (α a) k) := by
        by_contra hxβ
        obtain ⟨e₀, he₀, h₀, b, hb⟩ := hconst _ x hx hxβ hrow a haβ ν hν
        rw [hU.val_congr he he₀ hi (hle _ ht) hr h₀ hc htc] at hv
        exact hv ((hb i hiβ u hc).trans (hb t htβ u htc).symm)
      exact ⟨e, (hS _ _ le_rfl).frame.rd_mem hU (hle _) hxβ hrow haβ hν he hr, hr, hv⟩
    refine (hdif.union ((hP (α a)).finite t ht a u htc)).subset ?_
    rintro x ⟨e, he, hr, hv⟩
    by_cases h : Val Λ e i ↔ Val Λ e t
    · have hv' : ¬ (Val Λ e t ↔ e ∈ Q) := fun h' => hv (h.trans h')
      by_cases hx : x ∈ S (α a)
      · exact .inr ⟨e, (hRold hr hx).1 he, hr, fun h' => hv' (h'.trans (hQold hr hx).symm)⟩
      · obtain ⟨-, b, hb⟩ := (hRnew hr hx).1 he
        refine absurd ?_ hv'
        rw [hQnew hr hx]
        exact ⟨fun h1 t' ht' u' hc' => (hb t' ht' u' hc').2 ((hb t ht u htc).1 h1),
          fun h1 => h1 t ht u htc⟩
    · exact .inl ⟨e, hRU he, hr, h⟩
  refine ⟨hU, R, Q, hRU, fun x hx hr a ha ν hν => ?_, hfin, fun a ha a' ha' ν hν hν' hne => ?_⟩
  · by_cases hxa : x ∈ S (α a)
    · obtain ⟨e, he, hr'⟩ := (hP (α a)).exists_rd x hxa hr a (hα a ha) ν hν
      exact ⟨e, (hRold hr' hxa).2 he, hr'⟩
    · obtain ⟨e, he, hr', hb⟩ := hconst (α a) x hx hxa hr a (hα a ha) ν hν
      exact ⟨e, (hRnew hr' hxa).2 ⟨he, hb⟩, hr'⟩
  · set β := max (α a) (α a') with hβ
    have haβ : a ∈ S β := hmono (le_max_left _ _) (hα a ha)
    have haβ' : a' ∈ S β := hmono (le_max_right _ _) (hα a' ha')
    have hFβ : FrameOn (S β) := (hS β β le_rfl).frame
    have hRβ : R' β ⊆ U := fun e he => hle β ((hP β).subset he)
    have hC := mk_disagree_le hU hFβ (hle β) haβ hν hRU hRβ
      (fun i hi u hc => hfin i (hle β hi) a u hc) fun i hi u hc => (hP β).finite i hi a u hc
    have hC' := mk_disagree_le hU hFβ (hle β) haβ' hν' hRU hRβ
      (fun i hi u hc => hfin i (hle β hi) a' u hc) fun i hi u hc => (hP β).finite i hi a' u hc
    have h0 := Cardinal.add_eq_self (Cardinal.aleph0_le_mk Λ)
    refine (Cardinal.mk_le_mk_of_subset ?_).trans ((Cardinal.mk_union_le _ _).trans
      ((add_le_add ((hP β).small a haβ a' haβ' ν hν hν' hne)
        ((Cardinal.mk_union_le _ _).trans (add_le_add hC hC'))).trans (by rw [h0, h0])))
    rintro x ⟨⟨e, he, hq, hr⟩, e', he', hq', hr'⟩
    have hrow := hU.isRow_of_isRd (hRU he) hr
    have hxU : x ∈ U := hr.2.1 ▸ rowOf_mem (hRU he)
    -- A row outside of `S β` that "should be `1`" at a mark selects this mark.
    have key : ∀ {b e : N}, b ∈ S (α b) → S (α b) ≤ S β → Is Λ (.mark ν) b → e ∈ R → e ∈ Q →
        IsRd Λ e x b → x ∉ S β → SelIn U (S β) x b := by
      intro b e hb hbβ hνb he hq hr hxβ
      have hxb : x ∉ S (α b) := fun h => hxβ (hbβ h)
      exact SelIn.of_const hU (hS _ _ le_rfl).frame hbβ (hle β) hb hνb
        (hconst β x hxU hxβ hrow b (hbβ hb) ν hνb) ⟨e, hRU he, hr, (hQnew hr hxb).1 hq⟩
    have hxβ : x ∈ S β := by
      by_contra hxβ
      exact hne (hsel β x hxU hxβ hrow ν a haβ a' haβ' hν hν'
        (key (hα a ha) (hmono (le_max_left _ _)) hν he hq hr hxβ)
        (key (hα a' ha') (hmono (le_max_right _ _)) hν' he' hq' hr' hxβ))
    obtain ⟨e₁, he₁, h₁⟩ := (hP β).exists_rd x hxβ hrow a haβ ν hν
    obtain ⟨e₁', he₁', h₁'⟩ := (hP β).exists_rd x hxβ hrow a' haβ' ν hν'
    by_cases hq₁ : e₁ ∈ Q' β
    · by_cases hq₁' : e₁' ∈ Q' β
      · exact .inl ⟨⟨e₁, he₁, hq₁, h₁⟩, e₁', he₁', hq₁', h₁'⟩
      · exact .inr (.inr ⟨⟨e', he', hq', hr'⟩, e₁', he₁', hq₁', h₁'⟩)
    · exact .inr (.inl ⟨⟨e, he, hq, hr⟩, e₁, he₁, hq₁, h₁⟩)

end Chain

/-! ### The Löwenheim–Skolem axiom -/

section LowenheimSkolem

/-- Function symbols for a family of binary operations. -/
inductive BinFunc (J : Type u) : ℕ → Type u
  | op (j : J) : BinFunc J 2

/-- Every set is contained in a set that is closed under a given family of binary operations, and
that is not much larger. -/
theorem exists_closed {J α : Type u} (G : J → α → α → α) (Z : Set α) :
    ∃ T : Set α, Z ⊆ T ∧ (∀ j, ∀ x ∈ T, ∀ y ∈ T, G j x y ∈ T) ∧ #T ≤ max ℵ₀ (#Z + #J) := by
  let L : Language.{u, 0} := ⟨BinFunc J, fun _ => Empty⟩
  let _ : L.Structure α :=
    { funMap := fun {n} (f : BinFunc J n) v => match n, f, v with
        | _, .op j, v => G j (v 0) (v 1)
      RelMap := fun r => r.elim }
  refine ⟨Substructure.closure L Z, Substructure.subset_closure, fun j x hx y hy => ?_, ?_⟩
  · refine (Substructure.closure L Z).fun_mem (BinFunc.op j : L.Functions 2) ![x, y] fun i => ?_
    match i with
    | 0 => exact hx
    | 1 => exact hy
  · have h1 := Substructure.lift_card_closure_le (L := L) (s := Z)
    have h2 : #(Σ n, L.Functions n) = #J := by
      refine Cardinal.mk_congr
        ⟨fun f => match f with | ⟨_, .op j⟩ => j, fun j => ⟨2, .op j⟩, ?_, ?_⟩
      · rintro ⟨_, ⟨j⟩⟩
        rfl
      · intro j
        rfl
    rw [h2] at h1
    simpa using h1

omit [HasKinds Λ] [DecidableEq Λ] in
theorem exists_enum {α : Type u} {A : Set α} (hA : #A ≤ #Λ) (x₀ : α) :
    ∃ g : Λ → α, A ⊆ Set.range g := by
  obtain ⟨ι⟩ := (Cardinal.le_def _ _).1 hA
  exact ⟨Function.extend ι (fun a => (a : α)) fun _ => x₀, fun a ha =>
    ⟨ι ⟨a, ha⟩, ι.injective.extend_apply _ _ _⟩⟩

theorem exists_strong [Infinite Λ] (h : Mem Λ N) (Z : Set N) :
    ∃ S : (Lang Λ).Substructure N, Z ⊆ S ∧ Strong S ∧ #S ≤ #Z + #Λ := by
  obtain ⟨hF, R, Q, hP⟩ := id h
  have h0 := Cardinal.aleph0_le_mk Λ
  -- The operations under which the substructure has to be closed.
  have hcol : ∀ (a : N) (u : Λ), ∃ i, ∀ ν, Is Λ (.mark ν) a → IsCol Λ i a u := by
    intro a u
    by_cases ha : ∃ ν, Is Λ (.mark ν) a
    · obtain ⟨ν, hν⟩ := ha
      obtain ⟨i, -, hi⟩ := hF.exists_col a trivial ν hν u
      exact ⟨i, fun _ _ => hi⟩
    · exact ⟨a, fun ν hν => absurd ⟨ν, hν⟩ ha⟩
  have hrd : ∀ x a : N, ∃ e, Is Λ .row x → ∀ ν, Is Λ (.mark ν) a → e ∈ R ∧ IsRd Λ e x a := by
    intro x a
    by_cases ha : Is Λ .row x ∧ ∃ ν, Is Λ (.mark ν) a
    · obtain ⟨hx, ν, hν⟩ := ha
      obtain ⟨e, he, hr⟩ := hP.exists_rd x trivial hx a trivial ν hν
      exact ⟨e, fun _ _ _ => ⟨he, hr⟩⟩
    · exact ⟨a, fun hx ν hν => absurd ⟨hx, ν, hν⟩ ha⟩
  have hexc : ∀ i : N, ∃ g : Λ → N, ∀ a u, IsCol Λ i a u →
      {x | ∃ e ∈ R, IsRd Λ e x a ∧ ¬ (Val Λ e i ↔ e ∈ Q)} ⊆ Set.range g := by
    intro i
    by_cases hi : ∃ a u, IsCol Λ i a u
    · obtain ⟨a, u, hc⟩ := hi
      obtain ⟨g, hg⟩ := exists_enum (Λ := Λ)
        ((hP.finite i trivial a u hc).mk_lt_aleph0.le.trans h0) i
      refine ⟨g, fun a' u' hc' => ?_⟩
      rwa [hc'.2.symm.trans hc.2]
    · exact ⟨fun _ => i, fun a u hc => absurd ⟨a, u, hc⟩ hi⟩
  have hsh : ∀ a a' : N, ∃ g : Λ → N, ∀ ν, Is Λ (.mark ν) a → Is Λ (.mark ν) a' → a ≠ a' →
      {x | (∃ e ∈ R, e ∈ Q ∧ IsRd Λ e x a) ∧ ∃ e ∈ R, e ∈ Q ∧ IsRd Λ e x a'} ⊆ Set.range g := by
    intro a a'
    by_cases ha : ∃ ν, Is Λ (.mark ν) a ∧ Is Λ (.mark ν) a' ∧ a ≠ a'
    · obtain ⟨ν, hν, hν', hne⟩ := ha
      obtain ⟨g, hg⟩ := exists_enum (hP.small a trivial a' trivial ν hν hν' hne) a
      exact ⟨g, fun _ _ _ _ => hg⟩
    · exact ⟨fun _ => a, fun ν hν hν' hne => absurd ⟨ν, hν, hν', hne⟩ ha⟩
  choose col hcol using hcol
  choose rd hrd using hrd
  choose exc hexc using hexc
  choose sh hsh using hsh
  let G : ℕ × Finset Λ × Λ → N → N → N
    | (0, _, _), x, _ => markOf Λ x
    | (1, _, _), x, _ => rowOf Λ x
    | (2, D, _), x, _ => act D x
    | (3, _, u), x, _ => col x u
    | (4, _, _), x, y => rd x y
    | (5, _, v), x, _ => exc x v
    | (_, _, v), x, y => sh x y v
  obtain ⟨T, hZ, hT, hcard⟩ := exists_closed G Z
  obtain ⟨u₀⟩ : Nonempty Λ := inferInstance
  let S : (Lang Λ).Substructure N :=
    { carrier := T
      fun_mem := by
        rintro _ (_ | _ | D) v hv
        · exact (funMap_markOf (Λ := Λ) v).symm ▸ hT (0, ∅, u₀) _ (hv 0) _ (hv 0)
        · exact (funMap_rowOf (Λ := Λ) v).symm ▸ hT (1, ∅, u₀) _ (hv 0) _ (hv 0)
        · exact (funMap_act D v).symm ▸ hT (2, D, u₀) _ (hv 0) _ (hv 0) }
  have hFS : FrameOn S := hF.of_le le_top
    (fun a ha ν hν u => ⟨col a u, hT (3, ∅, u) a ha a ha, hcol a u ν hν⟩)
    fun x hx hr a ha ν hν => ⟨rd x a, hT (4, ∅, u₀) x hx a ha, (hrd x a hr ν hν).2⟩
  -- For a row outside of `S`, the chosen readings are constant on the columns in `S`.
  have hconst : ∀ x ∉ S, Is Λ .row x → ∀ a ∈ S, ∀ ν, Is Λ (.mark ν) a →
      ∀ i ∈ S, ∀ u, IsCol Λ i a u → (Val Λ (rd x a) i ↔ rd x a ∈ Q) := by
    intro x hx hr a ha ν hν i hi u hc
    by_contra hv
    obtain ⟨v, rfl⟩ := hexc i a u hc ⟨rd x a, (hrd x a hr ν hν).1, (hrd x a hr ν hν).2, hv⟩
    exact hx (hT (5, ∅, v) i hi i hi)
  refine ⟨S, hZ, ⟨le_top, h, hFS, fun x _ hx hr a ha ν hν => ?_,
    fun x _ hx hr ν a ha a' ha' hν hν' hs hs' => ?_⟩, ?_⟩
  · exact ⟨rd x a, trivial, (hrd x a hr ν hν).2, _, hconst x hx hr a ha ν hν⟩
  · have key : ∀ b ∈ S, Is Λ (.mark ν) b → Sel S x b → rd x b ∈ Q := by
      rintro b hb hνb ⟨e, -, he, hv⟩
      exact (hF.const_unique hFS le_top hb hνb trivial trivial he (hrd x b hr ν hνb).2
        (b := True) (fun i hi u hi' => iff_true_intro (hv i hi u hi'))
        (hconst x hx hr b hb ν hνb)).1.1 trivial
    by_contra hne
    obtain ⟨v, rfl⟩ := hsh a a' ν hν hν' hne
      ⟨⟨rd x a, (hrd x a hr ν hν).1, key a ha hν hs, (hrd x a hr ν hν).2⟩,
        rd x a', (hrd x a' hr ν hν').1, key a' ha' hν' hs', (hrd x a' hr ν hν').2⟩
    exact hx (hT (6, ∅, v) a ha a' ha')
  · have h1 : #(ℕ × Finset Λ × Λ) = #Λ := by
      simp [Cardinal.mk_finset_of_infinite, Cardinal.mul_eq_self h0, Cardinal.aleph0_mul_eq h0]
    rw [h1] at hcard
    exact hcard.trans (max_le (h0.trans le_add_self) le_rfl)

end LowenheimSkolem

/-! ### The class -/

/-- The abstract elementary class of P0083. -/
def aec (Λ : Type u) [HasKinds Λ] [DecidableEq Λ] [Infinite Λ] : (Lang Λ).AEC where
  Mem N _ := Mem Λ N
  Strong S := Strong S
  mem_of_equiv e h := (mem_iff_of_equiv e).2 h
  strong_map_equiv e _ h := (strong_iff_of_equiv e).2 h
  mem_of_strong h := h.mem
  mem_coe_of_strong h := mem_coe_iff.2 h.memOn_left
  strong_top h := StrongOn.refl h
  strong_trans {N _ T S} hS hT := by
    have h : StrongOn (S.map T.subtype.toHom) T := by
      have := (strongOn_map_iff T.subtype).2 hS
      rwa [map_top_subtype] at this
    exact h.trans hT
  coherence h hS hT := (strong_comap_iff h).2 (StrongOn.coherence h hS hT)
  strong_of_chain S hmono hS hsup i := by
    have := StrongOn.iSup_of_chain hmono (fun i j hij => (strong_comap_iff (hmono hij)).1
      (hS i j hij)) i
    rwa [hsup] at this
  iSup_strong S hmono hS := StrongOn.iSup_left hmono hS
  exists_lowenheimSkolem :=
    ⟨#Λ + #(Kind Λ), (Cardinal.aleph0_le_mk Λ).trans le_self_add, card_lang_le, fun _ _ h Z =>
      have ⟨S, h1, h2, h3⟩ := exists_strong h Z
      ⟨S, h1, h2, h3.trans (add_le_add_right le_self_add _)⟩⟩

/-- If there are at most `|Λ|` kinds, then the Löwenheim–Skolem number is at most `|Λ|`. -/
theorem LS_aec_le [Infinite Λ] (h : #(Kind Λ) ≤ #Λ) : (aec Λ).LS ≤ #Λ :=
  csInf_le' ⟨Cardinal.aleph0_le_mk Λ, card_lang_le.trans (add_le_of_le (Cardinal.aleph0_le_mk Λ)
    le_rfl h), fun _ _ h Z => exists_strong h Z⟩

end P0083
