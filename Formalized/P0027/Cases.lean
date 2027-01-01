module

public import Formalized.P0027.Defs
public import Formalized.P0027.Point
public import Formalized.P0027.Table

/-!
# P0027: the three cases

This file contains the study of the extensions of the model `M` in Section 3 of the paper. The
model `M` has the property `P0027.Reflects r M` for a set `r` that is not coded in `M`.

* `P0027.Reflects.newBelow` (Lemma 3.5, for cofinal extensions): every proper cofinal extension of
  `M` has new elements below every nonstandard element of `M`.
* `P0027.Reflects.fillsCut` (Lemma 3.3 and the end of the proof of Theorem 1.3): every minimal
  cofinal extension of `M` fills the standard cut of `M`.
* `P0027.IsMinimalExtension.exists_isMinimalOn` (Lemma 2.4): if a minimal extension fills the
  standard cut, then there is a minimal ultrafilter on the standard system.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0027

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {M : Submodel V} {𝒰 : Ultrafilter V}
  {r : Set ℕ}

/-! ### Closing off -/

/-- **Closing off.** Let `Q f m` be a property of functions `f` and elements `m`. We assume that for
every function that is definable over `M` there is an element `m ∈ M` with this property. Then we
can find the submodel `H` in the definition of `P0027.Reflects` such that for functions that are
definable over `H` there is an element `m ∈ H`. -/
theorem Reflects.exists_closed (hM : Reflects r M) {Q : (V → V) → V → Prop}
    (hQ : ∀ f : V → V, (FunOver M fun v : Fin 1 → V ↦ f (v 0)) → ∃ m ∈ M, Q f m) {a : V}
    (ha : a ∈ M) : ∃ H ≤ M, (H : Set V).Countable ∧ a ∈ H ∧
      (∀ f : V → V, (FunOver H fun v : Fin 1 → V ↦ f (v 0)) → ∃ m ∈ H, Q f m) ∧
      IsProtected H M ∧
        ∃ c ∈ M, IsNonstandardElement c ∧ IsBelow H c ∧ ∃ e ∈ M, Shows r H c a e := by
  classical
  obtain ⟨g, hg⟩ := exists_enum_defFun V 2
  have h₁ (i : ℕ) (p : V) : ∃ m, p ∈ M → m ∈ M ∧
      ((∃ m ∈ M, Q (fun x ↦ g i (p :> ![x])) m) → Q (fun x ↦ g i (p :> ![x])) m) := by
    by_cases h : ∃ m ∈ M, Q (fun x ↦ g i (p :> ![x])) m
    · obtain ⟨m, hm, h⟩ := h
      exact ⟨m, fun _ ↦ ⟨hm, fun _ ↦ h⟩⟩
    · exact ⟨0, fun _ ↦ ⟨M.zero_mem, fun h' ↦ absurd h' h⟩⟩
  choose h hh using h₁
  obtain ⟨H, hHM, hHc, haH, hHh, hp, hc⟩ := hM h (fun i x hx ↦ (hh i x hx).1) a ha
  refine ⟨H, hHM, hHc, haH, fun f hf ↦ ?_, hp, hc⟩
  obtain ⟨m, hm, hQm⟩ := hQ f (hf.mono hHM)
  obtain ⟨p, hpH, g', hg', hfg⟩ := hf
  obtain ⟨i, rfl⟩ := hg g' hg'
  have h₂ : (fun x ↦ g i (p :> ![x])) = f := funext fun x ↦ (hfg ![x]).symm
  refine ⟨h i p, hHh i p hpH, ?_⟩
  have h₃ := (hh i p (hHM hpH)).2
  rw [h₂] at h₃
  exact h₃ ⟨m, hm, hQm⟩

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem not_newBelow {b : V} (h : ¬NewBelow M 𝒰 b) {f : V → V}
    (hf : FunOver M fun v : Fin 1 → V ↦ f (v 0)) (hb : ∀ᶠ x in 𝒰, f x < b) :
    ∃ m ∈ M, ∀ᶠ x in 𝒰, f x = m := by
  by_contra! hcon
  exact h ⟨f, hf, hb, hcon⟩

/-- **Lemma 3.5**, for cofinal extensions. If the tables in `M` show a set `r` that is not coded in
`M`, then every proper cofinal extension of `M` has new elements below every nonstandard element of
`M`. The paper proves this for all extensions that are not end extensions. -/
theorem Reflects.newBelow (hM : Reflects r M) (hr : r ∉ M.standardSystem) (h𝒰 : IsPoint M 𝒰) {b : V}
    (hb : b ∈ M) (hbn : IsNonstandardElement b) : NewBelow M 𝒰 b := by
  by_contra hcon
  obtain ⟨a, ha, haU⟩ := h𝒰.exists_lt
  -- the submodel `H`
  obtain ⟨H, hHM, -, habH, hHQ, -, c, hc, hcn, hcH, e, he, hshow⟩ := hM.exists_closed
    (Q := fun f m ↦ (∀ᶠ x in 𝒰, f x < b) → ∀ᶠ x in 𝒰, f x = m) (fun f hf ↦ by
      by_cases h : ∀ᶠ x in 𝒰, f x < b
      · obtain ⟨m, hm, h'⟩ := not_newBelow hcon hf h
        exact ⟨m, hm, fun _ ↦ h'⟩
      · exact ⟨0, M.zero_mem, fun h' ↦ absurd h' h⟩) (M.pair_mem ha hb)
  have hbH : b ∈ H := by simpa using FunOver.mem (f := fun x ↦ π₂ x) (by show_over) habH
  have hcM : H.hull c ≤ M := Submodel.hull_le hHM hc
  -- the elements of `H` that bound everything
  obtain ⟨t, ht, htn, h⟩ := exists_nonstandard_mem (H := H)
    (P := fun t ↦ pw (t + 1) t ≤ b ∧ pw 2 t ≤ b) (by show_over) (fun n ↦ by
      have h₁ : pw ((n : V) + 1) n = (((n + 1) ^ n : ℕ) : V) := by
        rw [← pw_natCast]; push_cast; rfl
      have h₂ : pw (2 : V) n = ((2 ^ n : ℕ) : V) := by rw [← pw_natCast]; push_cast; rfl
      rw [h₁, h₂]
      exact ⟨(hbn _).le, (hbn _).le⟩) ⟨b, hbH, hbn⟩
  obtain ⟨htb, htb'⟩ := h t le_rfl
  have hct : c < t := hcH t ht htn
  have htM := hHM ht
  have hpos : 0 < pw (t + 1) t := pw_pos (by simp) t
  -- Step 1: for every `n`, almost all `x` have the same colour in the row `n`, and it belongs
  -- to `H(c)`
  have step (n : ℕ) : ∀ᶠ x in 𝒰, (⟪x, (n : V)⟫ ∈ e ↔ n ∈ r) := by
    obtain ⟨G, hG, η, hη, C, hC, hCb, hGC, hG0, hGr⟩ := hshow n
    have hGM := hcM hG
    have hηM := hcM hη
    have hCM := hcM hC
    have hCt : C < t := hCb t ht htn
    obtain ⟨F, hF, rfl⟩ := hG
    -- the colours for all `i < t` as one number
    obtain ⟨γ, hγ, hγ'⟩ := PredOver.exists_least (K := H) (k := 1) (P := fun z v ↦
      z < pw (t + 1) t ∧ ∀ i < t, dig (t + 1) z i = min (znth (F i) (v 0)) t) (by show_over)
    have hγ'' (x : V) := (hγ' ![x] (exists_dig (B := t + 1) (by simp)
      (f := fun i ↦ min (znth (F i) x) t) (by
        have := hF.mono (le_top (a := H))
        show_over) t fun i _ ↦ lt_succ_iff_le.mpr (min_le_right _ _))).1
    obtain ⟨γ₀, hγ₀, hγU⟩ := hHQ (fun x ↦ γ ![x])
      (hγ.comp (F := fun v ↦ ![v 0]) (.vecCons (.proj 0) .vecEmpty))
    replace hγU := hγU (.of_forall fun x ↦ (hγ'' x).1.trans_le htb)
    -- the colour of almost all `x`
    set g₀ := dig (t + 1) γ₀ c with hg₀
    have hγ₀' := H.le_hull c hγ₀
    have ht' := H.le_hull c ht
    have hg₀H : g₀ ∈ H.hull c := FunOver.mem (f := fun x ↦ dig (t + 1) γ₀ x) (by show_over)
      (H.self_mem_hull c)
    have hab {x : V} (hx : x < a) : x < ⟪a, b⟫ := hx.trans_le (by simp)
    have hcol : ∀ᶠ x in 𝒰, znth (F c) x = g₀ := (haU.and hγU).mono fun x ⟨hx, h⟩ ↦ by
      have h₁ : dig (t + 1) (γ ![x]) c = min (znth (F c) x) t := (hγ'' x).2 c hct
      rw [h, min_eq_left ((hGC x (hab hx)).trans hCt.le)] at h₁
      exact h₁.symm
    by_cases hg0 : g₀ = 0
    · -- then almost all `x` are exceptional, and this is impossible
      obtain ⟨l, hl, hl'⟩ := PredOver.exists_least (K := M) (k := 1)
        (P := fun l v ↦ l < C ∧ znth η l = v 0) (by show_over)
      have h₁ : ∀ᶠ x in 𝒰, l ![x] < C ∧ znth η (l ![x]) = x := (haU.and hcol).mono fun x ⟨hx, h⟩ ↦
        (hl' ![x] (hG0 x (hab hx) (h.trans hg0))).1
      obtain ⟨l₀, hl₀, h₂⟩ := not_newBelow hcon (f := fun x ↦ l ![x])
        (hl.comp (F := fun v ↦ ![v 0]) (.vecCons (.proj 0) .vecEmpty))
          (h₁.mono fun x h ↦ h.1.trans (hCb b hbH hbn))
      obtain ⟨x, ⟨h₃, h₄⟩, h₅⟩ := ((h₁.and h₂).and (h𝒰.eventually_ne (znth η l₀)
        (FunOver.mem (f := fun x ↦ znth η x) (by show_over) hl₀))).exists
      exact absurd (by rw [← h₄, h₃.2]) h₅
    · exact (haU.and hcol).mono fun x ⟨hx, h⟩ ↦
        hGr x (hab hx) (h ▸ hg₀H) (h ▸ hg0)
  -- Step 2: almost all `x` have the same column in the table, and it codes `r`
  have hcol (x : V) : ∃ z < pw 2 c, ∀ i < c, dig 2 z i = dig 2 e ⟪x, i⟫ :=
    exists_dig (by simp) (f := fun i ↦ dig 2 e ⟪x, i⟫) (by show_over) c fun i _ ↦
      dig_lt (by simp) _ _
  obtain ⟨ρ, hρ, hρ'⟩ := PredOver.exists_least (K := M) (k := 1)
    (P := fun z v ↦ z < pw 2 c ∧ ∀ i < c, dig 2 z i = dig 2 e ⟪v 0, i⟫) (by show_over)
  have hρ'' (x : V) := (hρ' ![x] (hcol x)).1
  obtain ⟨ρ₀, hρ₀, hρU⟩ := not_newBelow hcon (f := fun x ↦ ρ ![x])
    (hρ.comp (F := fun v ↦ ![v 0]) (.vecCons (.proj 0) .vecEmpty))
      (.of_forall fun x ↦ ((hρ'' x).1.trans_le (pw_mono (by simp) hct.le)).trans_le htb')
  refine hr ⟨ρ₀, hρ₀, Set.ext fun n ↦ ?_⟩
  obtain ⟨x, hx, hx'⟩ := (hρU.and (step n)).exists
  have h₁ : dig 2 (ρ ![x]) n = dig 2 e ⟪x, (n : V)⟫ := (hρ'' x).2 n (hcn n)
  rw [hx] at h₁
  rw [← hx', Set.mem_ofPred_eq, mem_iff_dig, mem_iff_dig, h₁]

/-- If a minimal extension of `M` has new elements below every nonstandard element of `M`, then its
elements belong to very small coded sets of `M`. -/
theorem Selective.exists_code (hs : Selective M 𝒰) {d : V} (hd : d ∈ M) (h : NewBelow M 𝒰 d) :
    ∃ B ∈ M, ∀ᶠ x in 𝒰, ∃ l < d, znth B l = x := by
  obtain ⟨f, hf, hfd, hfm⟩ := h
  rcases hs f hf with ⟨m, hm, h⟩ | ⟨h, hh, hhU⟩
  · obtain ⟨x, hx, hx'⟩ := (h.and (hfm m hm)).exists
    exact absurd hx hx'
  · obtain ⟨B, hB, hB'⟩ := hh.exists_code hd
    exact ⟨B, hB, (hfd.and hhU).mono fun x ⟨hx, hx'⟩ ↦ ⟨f x, hx, by rw [hB' _ hx, hx']⟩⟩

/-- **Lemma 3.3**, together with the last part of the proof of Theorem 1.3: every minimal cofinal
extension of `M` fills the standard cut of `M`. Otherwise its elements would be thin over `M`, and
hence they would be thin over a protected submodel `H`. -/
theorem Reflects.fillsCut (hV : CountablySaturated V) (hM : Reflects r M)
    (hr : r ∉ M.standardSystem) (h𝒰 : IsPoint M 𝒰) (hs : Selective M 𝒰) : FillsCut M 𝒰 := by
  by_contra hcon
  -- the submodel `H`
  obtain ⟨H, hHM, hHc, -, hHQ, hp, c, hc, hcn, hcH, -⟩ := hM.exists_closed
    (Q := fun f m ↦ (IsNonstandardElement (f 0) → ∀ᶠ x in 𝒰, ∃ l < f 0, znth (π₁ m) l = x) ∧
      ((∀ n : ℕ, ∀ᶠ x in 𝒰, (n : V) < f x) →
        IsNonstandardElement (π₂ m) ∧ ∀ᶠ x in 𝒰, π₂ m ≤ f x)) (fun f hf ↦ by
      have h₁ : ∃ B ∈ M, IsNonstandardElement (f 0) → ∀ᶠ x in 𝒰, ∃ l < f 0, znth B l = x := by
        by_cases h : IsNonstandardElement (f 0)
        · obtain ⟨B, hB, hB'⟩ := hs.exists_code (hf.mem M.zero_mem)
            (hM.newBelow hr h𝒰 (hf.mem M.zero_mem) h)
          exact ⟨B, hB, fun _ ↦ hB'⟩
        · exact ⟨0, M.zero_mem, fun h' ↦ absurd h' h⟩
      have h₂ : ∃ d ∈ M, (∀ n : ℕ, ∀ᶠ x in 𝒰, (n : V) < f x) →
          IsNonstandardElement d ∧ ∀ᶠ x in 𝒰, d ≤ f x := by
        by_cases h : ∀ n : ℕ, ∀ᶠ x in 𝒰, (n : V) < f x
        · by_contra! h'
          refine hcon ⟨f, hf, h, fun d hd hdn ↦ ?_⟩
          have h₃ := (h' d hd).2 hdn
          simpa using h₃
        · exact ⟨0, M.zero_mem, fun h' ↦ absurd h' h⟩
      obtain ⟨B, hB, hB'⟩ := h₁
      obtain ⟨d, hd, hd'⟩ := h₂
      exact ⟨_, M.pair_mem hB hd, by simpa using hB', by simpa using hd'⟩) M.zero_mem
  -- an element of `V` that has the same properties over `H`
  obtain ⟨x, hx⟩ : ∃ x, ∀ P : V → Prop, (PredOver H fun v : Fin 1 → V ↦ P (v 0)) →
      (∀ᶠ y in 𝒰, P y) → P x := by
    let ι := {P : (Fin 1 → V) → Prop | PredOver H P ∧ ∀ᶠ y in 𝒰, P ![y]}
    have hι : ι.Countable :=
      (countable_predOver (k := 1) hHc).mono fun P (h : P ∈ ι) ↦ h.1
    have : Countable ι := hι.to_subtype
    obtain ⟨x, hx⟩ := hV.exists_forall (P := fun (P : ι) x ↦ P.1 ![x]) (fun P ↦
      (P.2.1.mono le_top).comp (F := fun v ↦ ![v 0]) (.vecCons (.proj 0) .vecEmpty)) fun s ↦
        ((Filter.eventually_all_finset s).mpr fun P _ ↦ P.2.2).exists
    exact ⟨x, fun P hP hU ↦ hx ⟨fun v ↦ P (v 0), hP, hU⟩⟩
  have hx' {P : V → Prop} (hP : PredOver H fun v : Fin 1 → V ↦ P (v 0)) (h : P x) :
      ∀ᶠ y in 𝒰, P y := by
    by_contra h'
    exact hx (fun y ↦ ¬P y) hP.not (Ultrafilter.eventually_not.mpr h') h
  -- it is thin over `H`
  have hthin : IsThin H x :=
    { notMem := fun h ↦ hx (fun y ↦ y ≠ x) (by show_over) (h𝒰.eventually_ne x (hHM h)) rfl
      exists_code := fun d hd hdn ↦ by
        obtain ⟨m, hm, h₁, -⟩ := hHQ (fun _ ↦ d) (.const hd)
        exact ⟨π₁ m, FunOver.mem (f := fun x ↦ π₁ x) (by show_over) hm,
          hx (fun y ↦ ∃ l < d, znth (π₁ m) l = y) (by show_over) (h₁ hdn)⟩
      exists_le := fun f hf hfn ↦ by
        obtain ⟨m, hm, -, h₂⟩ := hHQ f hf
        obtain ⟨h₃, h₄⟩ := h₂ fun n ↦ hx' (P := fun y ↦ (n : V) < f y) (by show_over) (hfn n)
        exact ⟨π₂ m, FunOver.mem (f := fun x ↦ π₂ x) (by show_over) hm, h₃,
          hx (fun y ↦ π₂ m ≤ f y) (by show_over) h₄⟩ }
  -- this contradicts the protection of `H`
  obtain ⟨B₀, hB₀, hB₀U⟩ := hs.exists_code hc (hM.newBelow hr h𝒰 hc hcn)
  obtain ⟨B, hB, hxB, h⟩ := hp.avoid B₀ hB₀ c hc hcH x hthin
  obtain ⟨y, hy, l, hl, rfl⟩ :=
    ((hx' (P := fun y ↦ y ∈ B) (by show_over) hxB).and hB₀U).exists
  exact h l hl hy

/-! ### Minimal ultrafilters on the standard system -/

/-- Lemma 2.4, for the ultrafilter of an element of the extension. -/
theorem Selective.exists_isMinimalOn (hs : Selective M 𝒰) (hf : FillsCut M 𝒰)
    (hn : ∃ t ∈ M, IsNonstandardElement t) : ∃ U, IsMinimalOn M.standardSystem U := by
  obtain ⟨t, ht, htn⟩ := hn
  obtain ⟨f, hf, hfn, hfd⟩ := hf
  -- the ultrafilter of an element that fills the standard cut
  set 𝒲 := 𝒰.map f
  have hWn (n : ℕ) : ∀ᶠ w in 𝒲, (n : V) < w := hfn n
  have hWt : ∀ᶠ w in 𝒲, w < t := hfd t ht htn
  have hsW : Selective M 𝒲 := fun g hg ↦ by
    rcases hs (fun x ↦ g (f x)) (by show_over) with ⟨m, hm, h⟩ | ⟨h, hh, hhU⟩
    · exact .inl ⟨m, hm, h⟩
    · exact .inr ⟨fun y ↦ f (h y), by show_over, hhU.mono fun x hx ↦ congrArg f hx⟩
  have key {P : V → Prop} (hP : PredOver M fun v : Fin 1 → V ↦ P (v 0)) (h : ∀ n : ℕ, P n) :
      ∀ᶠ w in 𝒲, P w := by
    by_cases hall : ∀ w, P w
    · exact .of_forall hall
    · push Not at hall
      obtain ⟨v, hv⟩ := hall
      obtain ⟨z, hz, -, hz', h'⟩ := exists_least_not hP hv
      exact (hfd z hz (isNonstandardElement_of_not h hz')).mono fun w hw ↦ h' _ hw
  -- a definable set below `t` belongs to the ultrafilter
  have code {P : V → Prop} (hP : PredOver M fun v : Fin 1 → V ↦ P (v 0)) (h : ∀ᶠ w in 𝒲, P w) :
      ∃ B ∈ M, {n : ℕ | P n} = {n : ℕ | (n : V) ∈ B} ∧ ∀ᶠ w in 𝒲, w ∈ B := by
    obtain ⟨B, hB, hB'⟩ := hP.exists_code ht
    exact ⟨B, hB, Set.ext fun n ↦ ⟨fun h ↦ (hB' n).mpr ⟨htn n, h⟩, fun h ↦ ((hB' n).mp h).2⟩,
      (hWt.and h).mono fun w hw ↦ (hB' w).mpr hw⟩
  refine ⟨{A | ∃ B ∈ M, A = {n : ℕ | (n : V) ∈ B} ∧ ∀ᶠ w in 𝒲, w ∈ B}, ?_⟩
  refine
    { subset := fun A ⟨B, hB, hA, _⟩ ↦ ⟨B, hB, hA⟩
      superset := ?_
      inter := ?_
      mem_or_compl := ?_
      infinite := ?_
      minimal := ?_ }
  · rintro _ ⟨B, hB, rfl, hU⟩ _ ⟨B', hB', rfl⟩ hsub
    refine ⟨B', hB', rfl, ?_⟩
    filter_upwards [hU, key (P := fun w ↦ w ∈ B → w ∈ B') (by show_over) fun n h ↦ hsub h]
      with w hw h using h hw
  · rintro _ ⟨B, hB, rfl, hU⟩ _ ⟨B', hB', rfl, hU'⟩
    exact code (P := fun w ↦ w ∈ B ∧ w ∈ B') (by show_over) (hU.and hU')
  · rintro _ ⟨B, hB, rfl⟩
    by_cases h : ∀ᶠ w in 𝒲, w ∈ B
    · exact .inl ⟨B, hB, rfl, h⟩
    · exact .inr (code (P := fun w ↦ w ∉ B) (by show_over) (Ultrafilter.eventually_not.mpr h))
  · rintro _ ⟨B, hB, rfl, hU⟩ hfin
    obtain ⟨k, hk⟩ := hfin.bddAbove
    have hkM := M.natCast_mem k
    have h₁ := key (P := fun w ↦ w ∈ B → w ≤ (k : V)) (by show_over) fun n h ↦ by
      exact_mod_cast hk h
    obtain ⟨w, ⟨h₂, h₃⟩, h₄⟩ := ((h₁.and hU).and (hWn k)).exists
    exact (h₂ h₃).not_gt h₄
  · rintro h ⟨G, hG, hG'⟩
    have hGn (n k : ℕ) : ⟪(n : V), (k : V)⟫ ∈ G ↔ k = h n := by
      have h₁ : Nat.pair n k ∈ Set.range (fun n ↦ Nat.pair n (h n)) ↔
          ((Nat.pair n k : ℕ) : V) ∈ G := iff_of_eq (congrArg (Nat.pair n k ∈ ·) hG')
      rw [coe_pair_eq_pair_coe] at h₁
      rw [← h₁]
      constructor
      · rintro ⟨n', hn'⟩
        obtain ⟨rfl, h₂⟩ := Nat.pair_eq_pair.mp hn'
        exact h₂.symm
      · rintro rfl
        exact ⟨n, rfl⟩
    -- the function `h` as a definable function on the model
    obtain ⟨g₀, hg₀, hg₀'⟩ := PredOver.exists_least (K := M) (k := 1)
      (P := fun w v ↦ ⟪v 0, w⟫ ∈ G) (by show_over)
    let g (v : V) : V := g₀ ![v]
    have hg : FunOver M fun v : Fin 1 → V ↦ g (v 0) :=
      hg₀.comp (F := fun v ↦ ![v 0]) (.vecCons (.proj 0) .vecEmpty)
    have hgn (n : ℕ) : g n = h n := by
      obtain ⟨h₁, h₂⟩ := hg₀' ![(n : V)] ⟨h n, (hGn n _).mpr rfl⟩
      have h₃ : g n ≤ h n := not_lt.mp fun h' ↦ h₂ _ h' ((hGn n _).mpr rfl)
      obtain ⟨k, hk⟩ := eq_nat_of_le_nat h₃
      have h₄ : ⟪(n : V), g n⟫ ∈ G := h₁
      rw [hk] at h₄ ⊢
      rw [(hGn n k).mp h₄]
    rcases hsW g hg with ⟨m, hm, hmU⟩ | ⟨h', hh', hhU⟩
    · -- the function is constant
      obtain ⟨k, rfl⟩ := (exists_natCast_or m).resolve_right fun hmn ↦ by
        have h₁ := key (P := fun w ↦ g w ≠ m) (by show_over) fun n ↦ by
          rw [hgn]; exact (hmn _).ne
        obtain ⟨w, h₂, h₃⟩ := (h₁.and hmU).exists
        exact h₂ h₃
      obtain ⟨B, hB, hA, hU⟩ := code (P := fun w ↦ g w = (k : V)) (by show_over) hmU
      refine ⟨_, ⟨B, hB, hA, hU⟩, .inl ⟨k, fun n hn ↦ ?_⟩⟩
      have h₁ : g n = (k : V) := hn
      rw [hgn] at h₁
      exact_mod_cast h₁
    · -- the function is one-to-one
      obtain ⟨B, hB, hA, hU⟩ := code (P := fun w ↦ h' (g w) = w) (by show_over) hhU
      refine ⟨_, ⟨B, hB, hA, hU⟩, .inr fun n hn n' hn' hnn' ↦ ?_⟩
      have h₁ : h' (g n) = (n : V) := hn
      have h₂ : h' (g n') = (n' : V) := hn'
      rw [hgn] at h₁ h₂
      rw [hnn', h₂] at h₁
      exact_mod_cast h₁.symm

/-- **Lemma 2.4.** If a nonstandard model `M` has a minimal extension that fills the standard cut
of `M`, then there is a minimal ultrafilter on the standard system of `M`. -/
theorem IsMinimalExtension.exists_isMinimalOn {M : Type*} {N : Type*} [ORingStructure M]
    [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [ORingStructure N] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔] {j : M → N} (hj : IsMinimalExtension j)
    (hf : FillsStandardCut j) (hn : ∃ t : M, IsNonstandardElement t) :
    ∃ U, IsMinimalOn (standardSystem M) U := by
  -- we take `M` itself as the large model
  let T : Submodel M := ⊤
  let j' : T → N := fun x ↦ j x
  have hrange : Set.range j' = Set.range j := Set.ext fun y ↦
    ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨⟨x, Submodel.mem_top x⟩, hx⟩⟩
  have hj' : IsMinimalExtension j' :=
    { isElementary := fun n φ v ↦
        (T.isElementary_val n φ v).trans (hj.isElementary n φ (Subtype.val ∘ v))
      not_surjective := fun h ↦ hj.not_surjective fun y ↦ let ⟨x, hx⟩ := h y; ⟨x, hx⟩
      eq_or_eq := fun A _ i hi h ↦ by
        rw [hrange] at h ⊢
        exact hj.eq_or_eq A i hi h }
  obtain ⟨u, hu, hud⟩ := hf
  obtain ⟨t, ht⟩ := hn
  obtain ⟨𝒰, h𝒰⟩ := exists_realizes hj'.isElementary u
  have h₁ := (h𝒰.selective hj').exists_isMinimalOn (h𝒰.fillsCut hu fun d hd ↦
    hud d ((T.isElementary_val.isNonstandardElement_iff d).mpr hd)) ⟨t, Submodel.mem_top t, ht⟩
  have h₂ : T.standardSystem = standardSystem M := Set.ext fun A ↦
    ⟨fun ⟨B, _, hB⟩ ↦ ⟨B, hB⟩, fun ⟨B, hB⟩ ↦ ⟨B, Submodel.mem_top B, hB⟩⟩
  rwa [h₂] at h₁

end P0027
