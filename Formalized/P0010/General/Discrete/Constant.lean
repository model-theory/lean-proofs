module

public import Formalized.P0010.General.Discrete.Choice
public import Formalized.P0010.General.Discrete.Trivial
public import Formalized.P0021.Curves

/-!
# Maps from a sequence of consecutive elements to a strongly minimal structure

Let `U` be an o-minimal structure, and let `M` be a sort of `U` that carries a family of plane
curves with a curve through almost any two points (`P0021.PlaneFamily`), definable in `U`. We show
that a definable map from `U` to `M` is eventually constant along every sequence of consecutive
elements of `U` (`P0010.IsConsecutive.exists_forall_eq_of_planeFamily`). So the discrete part of `U`
does not contribute to `M`. In the paper this is a part of Proposition A.1; there it follows from
the theorem of Y. Peterzil and S. Starchenko, *A trichotomy theorem for o-minimal structures*,
Proc. London Math. Soc. (3) 77 (1998), 481–523.

Suppose that `f : U → M` is not eventually constant along the sequence `e 0, e 1, …`. We construct,
for all `r ≥ 1`, a definable map `g : U ^ r → M` such that the value for separated tuples of members
of the sequence depends on all `r` indices. For `r = 1` we can take `f`. Given `g`, we fix a point
`P` of the plane `M × M` and choose, for a separated tuple `(y, z)`, a curve of the family through
`P` and the point `(g y, f z)`. The first component of its parameter depends on all indices: if an
index had no influence, then there would be many points with a common coordinate on the same curve,
or many curves through `P` with the same first component of the parameter.

On the other hand, `M` is the image of `U ^ k` for some `k`. We lift `g` to a definable map to
`U ^ k`. By the triviality of the sequence each of the `k` components depends on at most one index,
and so `r ≤ k`. This is a contradiction.
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language

universe u v u' v' w w'

namespace P0010

/-- A set with at most `N` elements does not contain `N + 1` different elements. -/
theorem false_of_injective_fin {X : Type*} {s : Set X} {N : ℕ} (hs : s.encard ≤ N)
    {F : Fin (N + 1) → X} (hF : ∀ a, F a ∈ s) (hinj : Function.Injective F) : False := by
  have h₁ : (range F).encard ≤ N := (encard_le_encard (range_subset_iff.2 hF)).trans hs
  rw [hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h₁
  have := Nat.cast_le.1 h₁
  omega

theorem Separated.comp_castSucc {D m : ℕ} {x : Fin (m + 1) → ℕ} (hx : Separated D x) :
    Separated D fun l : Fin m => x l.castSucc :=
  ⟨fun _ => hx.1 _, fun _ _ h => hx.2 _ _ (Fin.castSucc_lt_castSucc_iff.2 h)⟩

/-- There is a sequence of separated tuples that differ only at the position `i`, and there the
differences are at least `D`. -/
theorem exists_updates {m : ℕ} (i : Fin m) (D n : ℕ) : ∃ w : ℕ → Fin m → ℕ,
    (∀ a ≤ n, Separated D (w a)) ∧
      ∀ a b, a < b → w b = Function.update (w a) i (w b i) ∧ w a i + D ≤ w b i := by
  let x : Fin m → ℕ := fun l => (l + 1) * ((n + 1) * D)
  obtain ⟨w, hwi, hwl⟩ : ∃ w : ℕ → Fin m → ℕ, (∀ a, w a i = x i + a * D) ∧
      ∀ a l, l ≠ i → w a l = x l :=
    ⟨fun a => Function.update x i (x i + a * D), fun a => Function.update_self ..,
      fun a l hl => Function.update_of_ne hl ..⟩
  refine ⟨w, fun a ha => ⟨fun l => ?_, fun l l' hl => ?_⟩, fun a b hab => ⟨funext fun l => ?_, ?_⟩⟩
  · have h₁ : D ≤ x l := by
      refine le_trans ?_ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    rcases eq_or_ne l i with rfl | h
    · rw [hwi]
      omega
    · rwa [hwl a l h]
  · have h₁ : x l + (n + 1) * D ≤ x l' := by
      have h₂ : x l + (n + 1) * D = (l + 1 + 1) * ((n + 1) * D) := by
        simp only [x]
        ring
      rw [h₂]
      exact Nat.mul_le_mul_right _ (by have := Fin.lt_def.1 hl; omega)
    have h₂ : (n + 1) * D = n * D + D := by ring
    have h₃ : a * D ≤ n * D := Nat.mul_le_mul_right _ ha
    rcases eq_or_ne l i with rfl | h
    · rw [hwi, hwl a l' hl.ne']
      omega
    · rw [hwl a l h]
      rcases eq_or_ne l' i with rfl | h'
      · rw [hwi]
        omega
      · rw [hwl a l' h']
        omega
  · rcases eq_or_ne l i with rfl | h
    · rw [Function.update_self]
    · rw [Function.update_of_ne h, hwl a l h, hwl b l h]
  · rw [hwi, hwi]
    have h₁ : a * D + D = (a + 1) * D := by ring
    have h₂ : (a + 1) * D ≤ b * D := Nat.mul_le_mul_right _ hab
    omega

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] [LinearOrder U] [L.IsOrdered]
  [L.OrderedStructure U] [L.IsOMinimal U] {R : U → U → Prop} {e : ℕ → U}

/-- If a definable map from `U ^ r` to the image of `U ^ k` depends on all `r` indices for separated
tuples of members of the sequence, then `r ≤ k`. -/
theorem IsConsecutive.le_of_dependsOn (he : IsConsecutive R e) {Y : Type w'} [PlotSpace L U Y]
    [IsSort L U Y] {k : ℕ} {π : (Fin k → U) → Y} (hπ : Function.Surjective π)
    (hπd : L.DefinableOver (univ : Set U) π) {r : ℕ} {g : (Fin r → U) → Y}
    (hg : L.DefinableOver (univ : Set U) g) (hdep : ∀ i, DependsOn e g i) : r ≤ k := by
  by_contra! hkr
  have hS : L.DefinableOver (univ : Set U) fun y : Fin r → U => {z : Fin k → U | π z = g y} :=
    .ofPred (P := fun (y : Fin r → U) (z : Fin k → U) => π z = g y)
      (.eq_sort (hπd.comp .snd) (hg.comp .fst))
  obtain ⟨G, D, hG, hGπ⟩ := he.exists_choice hS (D₀ := 0) fun x _ => hπ _
  obtain ⟨i, D₁, h₁⟩ := he.exists_forall_eq_of_lt hkr hG
  obtain ⟨D₂, h₂⟩ := hdep i
  obtain ⟨w, hw, hw'⟩ := exists_updates i (max D (max D₁ D₂)) 1
  have hD : D ≤ max D (max D₁ D₂) := le_max_left _ _
  have hD₁ : D₁ ≤ max D (max D₁ D₂) := (le_max_left _ _).trans (le_max_right _ _)
  have hD₂ : D₂ ≤ max D (max D₁ D₂) := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨h₃, h₄⟩ := hw' 0 1 one_pos
  have h₅ := hw 0 (by omega)
  have h₆ := hw 1 le_rfl
  have h₇ := h₁ (w 0) (w 1 i) (h₅.mono hD₁) (h₃ ▸ h₆.mono hD₁) (by omega)
  have h₈ := h₂ (w 0) (w 1 i) (h₅.mono hD₂) (h₃ ▸ h₆.mono hD₂) (by omega)
  rw [← h₃] at h₇ h₈
  refine h₈ ?_
  have h₉ : π (G fun l => e (w 0 l)) = g fun l => e (w 0 l) := hGπ _ (h₅.mono hD)
  have h₁₀ : π (G fun l => e (w 1 l)) = g fun l => e (w 1 l) := hGπ _ (h₆.mono hD)
  rw [← h₉, ← h₁₀, h₇]

variable {L' : Language.{u', v'}} {M : Type w'} [L'.Structure M] [PlotSpace L U M] [IsSort L U M]

omit [LinearOrder U] in
/-- If the map `f` depends on the index, then it avoids a given finite set for almost all members of
the sequence. -/
theorem eventually_notMem_of_dependsOn {Y : Type*} {f : U → Y} {D : ℕ}
    (hf : ∀ n n', D ≤ n → n + D ≤ n' → f (e n) ≠ f (e n')) {F : Set Y} (hF : F.Finite) :
    ∀ᶠ n in atTop, f (e n) ∉ F := by
  have h (y : Y) : ∀ᶠ n in atTop, f (e n) ≠ y := by
    by_contra hcon
    have hcon : ∃ᶠ n in atTop, f (e n) = y := by simpa [Filter.Frequently] using hcon
    obtain ⟨n, hn, hny⟩ := (frequently_atTop.1 hcon) D
    obtain ⟨n', hn', hny'⟩ := (frequently_atTop.1 hcon) (n + D)
    exact hf n n' hn hn' (hny.trans hny'.symm)
  exact ((eventually_all_finite hF).2 fun y _ => h y).mono fun n hn hn' => hn _ hn' rfl

/-- From a map that depends on all `r` indices and the family of curves we get a map that depends on
all `r + 1` indices. -/
theorem IsConsecutive.exists_dependsOn_succ (he : IsConsecutive R e) [Infinite M]
    (T : P0021.PlaneFamily L' M) (hT : L.IsDefinableSetOver (univ : Set U) T.I) {f : U → M}
    (hf : L.DefinableOver (univ : Set U) f) {D₁ : ℕ}
    (hfdep : ∀ n n', D₁ ≤ n → n + D₁ ≤ n' → f (e n) ≠ f (e n')) {r : ℕ} (hr : 0 < r)
    {g : (Fin r → U) → M} (hg : L.DefinableOver (univ : Set U) g) (hdep : ∀ i, DependsOn e g i) :
    ∃ g' : (Fin (r + 1) → U) → M, L.DefinableOver (univ : Set U) g' ∧ ∀ i, DependsOn e g' i := by
  -- a point `P` such that there is a curve through `P` and almost every other point
  obtain ⟨v, hv⟩ := T.generic.exists_notMem
  obtain ⟨u, hu⟩ := (not_infinite.1 hv).exists_notMem
  have hF := not_infinite.1 hu
  set F : Set M := {x | {y | ∀ t, ¬ (((u, v), t) ∈ T.I ∧ ((x, y), t) ∈ T.I)}.Infinite} with hFdef
  -- the values of `g` for separated tuples are not in the finite exceptional set
  obtain ⟨D₂, hD₂⟩ : ∃ D, ∀ x, Separated D x → (g fun l => e (x l)) ∉ F := by
    have h₀ : L.IsDefinableSetOver (univ : Set U) F :=
      .of_finite hF fun _ _ => .eq_sort .id (.const_sort _)
    have h₁ : L.IsDefinableSetOver (univ : Set U) {y | g y ∈ F} :=
      DefinableOver.comp h₀ (g := g) hg
    obtain ⟨D, hD | hD⟩ := he.exists_separated h₁
    · exfalso
      obtain ⟨D', hD'⟩ := hdep ⟨0, hr⟩
      obtain ⟨n, hn⟩ : ∃ n : ℕ, F.encard ≤ n := ⟨F.ncard, hF.cast_ncard_eq.ge⟩
      obtain ⟨w, hw, hw'⟩ := exists_updates (⟨0, hr⟩ : Fin r) (max D D') n
      have hne (a b : ℕ) (hab : a < b) (hb : b ≤ n) :
          (g fun l => e (w a l)) ≠ g fun l => e (w b l) := by
        obtain ⟨h₃, h₄⟩ := hw' a b hab
        have h₅ := (hw b hb).mono (le_max_right D D')
        rw [h₃] at h₅
        rw [h₃]
        exact hD' _ _ ((hw a (by omega)).mono (le_max_right _ _)) h₅
          (by have := le_max_right D D'; omega)
      refine false_of_injective_fin hn (F := fun a : Fin (n + 1) => g fun l => e (w a l))
        (fun a => hD _ ((hw a (by omega)).mono (le_max_left _ _))) fun a b hab => ?_
      rcases lt_trichotomy a b with h | h | h
      · exact (hne a b h (by omega) hab).elim
      · exact h
      · exact (hne b a h (by omega) hab.symm).elim
    · exact ⟨D, hD⟩
  -- the curves through `P` and the point `(g y, f z)`
  let S : (Fin (r + 1) → U) → Set (M × M) := fun y =>
    {t | ((u, v), t) ∈ T.I ∧ ((g fun l => y l.castSucc, f (y (Fin.last r))), t) ∈ T.I}
  have hS : L.DefinableOver (univ : Set U) S := by
    refine .ofPred (P := fun (y : Fin (r + 1) → U) (t : M × M) => ((u, v), t) ∈ T.I ∧
      ((g fun l => y l.castSucc, f (y (Fin.last r))), t) ∈ T.I) (.and
        (DefinableOver.comp hT (.prodMk (.const_sort _) .snd))
        (DefinableOver.comp hT (.prodMk (.prodMk (hg.comp (.pi fun l => ?_)) (hf.comp ?_)) .snd)))
    · exact (DefinableOver.apply l.castSucc).comp .fst
    · exact (DefinableOver.apply (Fin.last r)).comp .fst
  obtain ⟨D₃, hD₃⟩ : ∃ D, ∀ x, Separated D x → (S fun l => e (x l)).Nonempty := by
    have h₁ : L.IsDefinableSetOver (univ : Set U) {y | ∃ t, t ∈ S y} :=
      .exists_sort (P := fun y t => t ∈ S y) (.mem (hS.comp .fst) .snd)
    obtain ⟨D, hD | hD⟩ := he.exists_separated h₁
    · exact ⟨D, hD⟩
    · exfalso
      obtain ⟨w, hw, -⟩ := exists_updates (⟨0, hr⟩ : Fin r) (max D D₂) 0
      have hw₀ := hw 0 le_rfl
      have h₂ := not_infinite.1 (hD₂ (w 0) (hw₀.mono (le_max_right _ _)))
      obtain ⟨n, hn, hn'⟩ := ((eventually_notMem_of_dependsOn hfdep h₂).and
        (eventually_ge_atTop (D + Finset.univ.sup (w 0)))).exists
      have h₃ : ∃ t, ((u, v), t) ∈ T.I ∧ ((g fun l => e (w 0 l), f (e n)), t) ∈ T.I := by
        by_contra! hcon
        exact hn fun t ht => hcon t ht.1 ht.2
      refine hD (Fin.snoc (α := fun _ => ℕ) (w 0) n) ⟨fun l => ?_, fun l l' hl => ?_⟩ ?_
      · refine Fin.lastCases ?_ (fun l => ?_) l
        · rw [Fin.snoc_last]
          omega
        · rw [Fin.snoc_castSucc]
          exact (le_max_left _ _).trans (hw₀.1 l)
      · induction l' using Fin.lastCases with
        | last =>
          induction l using Fin.lastCases with
          | last => exact absurd hl (lt_irrefl _)
          | cast l =>
            rw [Fin.snoc_last, Fin.snoc_castSucc]
            have := Finset.le_sup (f := w 0) (Finset.mem_univ l)
            omega
        | cast l' =>
          induction l using Fin.lastCases with
          | last => exact absurd hl (not_lt.2 (Fin.le_last _))
          | cast l =>
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact (hw₀.mono (le_max_left _ _)).2 l l' (Fin.castSucc_lt_castSucc_iff.1 hl)
      · obtain ⟨t, ht, ht'⟩ := h₃
        refine ⟨t, ht, ?_⟩
        simpa only [Fin.snoc_castSucc, Fin.snoc_last] using ht'
  obtain ⟨c, D₄, hc, hcS⟩ := he.exists_choice hS hD₃
  refine ⟨fun y => (c y).1, .comp .fst hc, fun i => ?_⟩
  refine (he.exists_eq_or_dependsOn (g := fun y => (c y).1) (.comp .fst hc) i).resolve_left ?_
  rintro ⟨D₅, hD₅⟩
  -- the values for the sequence of tuples that differ only at the position `i`
  have hfst (D : ℕ) (w : ℕ → Fin (r + 1) → ℕ) (hD : D₅ ≤ D) (n : ℕ)
      (hw : ∀ a ≤ n, Separated D (w a)) (hw' : ∀ a b, a < b →
        w b = Function.update (w a) i (w b i) ∧ w a i + D ≤ w b i) (a : ℕ) (ha : a ≤ n) :
      (c fun l => e (w a l)).1 = (c fun l => e (w 0 l)).1 := by
    rcases Nat.eq_zero_or_pos a with rfl | ha₀
    · rfl
    · obtain ⟨h₁, h₂⟩ := hw' 0 a ha₀
      have h₃ := (hw a ha).mono hD
      rw [h₁] at h₃ ⊢
      exact (hD₅ _ _ ((hw 0 (by omega)).mono hD) h₃ (by omega)).symm
  rcases he.exists_eq_or_dependsOn (g := fun y => (c y).2) (.comp .snd hc) i with
    ⟨D₆, hD₆⟩ | ⟨D₆, hD₆⟩
  · -- many points with a common coordinate on one curve
    have hsnd (D : ℕ) (w : ℕ → Fin (r + 1) → ℕ) (hD : D₆ ≤ D) (n : ℕ)
        (hw : ∀ a ≤ n, Separated D (w a)) (hw' : ∀ a b, a < b →
          w b = Function.update (w a) i (w b i) ∧ w a i + D ≤ w b i) (a : ℕ) (ha : a ≤ n) :
        (c fun l => e (w a l)).2 = (c fun l => e (w 0 l)).2 := by
      rcases Nat.eq_zero_or_pos a with rfl | ha₀
      · rfl
      · obtain ⟨h₁, h₂⟩ := hw' 0 a ha₀
        have h₃ := (hw a ha).mono hD
        rw [h₁] at h₃ ⊢
        exact (hD₆ _ _ ((hw 0 (by omega)).mono hD) h₃ (by omega)).symm
    induction i using Fin.lastCases with
    | last =>
      let D := max (max D₁ D₄) (max D₅ D₆)
      obtain ⟨w, hw, hw'⟩ := exists_updates (Fin.last r) D T.N
      have hmem (a : Fin (T.N + 1)) : f (e (w a (Fin.last r))) ∈
          {y | ((g fun l => e (w 0 l.castSucc), y), c fun l => e (w 0 l)) ∈ T.I} := by
        have h₁ := (hcS (w a) ((hw a (by omega)).mono (by omega))).2
        have h₂ : (c fun l => e (w a l)) = c fun l => e (w 0 l) :=
          Prod.ext (hfst D w (by omega) _ hw hw' a (by omega))
            (hsnd D w (by omega) _ hw hw' a (by omega))
        have h₃ : (fun l : Fin r => e (w a l.castSucc)) = fun l => e (w 0 l.castSucc) := by
          rcases Nat.eq_zero_or_pos a with h₀ | h₀
          · rw [h₀]
          · funext l
            rw [(hw' 0 a h₀).1, Function.update_of_ne (Fin.castSucc_lt_last l).ne]
        rw [h₂, h₃] at h₁
        exact h₁
      have hne (a b : ℕ) (hab : a < b) (hb : b ≤ T.N) :
          f (e (w a (Fin.last r))) ≠ f (e (w b (Fin.last r))) :=
        hfdep _ _ (((hw a (by omega)).mono (by omega)).1 _)
          (by have := (hw' a b hab).2; omega)
      refine false_of_injective_fin (T.encard_y_le _ _) hmem fun a b hab => ?_
      rcases lt_trichotomy a b with h | h | h
      · exact (hne a b h (by omega) hab).elim
      · exact h
      · exact (hne b a h (by omega) hab.symm).elim
    | cast i =>
      obtain ⟨D₇, hD₇⟩ := hdep i
      let D := max (max D₇ D₄) (max D₅ D₆)
      obtain ⟨w, hw, hw'⟩ := exists_updates i.castSucc D T.N
      have hmem (a : Fin (T.N + 1)) : (g fun l => e (w a l.castSucc)) ∈
          {x | ((x, f (e (w 0 (Fin.last r)))), c fun l => e (w 0 l)) ∈ T.I} := by
        have h₁ := (hcS (w a) ((hw a (by omega)).mono (by omega))).2
        have h₂ : (c fun l => e (w a l)) = c fun l => e (w 0 l) :=
          Prod.ext (hfst D w (by omega) _ hw hw' a (by omega))
            (hsnd D w (by omega) _ hw hw' a (by omega))
        have h₃ : w a (Fin.last r) = w 0 (Fin.last r) := by
          rcases Nat.eq_zero_or_pos a with h₀ | h₀
          · rw [h₀]
          · rw [(hw' 0 a h₀).1, Function.update_of_ne (Fin.castSucc_lt_last i).ne']
        rw [h₂] at h₁
        simp only [h₃] at h₁
        exact h₁
      have hne (a b : ℕ) (hab : a < b) (hb : b ≤ T.N) :
          (g fun l => e (w a l.castSucc)) ≠ g fun l => e (w b l.castSucc) := by
        obtain ⟨h₁, h₂⟩ := hw' a b hab
        have h₃ : (fun l : Fin r => w b l.castSucc) =
            Function.update (fun l : Fin r => w a l.castSucc) i (w b i.castSucc) := by
          funext l
          rcases eq_or_ne l i with rfl | hl
          · rw [Function.update_self]
          · rw [Function.update_of_ne hl, h₁, Function.update_of_ne
              fun h => hl (Fin.castSucc_injective _ h)]
        have h₄ := ((hw b hb).comp_castSucc).mono (show D₇ ≤ D by omega)
        rw [h₃] at h₄
        have h₅ := hD₇ _ _ (((hw a (by omega)).comp_castSucc).mono (by omega)) h₄ (by omega)
        rwa [← h₃] at h₅
      refine false_of_injective_fin (T.encard_x_le _ _) hmem fun a b hab => ?_
      rcases lt_trichotomy a b with h | h | h
      · exact (hne a b h (by omega) hab).elim
      · exact h
      · exact (hne b a h (by omega) hab.symm).elim
  · -- many curves through `P` with the same first component of the parameter
    let D := max D₄ (max D₅ D₆)
    obtain ⟨w, hw, hw'⟩ := exists_updates i D T.N
    have hmem (a : Fin (T.N + 1)) : (c fun l => e (w a l)).2 ∈
        {t₂ | ((u, v), ((c fun l => e (w 0 l)).1, t₂)) ∈ T.I} := by
      have h₁ := (hcS (w a) ((hw a (by omega)).mono (by omega))).1
      rw [← hfst D w (by omega) _ hw hw' a (by omega)]
      exact h₁
    have hne (a b : ℕ) (hab : a < b) (hb : b ≤ T.N) :
        (c fun l => e (w a l)).2 ≠ (c fun l => e (w b l)).2 := by
      obtain ⟨h₁, h₂⟩ := hw' a b hab
      have h₃ := (hw b hb).mono (show D₆ ≤ D by omega)
      rw [h₁] at h₃ ⊢
      exact hD₆ _ _ ((hw a (by omega)).mono (by omega)) h₃ (by omega)
    refine false_of_injective_fin (T.encard_snd_le _ _) hmem fun a b hab => ?_
    rcases lt_trichotomy a b with h | h | h
    · exact (hne a b h (by omega) hab).elim
    · exact h
    · exact (hne b a h (by omega) hab.symm).elim

/-- **Definable maps from the discrete part are eventually constant.** Let `M` be a sort of the
o-minimal structure `U` with a definable family of plane curves such that there is a curve through
almost any two points. Every definable map from `U` to `M` is eventually constant along every
sequence of consecutive elements. -/
theorem IsConsecutive.exists_forall_eq_of_planeFamily (he : IsConsecutive R e) [Infinite M]
    (T : P0021.PlaneFamily L' M) (hT : L.IsDefinableSetOver (univ : Set U) T.I) {f : U → M}
    (hf : L.DefinableOver (univ : Set U) f) : ∃ N, ∀ n, N ≤ n → f (e n) = f (e N) := by
  have hg : L.DefinableOver (univ : Set U) fun y : Fin 1 → U => f (y 0) := hf.comp (.apply 0)
  rcases he.exists_eq_or_dependsOn hg 0 with ⟨D, hD⟩ | h₁
  · have h (n n' : ℕ) (hn : D ≤ n) (hn' : n + D ≤ n') : f (e n) = f (e n') := by
      have h₁ : Separated D fun _ : Fin 1 => n :=
        ⟨fun _ => hn, fun i j hij => absurd hij (by omega)⟩
      have h₂ : Separated D (Function.update (fun _ : Fin 1 => n) 0 n') := by
        refine ⟨fun i => ?_, fun i j hij => absurd hij (by omega)⟩
        rw [Subsingleton.elim i 0, Function.update_self]
        omega
      simpa only [Function.update_self] using hD _ _ h₁ h₂ hn'
    exact ⟨D, fun n hn => (h n (n + D) hn le_rfl).trans (h D (n + D) le_rfl (by omega)).symm⟩
  · exfalso
    obtain ⟨D₁, hD₁⟩ := h₁
    have hfdep (n n' : ℕ) (hn : D₁ ≤ n) (hn' : n + D₁ ≤ n') : f (e n) ≠ f (e n') := by
      have h₁ : Separated D₁ fun _ : Fin 1 => n :=
        ⟨fun _ => hn, fun i j hij => absurd hij (by omega)⟩
      have h₂ : Separated D₁ (Function.update (fun _ : Fin 1 => n) 0 n') := by
        refine ⟨fun i => ?_, fun i j hij => absurd hij (by omega)⟩
        rw [Subsingleton.elim i 0, Function.update_self]
        omega
      simpa only [Function.update_self] using hD₁ _ _ h₁ h₂ hn'
    have hall (r : ℕ) : ∃ g : (Fin (r + 1) → U) → M, L.DefinableOver (univ : Set U) g ∧
        ∀ i, DependsOn e g i := by
      induction r with
      | zero =>
        refine ⟨_, hg, fun i => ?_⟩
        have hi : i = 0 := Fin.ext (by omega)
        rw [hi]
        exact ⟨D₁, hD₁⟩
      | succ r ih =>
        obtain ⟨g, hg, hdep⟩ := ih
        exact he.exists_dependsOn_succ T hT hf hfdep (Nat.succ_pos r) hg hdep
    obtain ⟨k, π, hπ, hπ'⟩ := IsSort.exists_param L U M
    obtain ⟨g, hg, hdep⟩ := hall k
    have := he.le_of_dependsOn hπ hπ' hg hdep
    omega

end P0010
