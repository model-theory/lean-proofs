module

public import Formalized.P0010.General.Discrete.Parts

/-!
# The dense part and the discrete part are orthogonal

Let `U` be an o-minimal structure with an arbitrary linear order. We show that the dense part and
the discrete part of `U` (`P0010.densePart`) have no interaction: if `X` is a definable relation
between tuples `d` and `y`, then there are only finitely many different sets
`{y | y is a tuple of elements outside of the dense part and (d, y) ∈ X}` for the tuples `d` of
elements of the dense part (`P0010.finite_sections`).

Suppose that `M` is an infinite sort of `U` such that all definable maps from `U` to `M` are
eventually constant along sequences of consecutive elements. Then `M` is the union of the images of
finitely many definable maps from powers of the dense part
(`P0010.ConstantOnSequences.exists_cover`).
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language

universe u v w w'

namespace P0010

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] [LinearOrder U] [L.IsOrdered]
  [L.OrderedStructure U] [L.IsOMinimal U]

/-- The theorem on the orthogonality of the two parts for one element of the dense part. -/
theorem finite_sections_elem {b : ℕ} {X : Set (U × (Fin b → U))}
    (hX : L.IsDefinableSetOver (univ : Set U) X) :
    {S : Set (Fin b → U) | ∃ d ∈ densePart U,
      S = {y | (∀ j, y j ∉ densePart U) ∧ (d, y) ∈ X}}.Finite := by
  have hd : L.IsDefinableSetOver (univ : Set U) (densePart U) := definable_densePart
  -- the elements where the condition `(d, y) ∈ X` changes
  let Φ : (Fin b → U) → Set U := fun y => {d | d ∈ densePart U ∧
    ¬ ((∀ s, d < s → ∃ t', d < t' ∧ ∀ w, d ≤ w → w ≤ t' → ((w, y) ∈ X ↔ (d, y) ∈ X)) ∧
      ∀ s, s < d → ∃ t', t' < d ∧ ∀ w, t' ≤ w → w ≤ d → ((w, y) ∈ X ↔ (d, y) ∈ X))}
  have hΦ : L.DefinableOver (univ : Set U) Φ := by
    have hXd {Z : Type w} [PlotSpace L U Z] {f : Z → U} {g : Z → Fin b → U}
        (hf : L.DefinableOver (univ : Set U) f) (hg : L.DefinableOver (univ : Set U) g) :
        L.DefinableOver (univ : Set U) fun z => (f z, g z) ∈ X :=
      DefinableOver.comp hX (hf.prodMk hg)
    refine .ofPred (P := fun (y : Fin b → U) d => d ∈ densePart U ∧
      ¬ ((∀ s, d < s → ∃ t', d < t' ∧ ∀ w, d ≤ w → w ≤ t' → ((w, y) ∈ X ↔ (d, y) ∈ X)) ∧
        ∀ s, s < d → ∃ t', t' < d ∧ ∀ w, t' ≤ w → w ≤ d → ((w, y) ∈ X ↔ (d, y) ∈ X)))
      (.and (hd.comp .snd) (.not (.and ?_ ?_)))
    · refine .forall_elem (P := fun (p : (Fin b → U) × U) s => p.2 < s → ∃ t', p.2 < t' ∧
        ∀ w, p.2 ≤ w → w ≤ t' → ((w, p.1) ∈ X ↔ (p.2, p.1) ∈ X)) (.imp (.lt (.comp .snd .fst) .snd)
          (.exists_elem (P := fun (q : ((Fin b → U) × U) × U) t' => q.1.2 < t' ∧
            ∀ w, q.1.2 ≤ w → w ≤ t' → ((w, q.1.1) ∈ X ↔ (q.1.2, q.1.1) ∈ X))
              (.and (.lt (.comp .snd (.comp .fst .fst)) .snd) (.forall_elem
                (P := fun (r : (((Fin b → U) × U) × U) × U) w => r.1.1.2 ≤ w → w ≤ r.2 →
                  ((w, r.1.1.1) ∈ X ↔ (r.1.1.2, r.1.1.1) ∈ X)) ?_))))
      have h₁ : L.DefinableOver (univ : Set U)
          fun q : ((((Fin b → U) × U) × U) × U) × U => q.1.1.1.1 :=
        .comp .fst (.comp .fst (.comp .fst .fst))
      have h₂ : L.DefinableOver (univ : Set U)
          fun q : ((((Fin b → U) × U) × U) × U) × U => q.1.1.1.2 :=
        .comp .snd (.comp .fst (.comp .fst .fst))
      exact .imp (.le h₂ .snd) (.imp (.le .snd (.comp .snd .fst)) (.iff (hXd .snd h₁) (hXd h₂ h₁)))
    · refine .forall_elem (P := fun (p : (Fin b → U) × U) s => s < p.2 → ∃ t', t' < p.2 ∧
        ∀ w, t' ≤ w → w ≤ p.2 → ((w, p.1) ∈ X ↔ (p.2, p.1) ∈ X)) (.imp (.lt .snd (.comp .snd .fst))
          (.exists_elem (P := fun (q : ((Fin b → U) × U) × U) t' => t' < q.1.2 ∧
            ∀ w, t' ≤ w → w ≤ q.1.2 → ((w, q.1.1) ∈ X ↔ (q.1.2, q.1.1) ∈ X))
              (.and (.lt .snd (.comp .snd (.comp .fst .fst))) (.forall_elem
                (P := fun (r : (((Fin b → U) × U) × U) × U) w => r.2 ≤ w → w ≤ r.1.1.2 →
                  ((w, r.1.1.1) ∈ X ↔ (r.1.1.2, r.1.1.1) ∈ X)) ?_))))
      have h₁ : L.DefinableOver (univ : Set U)
          fun q : ((((Fin b → U) × U) × U) × U) × U => q.1.1.1.1 :=
        .comp .fst (.comp .fst (.comp .fst .fst))
      have h₂ : L.DefinableOver (univ : Set U)
          fun q : ((((Fin b → U) × U) × U) × U) × U => q.1.1.1.2 :=
        .comp .snd (.comp .fst (.comp .fst .fst))
      exact .imp (.le (.comp .snd .fst) .snd) (.imp (.le .snd h₂) (.iff (hXd .snd h₁) (hXd h₂ h₁)))
  have hΦfin (y : Fin b → U) : (Φ y).Finite := by
    by_contra hinf
    have hA : L.IsDefinableSetOver (univ : Set U) {w | (w, y) ∈ X} :=
      DefinableOver.comp hX (g := fun w => (w, y)) (.prodMk .id (.const_sort y))
    obtain ⟨I, hIΦ, -, hIinf, hI⟩ :=
      exists_infinite_convex (hΦ.isDefinableSetOver (.const_sort y)) hinf
    -- an infinite convex set on which the condition is constant
    obtain ⟨J, hJI, hJ, hJinf, hconst⟩ : ∃ J ⊆ I, J.OrdConnected ∧ J.Infinite ∧
        ∀ w ∈ J, ∀ w' ∈ J, ((w, y) ∈ X ↔ (w', y) ∈ X) := by
      by_cases h : {w | w ∈ I ∧ (w, y) ∈ X}.Infinite
      · obtain ⟨J, hJI, hJ, hJinf, -⟩ :=
          exists_infinite_convex (L := L) (S := {w | w ∈ I ∧ (w, y) ∈ X}) (.and hI hA) h
        exact ⟨J, fun w hw => (hJI hw).1, hJ, hJinf, fun w hw w' hw' =>
          ⟨fun _ => (hJI hw').2, fun _ => (hJI hw).2⟩⟩
      · have h' : {w | w ∈ I ∧ ¬ (w, y) ∈ X}.Infinite := fun h' =>
          hIinf (((not_infinite.1 h).union h').subset fun w hw => by
            by_cases hwX : (w, y) ∈ X
            · exact .inl ⟨hw, hwX⟩
            · exact .inr ⟨hw, hwX⟩)
        obtain ⟨J, hJI, hJ, hJinf, -⟩ :=
          exists_infinite_convex (L := L) (S := {w | w ∈ I ∧ ¬ (w, y) ∈ X}) (.and hI (.not hA)) h'
        exact ⟨J, fun w hw => (hJI hw).1, hJ, hJinf, fun w hw w' hw' =>
          ⟨fun h => ((hJI hw).2 h).elim, fun h => ((hJI hw').2 h).elim⟩⟩
    obtain ⟨x, hx, x', hx', hxx'⟩ := hJinf.nontrivial.exists_lt
    obtain ⟨c, hxc, hcx'⟩ : ∃ c, x < c ∧ c < x' := by
      by_contra! hcon
      exact (hIΦ (hJI hx)).1.1 x' ⟨hxx', fun c hc hc' => absurd hc' (not_lt.2 (hcon c hc))⟩
    have hc : c ∈ J := hJ.out hx hx' ⟨hxc.le, hcx'.le⟩
    refine (hIΦ (hJI hc)).2 ⟨fun _ _ => ⟨x', hcx', fun w hw hw' => ?_⟩,
      fun _ _ => ⟨x, hxc, fun w hw hw' => ?_⟩⟩
    · exact hconst w (hJ.out hc hx' ⟨hw, hw'⟩) c hc
    · exact hconst w (hJ.out hx hc ⟨hw, hw'⟩) c hc
  have hB := (constantOnSequences_densePart (L := L) (U := U)).finite_iUnion_tuple hΦ
    fun y _ => ⟨hΦfin y, fun d hd => hd.1⟩
  set B : Set U := ⋃ y ∈ {y : Fin b → U | ∀ i, y i ∉ densePart U}, Φ y with hBdef
  have hBd : L.IsDefinableSetOver (univ : Set U) B :=
    .of_finite hB fun _ _ => .eq .id (.const_sort _)
  obtain ⟨P, ℐ, hP, hℐ, hI, hsub⟩ :=
    exists_finite_convex (L := L) (S := {d | d ∈ densePart U ∧ d ∉ B}) (.and hd (.not hBd))
  let sec : U → Set (Fin b → U) := fun d => {y | (∀ j, y j ∉ densePart U) ∧ (d, y) ∈ X}
  have hconst : ∀ I ∈ ℐ, ∀ d ∈ I, ∀ d' ∈ I, sec d = sec d' := by
    intro I hI' d hd' d' hd''
    ext y
    refine and_congr_right fun hy => ?_
    have h₁ : (d, y) ∈ X ↔ (d', y) ∈ X := by
      refine iff_of_eq (eq_of_locally_eq (L := L) (Φ := fun t => (t, y) ∈ X) (fun y₀ => ?_)
        (hI I hI').1 (fun t ht ⟨s, _, hts⟩ => ?_) (fun t ht ⟨s, _, hst⟩ => ?_) d hd' d' hd'')
      · refine (congrArg (L.DefinableOver (univ : Set U)) (funext fun t => propext ?_)).mp
          (.iff (DefinableOver.comp hX (.prodMk .id (.const_sort y)))
            (.const_prop ((y₀, y) ∈ X)))
        exact ⟨fun h => propext h, fun h => iff_of_eq h⟩
      all_goals
        have ht' := (hI I hI').2.2 ht
        have ht'' : t ∉ Φ y := fun h => ht'.2 (mem_biUnion (x := y) hy h)
        have h₂ := not_not.1 fun h => ht'' ⟨ht'.1, h⟩
      · obtain ⟨t', h₃, h₄⟩ := h₂.1 s hts
        exact ⟨t', h₃, fun w hw hw' => propext (h₄ w hw hw')⟩
      · obtain ⟨t', h₃, h₄⟩ := h₂.2 s hst
        exact ⟨t', h₃, fun w hw hw' => propext (h₄ w hw hw')⟩
    exact h₁
  refine (((hB.union hP).image sec).union (hℐ.biUnion (t := fun I => sec '' I)
    fun I hI' => Set.Subsingleton.finite ?_)).subset ?_
  · rintro _ ⟨d, hd', rfl⟩ _ ⟨d', hd'', rfl⟩
    exact hconst I hI' d hd' d' hd''
  · rintro S ⟨d, hd', rfl⟩
    by_cases hdB : d ∈ B
    · exact .inl ⟨d, .inl hdB, rfl⟩
    · rcases hsub ⟨hd', hdB⟩ with h | ⟨I, hI', hdI⟩
      · exact .inl ⟨d, .inr h, rfl⟩
      · exact .inr (mem_biUnion hI' ⟨d, hdI, rfl⟩)

/-- **The dense part and the discrete part are orthogonal.** Let `X` be a definable relation between
tuples `d` and `y`. For the tuples `d` of elements of the dense part there are only finitely many
different sets of all tuples `y` of elements outside of the dense part with `(d, y) ∈ X`. -/
theorem finite_sections {a b : ℕ} {X : Set ((Fin a → U) × (Fin b → U))}
    (hX : L.IsDefinableSetOver (univ : Set U) X) :
    {S : Set (Fin b → U) | ∃ d : Fin a → U, (∀ i, d i ∈ densePart U) ∧
      S = {y | (∀ j, y j ∉ densePart U) ∧ (d, y) ∈ X}}.Finite := by
  have hd : L.IsDefinableSetOver (univ : Set U) (densePart U) := definable_densePart
  induction a with
  | zero =>
    refine (finite_singleton {y : Fin b → U | (∀ j, y j ∉ densePart U) ∧ (![], y) ∈ X}).subset ?_
    rintro S ⟨d, -, rfl⟩
    rw [Subsingleton.elim d (![] : Fin 0 → U)]
    rfl
  | succ a ih =>
    -- the sections for a fixed first element
    have hX₁ (d₁ : U) : L.IsDefinableSetOver (univ : Set U)
        {p : (Fin a → U) × (Fin b → U) | (Matrix.vecCons d₁ p.1, p.2) ∈ X} :=
      DefinableOver.comp hX (g := fun p : (Fin a → U) × (Fin b → U) => (Matrix.vecCons d₁ p.1, p.2))
        (.prodMk (.vecCons (.const_sort d₁) .fst) .snd)
    have hF (d₁ : U) := ih (hX₁ d₁)
    -- the equivalence relation of all tuples that cannot be distinguished by these sections
    let E : Set (U × (Fin (b + b) → U)) := {p | ∀ d' : Fin a → U, (∀ i, d' i ∈ densePart U) →
      ((Matrix.vecCons p.1 d', fun j => p.2 (Fin.castAdd b j)) ∈ X ↔
        (Matrix.vecCons p.1 d', fun j => p.2 (Fin.natAdd b j)) ∈ X)}
    have hE : L.IsDefinableSetOver (univ : Set U) E := by
      refine .forall_tuple (P := fun (p : U × (Fin (b + b) → U)) (d' : Fin a → U) =>
        (∀ i, d' i ∈ densePart U) →
          ((Matrix.vecCons p.1 d', fun j => p.2 (Fin.castAdd b j)) ∈ X ↔
            (Matrix.vecCons p.1 d', fun j => p.2 (Fin.natAdd b j)) ∈ X))
        (.imp (.forall_finite fun i => DefinableOver.comp hd ((DefinableOver.apply i).comp .snd))
          (.iff (DefinableOver.comp hX (.prodMk (.vecCons (.comp .fst .fst) .snd)
            (.pi fun j => ?_))) (DefinableOver.comp hX (.prodMk (.vecCons (.comp .fst .fst) .snd)
              (.pi fun j => ?_)))))
      · exact (DefinableOver.apply _).comp (.comp .snd .fst)
      · exact (DefinableOver.apply _).comp (.comp .snd .fst)
    have hEfin := finite_sections_elem hE
    -- a set of tuples that respects one of these equivalence relations
    let sat : Set (Fin (b + b) → U) → Set (Set (Fin b → U)) := fun T =>
      {S | (∀ y ∈ S, ∀ j, y j ∉ densePart U) ∧ ∀ y y', Fin.append y y' ∈ T → (y ∈ S ↔ y' ∈ S)}
    have hsat : ∀ T ∈ {S : Set (Fin (b + b) → U) | ∃ d ∈ densePart U,
        S = {y | (∀ j, y j ∉ densePart U) ∧ (d, y) ∈ E}}, (sat T).Finite := by
      rintro _ ⟨v, hv, rfl⟩
      have := (hF v).to_subtype
      let ρ : (Fin b → U) → ({S : Set (Fin b → U) | ∃ d : Fin a → U, (∀ i, d i ∈ densePart U) ∧
        S = {y | (∀ j, y j ∉ densePart U) ∧ (d, y) ∈
          {p : (Fin a → U) × (Fin b → U) | (Matrix.vecCons v p.1, p.2) ∈ X}}} → Prop) :=
        fun y S => y ∈ S.1
      refine (Set.finite_range fun T : Set (_ → Prop) =>
        {y : Fin b → U | (∀ j, y j ∉ densePart U) ∧ ρ y ∈ T}).subset ?_
      rintro S ⟨hS, hS'⟩
      refine ⟨ρ '' S, ?_⟩
      ext y
      constructor
      · rintro ⟨hy, y', hy', hρ⟩
        refine (hS' y' y ⟨fun j => ?_, fun d' hd' => ?_⟩).1 hy'
        · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
          · rw [Fin.append_left]
            exact hS y' hy' i
          · rw [Fin.append_right]
            exact hy i
        · have h₁ := congrFun hρ ⟨_, d', hd', rfl⟩
          have h₂ : ((∀ j, y' j ∉ densePart U) ∧ (Matrix.vecCons v d', y') ∈ X) ↔
              ((∀ j, y j ∉ densePart U) ∧ (Matrix.vecCons v d', y) ∈ X) := iff_of_eq h₁
          simp only [Fin.append_left, Fin.append_right]
          exact ⟨fun h => (h₂.1 ⟨hS y' hy', h⟩).2, fun h => (h₂.2 ⟨hy, h⟩).2⟩
      · intro hy
        exact ⟨hS y hy, y, hy, rfl⟩
    refine (hEfin.biUnion hsat).subset ?_
    rintro S ⟨d, hd', rfl⟩
    refine mem_biUnion ⟨d 0, hd' 0, rfl⟩ ⟨fun y hy => hy.1, fun y y' hyy' => ?_⟩
    obtain ⟨h₁, h₂⟩ := hyy'
    have h₃ := h₂ (Fin.tail d) fun i => hd' i.succ
    simp only [Fin.append_left, Fin.append_right] at h₃
    rw [show Matrix.vecCons (d 0) (Fin.tail d) = d from Fin.cons_self_tail d] at h₃
    have h₄ : ∀ j, y j ∉ densePart U := fun j => by
      have h₅ := h₁ (Fin.castAdd b j)
      rwa [Fin.append_left] at h₅
    have h₅ : ∀ j, y' j ∉ densePart U := fun j => by
      have h₅ := h₁ (Fin.natAdd b j)
      rwa [Fin.append_right] at h₅
    exact ⟨fun h => ⟨h₅, h₃.1 h.2⟩, fun h => ⟨h₄, h₃.2 h.2⟩⟩

omit [L.IsOMinimal U] [L.OrderedStructure U] [L.IsOrdered] [LinearOrder U] in
/-- The tuple that takes the coordinates in `A` from one tuple and the other coordinates from a
second tuple depends definably on the two tuples. -/
theorem definableOver_piecewise {n : ℕ} (A : Set (Fin n)) [∀ i, Decidable (i ∈ A)] {Z : Type*}
    [PlotSpace L U Z] {f g : Z → Fin n → U} (hf : L.DefinableOver (univ : Set U) f)
    (hg : L.DefinableOver (univ : Set U) g) :
    L.DefinableOver (univ : Set U) fun z => A.piecewise (f z) (g z) := by
  refine .pi fun i => ?_
  by_cases hi : i ∈ A
  · simp only [piecewise, hi, ite_true]
    exact (DefinableOver.apply i).comp hf
  · simp only [piecewise, hi, ite_false]
    exact (DefinableOver.apply i).comp hg

/-- **The dense part covers the sort.** Let `M` be an infinite sort such that definable maps from
`U` to `M` are eventually constant along all sequences of consecutive elements. Then `M` is the
union of the images of finitely many definable maps from powers of the dense part. -/
theorem ConstantOnSequences.exists_cover {M : Type w'} [PlotSpace L U M] [IsSort L U M]
    [Infinite M] (h : ConstantOnSequences L U (univ : Set M)) :
    ∃ (K m : ℕ) (c : Fin K → (Fin m → U) → M), (∀ k, L.DefinableOver (univ : Set U) (c k)) ∧
      ∀ v, ∃ k x, (∀ i, x i ∈ densePart U) ∧ c k x = v := by
  classical
  obtain ⟨n, π, hπ, hπd⟩ := IsSort.exists_param L U M
  have hY (A : Set (Fin n)) : ∃ Y : Set (Fin n → U), Y.Finite ∧ ∀ d : Fin n → U,
      (∀ i, d i ∈ densePart U) → ∀ y : Fin n → U, (∀ i, y i ∉ densePart U) →
        ∃ y₀ ∈ Y, π (A.piecewise d y) = π (A.piecewise d y₀) := by
    have hX : L.IsDefinableSetOver (univ : Set U) {p : (Fin n → U) × (Fin (n + n) → U) |
        π (A.piecewise p.1 fun j => p.2 (Fin.castAdd n j)) =
          π (A.piecewise p.1 fun j => p.2 (Fin.natAdd n j))} :=
      .eq_sort (hπd.comp (definableOver_piecewise A .fst (.pi fun j =>
        (DefinableOver.apply _).comp .snd))) (hπd.comp (definableOver_piecewise A .fst
          (.pi fun j => (DefinableOver.apply _).comp .snd)))
    have hfin := finite_sections hX
    have := hfin.to_subtype
    have hE : ∀ E : {S : Set (Fin (n + n) → U) | ∃ d : Fin n → U, (∀ i, d i ∈ densePart U) ∧
        S = {y | (∀ j, y j ∉ densePart U) ∧ (d, y) ∈ {p : (Fin n → U) × (Fin (n + n) → U) |
          π (A.piecewise p.1 fun j => p.2 (Fin.castAdd n j)) =
            π (A.piecewise p.1 fun j => p.2 (Fin.natAdd n j))}}},
        ∃ Y : Set (Fin n → U), Y.Finite ∧ ∀ y : Fin n → U, (∀ i, y i ∉ densePart U) →
          ∃ y₀ ∈ Y, Fin.append y y₀ ∈ E.1 := by
      rintro ⟨_, d, hd, rfl⟩
      have h₁ : (⋃ y ∈ {y : Fin n → U | ∀ i, y i ∉ densePart U},
          ({π (A.piecewise d y)} : Set M)).Finite :=
        h.finite_iUnion_tuple (Φ := fun y => {π (A.piecewise d y)}) (.ofPred
          (P := fun y z => z = π (A.piecewise d y)) (.eq_sort .snd (hπd.comp
            (definableOver_piecewise A (.const_sort d) .fst))))
              fun y _ => ⟨finite_singleton _, subset_univ _⟩
      rw [← image_eq_iUnion] at h₁
      obtain ⟨Y, hYsub, hYbij⟩ := SurjOn.exists_bijOn_subset
        (surjOn_image (fun y => π (A.piecewise d y)) {y : Fin n → U | ∀ i, y i ∉ densePart U})
      refine ⟨Y, hYbij.finite_iff_finite.2 h₁, fun y hy => ?_⟩
      obtain ⟨y₀, hy₀, hyy₀⟩ := hYbij.surjOn ⟨y, hy, rfl⟩
      refine ⟨y₀, hy₀, fun j => ?_, ?_⟩
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · rw [Fin.append_left]
          exact hy i
        · rw [Fin.append_right]
          exact hYsub hy₀ i
      · simp only [mem_ofPred_eq, Fin.append_left, Fin.append_right]
        exact hyy₀.symm
    choose Y hYfin hY using hE
    refine ⟨⋃ E, Y E, Set.finite_iUnion hYfin, fun d hd y hy => ?_⟩
    obtain ⟨y₀, hy₀, -, h₁⟩ := hY ⟨_, d, hd, rfl⟩ y hy
    simp only [mem_ofPred_eq, Fin.append_left, Fin.append_right] at h₁
    exact ⟨y₀, mem_iUnion.2 ⟨_, hy₀⟩, h₁⟩
  choose Y hYfin hY using hY
  -- the finite set of the maps that we use
  let 𝒞 : Set ((Fin n → U) → M) :=
    {π} ∪ ⋃ A : Set (Fin n), (fun y₀ d => π (A.piecewise d y₀)) '' Y A
  have h𝒞 : 𝒞.Finite := (finite_singleton π).union (Set.finite_iUnion fun A => (hYfin A).image _)
  have h𝒞d : ∀ c ∈ 𝒞, L.DefinableOver (univ : Set U) c := by
    rintro c (rfl | hc)
    · exact hπd
    · obtain ⟨A, y₀, -, rfl⟩ := mem_iUnion.1 hc
      exact hπd.comp (definableOver_piecewise A .id (.const_sort y₀))
  have := h𝒞.to_subtype
  obtain ⟨K, ⟨φ⟩⟩ := Finite.exists_equiv_fin 𝒞
  refine ⟨K, n, fun k => (φ.symm k).1, fun k => h𝒞d _ (φ.symm k).2, fun v => ?_⟩
  suffices hs : ∃ c ∈ 𝒞, ∃ x : Fin n → U, (∀ i, x i ∈ densePart U) ∧ c x = v by
    obtain ⟨c, hc, x, hx, hcx⟩ := hs
    refine ⟨φ ⟨c, hc⟩, x, hx, ?_⟩
    change (φ.symm (φ ⟨c, hc⟩)).1 x = v
    rwa [φ.symm_apply_apply]
  obtain ⟨z, rfl⟩ := hπ v
  by_cases hz : ∀ i, z i ∈ densePart U
  · exact ⟨π, .inl rfl, z, hz, rfl⟩
  push Not at hz
  obtain ⟨i₀, hi₀⟩ := hz
  -- the dense part is not empty, because `M` is infinite
  obtain ⟨d₀, hd₀⟩ : (densePart U).Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    have h₁ := h.finite_iUnion_tuple (Φ := fun y : Fin n → U => {π y}) (.ofPred
      (P := fun y z => z = π y) (.eq_sort .snd (hπd.comp .fst)))
        fun y _ => ⟨finite_singleton _, subset_univ _⟩
    refine (infinite_univ (α := M)) (h₁.subset fun v _ => ?_)
    obtain ⟨y, rfl⟩ := hπ v
    exact mem_biUnion (x := y) (fun i => by rw [hcon]; exact notMem_empty _) rfl
  let A : Set (Fin n) := {i | z i ∈ densePart U}
  let d : Fin n → U := fun i => if z i ∈ densePart U then z i else d₀
  let y : Fin n → U := fun i => if z i ∈ densePart U then z i₀ else z i
  have hd (i : Fin n) : d i ∈ densePart U := by
    simp only [d]
    split_ifs with hi
    · exact hi
    · exact hd₀
  have hy (i : Fin n) : y i ∉ densePart U := by
    simp only [y]
    split_ifs with hi
    · exact hi₀
    · exact hi
  have hzm : A.piecewise d y = z := by
    funext i
    by_cases hi : z i ∈ densePart U
    · simp [A, d, hi]
    · simp [A, y, hi]
  obtain ⟨y₀, hy₀, h₁⟩ := hY A d hd y hy
  rw [hzm] at h₁
  exact ⟨_, .inr (mem_iUnion.2 ⟨A, y₀, hy₀, rfl⟩), d, hd, h₁.symm⟩

end P0010
