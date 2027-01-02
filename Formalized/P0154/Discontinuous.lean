module

public import Formalized.P0154.Lift

/-!
# A continuous projective homomorphism would identify transposed operations

At an injective binary operation, continuity and homogeneity reduce the question of its
image to agreement of colors in bounded sizes. A switch applied to two such operations
with zero controls copies the colors of the first. Twisting the first argument before
the switch copies the colors of the second on every moved edge. This does not change
the image of the composite under a projective homomorphism. By moving one edge for
each relevant size we obtain the contradiction.
-/

@[expose] public section

namespace P0154

open FirstOrder FirstOrder.Language Function Finset

noncomputable section

/-- Postcomposition with a unary polymorphism. -/
def post (u : Pol lang 1) (f : Pol lang 2) := comp u (fun _ => f)

/-- Substitution of two binary operations in a third. -/
def combine (w f g : Pol lang 2) := comp w ![f, g]

variable {h : Projective lang} {f g w : Pol lang 2} {u : Pol lang 1}

theorem pick_post (h : Projective lang) (u : Pol lang 1) (f : Pol lang 2) :
    h.pick (post u f) = h.pick f := h.on_comp u (fun _ => f)

theorem pick_combine (h : Projective lang) (w f g : Pol lang 2) (u : Pol lang 1) :
    h.pick (combine w (post u f) g) = h.pick (combine w f g) := by
  have hz : ∀ i : Fin 2, h.pick (![post u f, g] i) = h.pick (![f, g] i) :=
    Fin.forall_fin_two.mpr ⟨pick_post h u f, rfl⟩
  rw [combine, combine, h.on_comp, h.on_comp]
  exact hz _

/-- The subtuple colors suffice at any injective binary operation. -/
theorem finite_colors (hc : h.IsContinuous) (hf : Injective f.val) :
    ∃ n : ℕ, ∀ g : Pol lang 2, Injective g.val →
      (∀ s : Finset (Inputs 2), s.Nonempty → s.card ≤ n →
        q (s.image g.val) = q (s.image f.val)) → h.pick g = h.pick f := by
  obtain ⟨s, hs⟩ := h.continuous_iff.mp hc 2 f
  refine ⟨s.card, fun g hg hcolor => ?_⟩
  obtain ⟨e, he, hmov⟩ := rich.homogeneous s g.val f.val
    (fun _ _ _ _ => hg.eq_iff.trans hf.eq_iff.symm)
    (fun t ht hne => hcolor t hne (card_le_card ht))
  let u : Pol lang 1 :=
    ⟨fun x => e (x 0), Nat.zero_lt_succ _, fun {_} r x hx =>
      ((auto e he).map_rel r (fun i => x i 0)).mpr (hx 0)⟩
  exact (pick_post h u g).symm.trans (hs (post u g) hmov)

/-- Injectivity survives a unary twist. -/
theorem post_injective (hu : Injective u.val) (hf : Injective f.val) :
    Injective (post u f).val := by
  intro x y he
  exact hf (congrFun (hu he) 0)

/-- Injectivity also survives applying the switch. -/
theorem combine_injective (hw : Injective w.val) (hf : Injective f.val) :
    Injective (combine w f g).val := by
  intro x y he
  exact hf (congrFun (hw he) 0)

/-- The finite-set action of a unary twist. -/
theorem post_color {c : ℕ → Bool} (hu : (Rule.shift c).Realized u.val)
    (hf : Injective f.val) (s : Finset (Inputs 2)) (hs : s.Nonempty) :
    q (s.image (post u f).val) =
      ((q (s.image f.val)).1 ^^ twist c (edge s.card), (q (s.image f.val)).2) := by
  exact hu.color s hs (fun _ => f.val) (fun _ => hf)

/-- The switch chooses one of the two data bits. -/
theorem combine_color (hw : Rule.switch.Realized w.val)
    (hf : Injective f.val) (hg : Injective g.val)
    (s : Finset (Inputs 2)) (hs : s.Nonempty) :
    q (s.image (combine w f g).val) =
      (false, if (q (s.image f.val)).1 then (q (s.image g.val)).2 else (q (s.image f.val)).2) := by
  have inj : ∀ i : Fin 2, Injective (![f, g] i).val := Fin.forall_fin_two.mpr ⟨hf, hg⟩
  have h := hw.color s hs (fun i => (![f, g] i).val) inj
  refine h.trans ?_
  change (false, (q (s.image (![f, g]
    (if (q (s.image f.val)).1 then 1 else 0)).val)).2) = _
  split <;> rfl

/-- Binary injections whose outputs have zero control on every nonempty finite set. -/
def Cleared (f : Pol lang 2) : Prop :=
  Injective f.val ∧ ∀ s : Finset (Inputs 2), s.Nonempty → (q (s.image f.val)).1 = false

/-- One switch copies the second operation exactly on the edges moved by the twist.
The image of the resulting operation equals that of the first operation. -/
theorem switch_step (hc : h.IsContinuous) (hf : Cleared f) (hg : Cleared g) (c : ℕ → Bool) :
    ∃ v : Pol lang 2, Cleared v ∧ h.pick v = h.pick f ∧
      ∀ s : Finset (Inputs 2), s.Nonempty →
        q (s.image v.val) =
          if twist c (edge s.card) then q (s.image g.val) else q (s.image f.val) := by
  obtain ⟨w, hw⟩ := Rule.switch.exists_pol
  obtain ⟨u, hu⟩ := (Rule.shift c).exists_pol
  obtain ⟨_, ht⟩ := finite_colors hc hf.1
  have heq : h.pick (combine w f g) = h.pick f := by
    apply ht _ (combine_injective hw.1 hf.1)
    intro s hs _
    rw [combine_color hw hf.1 hg.1 s hs]
    apply Prod.ext <;> simp [hf.2 s hs]
  have hj := post_injective hu.1 hf.1
  refine ⟨combine w (post u f) g, ⟨combine_injective hw.1 hj, ?_⟩,
    (pick_combine h w f g u).trans heq, ?_⟩
  · intro s hs
    rw [combine_color hw hj hg.1 s hs]
  · intro s hs
    rw [combine_color hw hj hg.1 s hs, post_color hu hf.1 s hs]
    cases he : twist c (edge s.card) <;> apply Prod.ext <;> simp [hf.2 s hs, hg.2 s hs]

/-- Every single edge can be moved. -/
theorem movable (e : Edge) : ∃ c, twist c e = true := by
  refine ⟨fun i => decide (e.1 = i), ?_⟩
  by_cases h : e.1 = e.2 <;> simp [twist, h]

/-- Moving finitely many edges suffices to obtain all desired colors through size n. -/
theorem copy_through (hc : h.IsContinuous) (hf : Cleared f) (hg : Cleared g) (n : ℕ) :
    ∃ v : Pol lang 2, Cleared v ∧ h.pick v = h.pick f ∧
      ∀ s : Finset (Inputs 2), s.Nonempty → s.card ≤ n → q (s.image v.val) = q (s.image g.val) := by
  induction n with
  | zero =>
    exact ⟨f, hf, rfl, fun s hs hn => ((card_pos.mpr hs).not_ge hn).elim⟩
  | succ n ih =>
    obtain ⟨v, hv, heq, he⟩ := ih
    obtain ⟨c, hmove⟩ := movable (edge (n + 1))
    obtain ⟨z, hz, hpick, hstep⟩ := switch_step hc hv hg c
    refine ⟨z, hz, hpick.trans heq, fun s hs hn => ?_⟩
    rw [hstep s hs]
    rcases hn.eq_or_lt with he' | hl
    · simp [he', hmove]
    · simp [he s hs (Nat.le_of_lt_succ hl)]

/-- Continuity would force all the indicated binary injections to have the same image. -/
theorem same_pick (hc : h.IsContinuous) (hf : Cleared f) (hg : Cleared g) :
    h.pick f = h.pick g := by
  obtain ⟨n, ht⟩ := finite_colors hc hg.1
  obtain ⟨v, hv, hpick, he⟩ := copy_through hc hf hg n
  exact hpick.symm.trans (ht v hv.1 he)

/-- Swapping the two inputs negates the image coordinate. -/
def transpose (f : Pol lang 2) : Pol lang 2 :=
  comp f (fun i => proj lang i.rev)

theorem Cleared.transpose (hf : Cleared f) : Cleared (P0154.transpose f) := by
  let r : Inputs 2 → Inputs 2 := fun x i => x i.rev
  have hinv : Involutive r := by
    intro x
    funext i
    simp [r]
  refine ⟨hf.1.comp hinv.injective, fun s hs => ?_⟩
  change (q (s.image (f.val ∘ r))).1 = false
  rw [← image_image]
  exact hf.2 _ (hs.image r)

/-- No projective clone homomorphism on the example is continuous. -/
theorem no_continuous (h : Projective lang) : ¬h.IsContinuous := by
  intro hc
  obtain ⟨w, hw⟩ := Rule.switch.exists_pol
  have hf : Cleared w := ⟨hw.1, Rule.switch_zero hw⟩
  have he := same_pick hc hf hf.transpose
  rw [transpose, h.on_comp, h.on_proj] at he
  have hne : ∀ i : Fin 2, i ≠ i.rev := by decide
  exact hne _ he

end

end P0154
