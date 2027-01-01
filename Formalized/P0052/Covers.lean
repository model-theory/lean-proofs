module

public import Formalized.Common.EncardUnion
public import Formalized.P0052.Step

/-!
# P0052: counting traces

By induction on `n` we count the traces on a finite set `J` of the members of a definable family
that depends on `n` elements of the monster model (`P0052.exists_encard_traces_le`). In each step
one of these elements is replaced by a member of `J`, so the number of the traces is multiplied by
at most a constant times the number of elements of `J`.
-/

@[expose] public section

open Set Cardinal FirstOrder

namespace P0052

universe u v

variable {L : Language.{u, v}} {κ : Cardinal.{max u v}} {𝕄 : Type (max u v)} [L.Structure 𝕄]

/-- **Counting.** Let a definable family of subsets of a power of `𝕄` depend on `n` elements `b` and
on a tuple `c`, and let it have at most `p` members for all `b` and `c`. Then there is a constant
`C` such that, for all `c` and for every finite nonempty set `J`, the members of the family that
belong to `c` and to any `b` have at most `C * |J| ^ n` different traces on `J`. -/
theorem exists_encard_traces_le (h𝕄 : L.IsMonster κ 𝕄) (hκ : ℵ₀ < κ) (hL : L.card < κ)
    (hB : HasUniformBalls L 𝕄) (n : ℕ) {ε ω ζ : Type} [Finite ε] [Finite ω] [Finite ζ]
    {E : (ε → 𝕄) → (Fin n → 𝕄) → (ζ → 𝕄) → Prop}
    {χ : (ω → 𝕄) → (ε → 𝕄) → (Fin n → 𝕄) → (ζ → 𝕄) → Prop}
    (hE : L.DefinableMap 𝕄 fun x : (ε → 𝕄) × (Fin n → 𝕄) × (ζ → 𝕄) => E x.1 x.2.1 x.2.2)
    (hχ : L.DefinableMap 𝕄 fun x : (ω → 𝕄) × (ε → 𝕄) × (Fin n → 𝕄) × (ζ → 𝕄) =>
      χ x.1 x.2.1 x.2.2.1 x.2.2.2)
    {p : ℕ} (hp : ∀ b c, (familyOf E χ b c).encard ≤ p) :
    ∃ C : ℕ, ∀ (c : ζ → 𝕄) (J : Finset (ω → 𝕄)), J.Nonempty →
      {Z | ∃ b e, E e b c ∧ {i | i ∈ J ∧ χ i e b c} = Z}.encard ≤ (C * J.card ^ n : ℕ) := by
  induction n generalizing ε ζ p with
  | zero =>
    refine ⟨p, fun c J _ => ?_⟩
    rw [pow_zero, mul_one]
    refine le_trans ?_ ((encard_image_le (fun Z => {i | i ∈ J ∧ i ∈ Z}) _).trans
      (hp default c))
    refine encard_le_encard ?_
    rintro _ ⟨b, e, he, rfl⟩
    obtain rfl : b = default := Subsingleton.elim _ _
    exact ⟨_, ⟨e, he, rfl⟩, rfl⟩
  | succ n ih =>
    -- The last of the `n + 1` elements is eliminated.
    obtain ⟨ε', ι, _, _, E', χ', p', hE', hχ', hp', hstep⟩ := exists_step h𝕄 hκ hL hB
      (E := fun e u (a : Fin n ⊕ ζ → 𝕄) =>
        E e (Fin.snoc (fun k => a (.inl k)) u) fun z => a (.inr z))
      (χ := fun i e u (a : Fin n ⊕ ζ → 𝕄) =>
        χ i e (Fin.snoc (fun k => a (.inl k)) u) fun z => a (.inr z))
      (by fun_prop) (by fun_prop) (fun u a => hp _ _)
    have := Fintype.ofFinite ι
    choose C hC using fun k => ih
      (E := fun e' b (c : ζ ⊕ ω → 𝕄) =>
        E' k e' (Sum.elim b fun z => c (.inl z)) fun w => c (.inr w))
      (χ := fun i e' b (c : ζ ⊕ ω → 𝕄) =>
        χ' k i e' (Sum.elim b fun z => c (.inl z)) fun w => c (.inr w))
      (by have := hE' k; fun_prop) (by have := hχ' k; fun_prop) (fun b c => hp' k _ _)
    refine ⟨Fintype.card ι * ∑ k, C k, fun c J hJ => ?_⟩
    have hsub : {Z | ∃ b e, E e b c ∧ {i | i ∈ J ∧ χ i e b c} = Z} ⊆
        ⋃ x ∈ ((Finset.univ ×ˢ J : Finset (ι × (ω → 𝕄))) : Set (ι × (ω → 𝕄))),
          {Z | ∃ b e', E' x.1 e' (Sum.elim b c) x.2 ∧
            {i | i ∈ J ∧ χ' x.1 i e' (Sum.elim b c) x.2} = Z} := by
      rintro _ ⟨b, e, he, rfl⟩
      obtain ⟨i, hi, k, e', he', h⟩ := hstep (Sum.elim (Fin.init b) c) (b (Fin.last n)) e
        (by simpa using he) J hJ
      simp only [mem_iUnion]
      refine ⟨(k, i), by simpa using hi, Fin.init b, e', he', ?_⟩
      ext i'
      simp only [mem_ofPred_eq]
      refine and_congr_right fun hi' => ?_
      simpa using (h i' hi').symm
    have hle (x : ι × (ω → 𝕄)) : {Z | ∃ b e', E' x.1 e' (Sum.elim b c) x.2 ∧
        {i | i ∈ J ∧ χ' x.1 i e' (Sum.elim b c) x.2} = Z}.encard ≤
          ((∑ k, C k) * J.card ^ n : ℕ) :=
      (hC x.1 (Sum.elim c x.2) J hJ).trans (by
        exact_mod_cast Nat.mul_le_mul_right _
          (Finset.single_le_sum (f := C) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x.1)))
    refine (encard_le_encard hsub).trans ((encard_biUnion_le_mul
      (encard_coe_eq_coe_finsetCard _).le fun x _ => hle x).trans (le_of_eq ?_))
    rw [Finset.card_product, Finset.card_univ]
    push_cast
    ring

end P0052
