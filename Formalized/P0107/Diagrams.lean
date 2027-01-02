module

public import Formalized.P0107.Sentence

/-!
# Counting all subformula diagrams

For a fixed tuple, each ordered pair stores one finite set and one bit.
This determines the induced relation table, even on tuples with repetitions.
Locality of the chosen schema then supplies the entire named diagram.
-/

@[expose] public section

set_option maxHeartbeats 2000000
open Transfer Transfer.Normal Transfer.Relational
open scoped symmDiff Classical
namespace P0107

instance : Countable (Σ n, Rel n) := by
  let e : Option Flip → Σ n, Rel n
    | none => ⟨2,.mark⟩
    | some g => ⟨2,.edge g⟩
  apply Function.Surjective.countable (f := e)
  rintro ⟨n,r⟩
  cases r with
  | mark => exact ⟨none,rfl⟩
  | edge g => exact ⟨some g,rfl⟩

private theorem unique_move {M : Board} (hm : Valid M) {x y : ℕ} {g h : Flip}
    (p : move M g x y) (q : move M h x y) : g = h :=
  symmDiff_eq_bot.mp ((hm.zero _ _ _ (hm.triangle _ _ _ _ _ p q)).mpr rfl)

theorem diagrams {σ : Formula Rel 0} (hσ : Syntax.Good σ)
    (h : ∀ c : Code Rel, c ∈ models σ ↔ Valid (read c)) :
    DiagramTypes.CountableDiagrams σ := by
  intro m
  apply Set.countable_iUnion
  intro x
  let M (a : models σ) := read a.val
  have ok (a : models σ) : Valid (M a) := (h a.val).mp a.property
  choose g hg using fun (a : models σ) (i j : Fin m) => (ok a).reach (x i) (x j)
  let code (a : models σ) := fun i j => (g a i j,a.val ⟨⟨2,.mark⟩,![x i,x j]⟩)
  have same {a b : models σ} (he : code a = code b) : Syntax.OnTuple (M a) (M b) x := by
    intro n r v
    cases r with
    | edge t =>
      have hv : x ∘ v = ![x (v 0),x (v 1)] := funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)
      rw [hv]
      have e : g a (v 0) (v 1) = g b (v 0) (v 1) :=
        congrArg Prod.fst (congrFun (congrFun he (v 0)) (v 1))
      refine ⟨fun p => ?_, fun p => ?_⟩
      · rw [unique_move (ok a) p (hg _ _ _),e]
        exact hg _ _ _
      · rw [unique_move (ok b) p (hg _ _ _),← e]
        exact hg _ _ _
    | mark =>
      have hv : x ∘ v = ![x (v 0),x (v 1)] := funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)
      rw [hv]
      have e := congrArg Prod.snd (congrFun (congrFun he (v 0)) (v 1))
      exact iff_of_eq (congrArg (· = true) e)
  have stable {a b : models σ} (he : code a = code b) : induced σ x a = induced σ x b := by
    have models_all (a : models σ) (v : Fin 0 → ℕ) : σ.eval (M a) v := by
      rw [Subsingleton.elim v Fin.elim0]
      exact a.property
    have hx := same he
    have hs := hσ _ _ x hx (models_all a) (models_all b)
    apply Prod.ext
    · funext k r v
      exact propext (hx k r v)
    · funext k p v
      exact propext (hs k p.val (p.property p.val.self_mem) v)
  let f (i : Set.range code) := induced σ x i.property.choose
  apply (Set.countable_range f).mono
  rintro _ ⟨a,rfl⟩
  let i : Set.range code := ⟨code a,Set.mem_range_self a⟩
  exact ⟨i,stable i.property.choose_spec⟩

end P0107
