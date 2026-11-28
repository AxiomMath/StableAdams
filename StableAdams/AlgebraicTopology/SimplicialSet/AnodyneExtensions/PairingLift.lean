module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RelativeCellComplex
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Relative lifting along the rank filtration of a pairing, one cell at a time

Let `P` be a proper pairing of `A ⊆ X` with a rank function `f` into `ℕ`. Given `a : A → E` over
`b : X → B`, suppose that for every stage `j`, every extension `φ` of `a` to the `j`-th filtration
stage over `b`, and every cell `c` of rank `j`, the horn problem of `c` (its horn mapped by `φ`,
its simplex mapped by `b`) has a filler. Then `a` extends to `X` over `b`. Each successor stage is
the pushout of the coproduct of the horn inclusions of its cells, and `X` is the colimit of the
stages. Unlike the closure of a lifting class, the fillers may depend on the specific horn data.
-/

open CategoryTheory Limits Simplicial

namespace StableAdams.SectionedFibrationClassification

namespace PairingLift

universe u

open SSet

variable {X E B : SSet.{u}} {A : X.Subcomplex} {P : A.Pairing} [P.IsProper] (f : P.RankFunction ℕ)
  (p : E ⟶ B) (b : X ⟶ B) (a : (A : SSet.{u}) ⟶ E)

/-- Extensions of `a` to the `j`-th stage over `b`. -/
def Good (j : ℕ) (φ : (f.filtration j : SSet.{u}) ⟶ E) : Prop :=
  φ ≫ p = (f.filtration j).ι ≫ b ∧ Subcomplex.homOfLE (f.le_filtration j) ≫ φ = a

/-- The per-cell filler hypothesis. -/
def CellFillers : Prop :=
  ∀ (j : ℕ) (φ : (f.filtration j : SSet.{u}) ⟶ E), Good f p b a j φ →
    ∀ c : f.Cell j, ∃ l : (Δ[c.dim + 1] : SSet.{u}) ⟶ E, c.horn.ι ≫ l = c.mapHorn ≫ φ ∧ l ≫ p = c.map ≫ b

variable {f p b a}

lemma step (H : CellFillers f p b a) (j : ℕ) (φ : (f.filtration j : SSet.{u}) ⟶ E) (hφ : Good f p b a j φ) :
    ∃ ψ : (f.filtration (Order.succ j) : SSet.{u}) ⟶ E, Good f p b a (Order.succ j) ψ ∧
      Subcomplex.homOfLE (f.filtration_monotone (Order.le_succ j)) ≫ ψ = φ := by
  choose l hl₁ hl₂ using H j φ hφ
  let L : f.sigmaStdSimplex j ⟶ E := Sigma.desc l
  have w : f.t j ≫ φ = f.m j ≫ L := by
    ext c : 1
    simp [L, hl₁]
  refine ⟨(f.isPushout j).desc φ L w, ⟨?_, ?_⟩, (f.isPushout j).inl_desc _ _ _⟩
  · refine (f.isPushout j).hom_ext ?_ ?_
    · rw [← Category.assoc, (f.isPushout j).inl_desc, hφ.1]; rfl
    · rw [← Category.assoc, (f.isPushout j).inr_desc]
      ext c : 1
      simp only [L, Sigma.ι_desc_assoc, hl₂]
      rw [← Category.assoc (Sigma.ι _ c)]
      erw [Subcomplex.Pairing.RankFunction.Cell.ι_b (f := f) c]
      rfl
  · rw [← Subcomplex.homOfLE_comp (f.le_filtration j) (f.filtration_monotone (Order.le_succ j)),
      Category.assoc, (f.isPushout j).inl_desc, hφ.2]

/-- **Relative lifting along the rank filtration with cell-dependent fillers.** -/
theorem exists_lift (hab : a ≫ p = A.ι ≫ b) (H : CellFillers f p b a) :
    ∃ L : X ⟶ E, A.ι ≫ L = a ∧ L ≫ p = b := by
  classical
  have hbot : f.filtration 0 = A := f.filtration_bot
  have h0 : Good f p b a 0 (Subcomplex.homOfLE hbot.le ≫ a) := by
    refine ⟨?_, ?_⟩
    · rw [Category.assoc, hab]; rfl
    · rw [← Category.assoc, Subcomplex.homOfLE_comp]; exact Category.id_comp a
  choose ψ hψ hψ' using fun j (φ : {φ : (f.filtration j : SSet.{u}) ⟶ E // Good f p b a j φ}) =>
    step H j φ.1 φ.2
  let seq : ∀ j : ℕ, {φ : (f.filtration j : SSet.{u}) ⟶ E // Good f p b a j φ} := fun j =>
    Nat.rec ⟨_, h0⟩ (fun j s => ⟨ψ j s, hψ j s⟩) j
  have hseq : ∀ j, Subcomplex.homOfLE (f.filtration_monotone (Order.le_succ j)) ≫ (seq (j + 1)).1 = (seq j).1 :=
    fun j => hψ' j (seq j)
  have compat : ∀ j k, Subcomplex.homOfLE (f.filtration_monotone (Nat.le_add_right j k)) ≫ (seq (j + k)).1 =
      (seq j).1 := by
    intro j k
    induction k with
    | zero => exact Category.id_comp _
    | succ k ih =>
      rw [← ih, ← hseq (j + k), ← Category.assoc, Subcomplex.homOfLE_comp]
      rfl
  have compat' : ∀ j j' (h : j ≤ j'), Subcomplex.homOfLE (f.filtration_monotone h) ≫ (seq j').1 = (seq j).1 := by
    intro j j' h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact compat j k
  let c := f.relativeCellComplex
  let s : Cocone c.F :=
    { pt := E
      ι := { app := fun j => (seq j).1
             naturality := fun j j' g => by
               simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
               exact compat' j j' (leOfHom g) } }
  let L := c.isColimit.desc s
  have hL : ∀ j, (f.filtration j).ι ≫ L = (seq j).1 := fun j => c.isColimit.fac s j
  refine ⟨L, ?_, ?_⟩
  · have e : A.ι = Subcomplex.homOfLE hbot.ge ≫ (f.filtration 0).ι := rfl
    rw [e, Category.assoc, hL 0]
    change Subcomplex.homOfLE hbot.ge ≫ Subcomplex.homOfLE hbot.le ≫ a = a
    rw [← Category.assoc, Subcomplex.homOfLE_comp]
    exact Category.id_comp a
  · refine c.isColimit.hom_ext fun j => ?_
    change (f.filtration j).ι ≫ L ≫ p = (f.filtration j).ι ≫ b
    rw [← Category.assoc, hL j]
    exact (seq j).2.1

end PairingLift

end StableAdams.SectionedFibrationClassification
