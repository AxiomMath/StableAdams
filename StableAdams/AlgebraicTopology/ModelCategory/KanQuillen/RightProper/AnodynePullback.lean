module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Cardinality.WeakMonoDeformation
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.RightProper.HornPullback
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps whose pullbacks along Kan fibrations are anodyne

`PBA j`: for every Kan fibration `p` over the target of `j`, every pullback of `j` along `p` is anodyne. It
contains the horn inclusions and is stable under retracts.

Support for `simplicial-right-properness` (gamma-spaces section; provenance: topology-classification).
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  MorphismProperty

namespace StableAdams.SectionedFibrationClassification

universe u

namespace RightProper

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory

/-- **Maps with anodyne pullbacks along Kan fibrations.** -/
def PBA : MorphismProperty SSet.{u} := fun _ Y j =>
  ∀ ⦃E P : SSet.{u}⦄ (p : E ⟶ Y) [Fibration p] (fst : P ⟶ E) (snd : P ⟶ _), IsPullback fst snd p j →
    anodyneExtensions fst

lemma mono_of_isPullback {P E X Y : SSet.{u}} {fst : P ⟶ E} {snd : P ⟶ X} {p : E ⟶ Y} {j : X ⟶ Y} [Mono j]
    (h : IsPullback fst snd p j) : Mono fst := by
  rw [← h.isoPullback_hom_fst]
  infer_instance

instance fibration_pullback_snd {E Y X : SSet.{u}} (p : E ⟶ Y) [Fibration p] (g : X ⟶ Y) :
    Fibration (pullback.snd p g) := by
  rw [modelCategoryQuillen.fibration_iff] at *
  exact J.rlp.of_isPullback (IsPullback.of_hasPullback p g) ‹_›

/-- **Horns are in `PBA`.** -/
lemma PBA_horn {m : ℕ} (k : Fin (m + 2)) : PBA (Λ[m + 1, k] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι := by
  intro E P p _ fst snd h
  have := mono_of_isPullback h
  exact KanFill.anodyne_of_mono_weak fst (weak_of_isPullback_horn k p h)

lemma J_le_PBA : J.{u} ≤ PBA := by
  intro _ _ j hj
  simp only [J, iSup_iff] at hj
  obtain ⟨m, ⟨k⟩⟩ := hj
  exact PBA_horn k

/-- **`PBA` is stable under retracts.** -/
lemma PBA_of_retract {X Y X' Y' : SSet.{u}} {j : X ⟶ Y} {j' : X' ⟶ Y'} (h : RetractArrow j j') (hj' : PBA j') :
    PBA j := by
  intro E P p _ fst snd H
  have hir : h.i.right ≫ h.r.right = 𝟙 Y := congrArg CommaMorphism.right h.retract
  have hil : h.i.left ≫ h.r.left = 𝟙 X := congrArg CommaMorphism.left h.retract
  let p' := pullback.snd p h.r.right
  let a : E ⟶ pullback p h.r.right := pullback.lift (𝟙 E) (p ≫ h.i.right) (by
    rw [Category.id_comp, Category.assoc, hir, Category.comp_id])
  let b : pullback p h.r.right ⟶ E := pullback.fst p h.r.right
  have hab : a ≫ b = 𝟙 E := pullback.lift_fst _ _ _
  have hfst' := hj' p' (pullback.fst p' j') (pullback.snd p' j') (IsPullback.of_hasPullback p' j')
  let c : P ⟶ pullback p' j' := pullback.lift (fst ≫ a) (snd ≫ h.i.left) (by
    rw [Category.assoc, pullback.lift_snd, ← Category.assoc, H.w, Category.assoc, Category.assoc, h.i_w])
  let d : pullback p' j' ⟶ P := H.lift (pullback.fst p' j' ≫ b) (pullback.snd p' j' ≫ h.r.left) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc,
      Category.assoc, h.r_w])
  have hcd : c ≫ d = 𝟙 P := H.hom_ext (by
      rw [Category.assoc, H.lift_fst, ← Category.assoc, pullback.lift_fst, Category.assoc, hab, Category.comp_id,
        Category.id_comp])
    (by rw [Category.assoc, H.lift_snd, ← Category.assoc, pullback.lift_snd, Category.assoc, hil,
        Category.comp_id, Category.id_comp])
  let R : RetractArrow fst (pullback.fst p' j') :=
    { i := CategoryTheory.Arrow.homMk c a (pullback.lift_fst _ _ _)
      r := CategoryTheory.Arrow.homMk d b (H.lift_fst _ _ _)
      retract := by
        ext : 1
        · exact hcd
        · exact hab }
  exact anodyneExtensions.of_retract R hfst'

end RightProper

end StableAdams.SectionedFibrationClassification
