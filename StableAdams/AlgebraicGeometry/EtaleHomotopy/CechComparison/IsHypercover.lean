module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.HomotopyEqualization
public import StableAdams.CategoryTheory.Sites.Hypercover.AugmentedCechNerve
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.Basic
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.Tactic.Lemma
import StableAdams.CategoryTheory.Sites.Hypercover.BaseChange
import StableAdams.AlgebraicGeometry.EtaleHomotopy.Hypercover.Coskeleton
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.EtaleHypercovering
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Hypercovering properties used by the truncated Čech comparison

* `isPHyper_cosk`: the `n`-coskeleton of an étale hypercovering (in the `IsPHyper`
  form) is an étale hypercovering;
* `RigidHypercover.isPHyper`: so is every rigid hypercovering;
* `RigidHypercover.toCechOver`: the comparison map to the Čech nerve of the degree-`0` cover, as a
  map of simplicial objects over `X` (its underlying map is `toCechNerve`).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

open PathPullback HomRestriction Stacks.CategoryTheory.Hypercovering

variable {X : Scheme.{u}}

lemma surjective_zero_of_isPHyper {K : SimplicialObject (Over X)} (hK : IsPHyper (etSurj X) K) :
    Surjective (K.obj (op ⦋0⦌)).hom := by
  have h : (K.obj (op ⦋0⦌)).hom = (terminal.from (K.obj (op ⦋0⦌))).left ≫
      (Over.mkIdTerminal.uniqueUpToIso terminalIsTerminal).inv.left := by
    rw [← Over.comp_left]
    exact (Over.w (terminal.from (K.obj (op ⦋0⦌)) ≫
      (Over.mkIdTerminal.uniqueUpToIso terminalIsTerminal).inv)).symm.trans (Category.comp_id _)
  have := hK.1.2
  have : IsIso (Over.mkIdTerminal.uniqueUpToIso (terminalIsTerminal (C := Over X))).inv.left :=
    inferInstanceAs (IsIso ((Over.forget X).map
      (Over.mkIdTerminal.uniqueUpToIso (terminalIsTerminal (C := Over X))).inv))
  rw [h]
  infer_instance

/-- **The coskeleton of an étale hypercovering is an étale hypercovering.** -/
lemma isPHyper_cosk {K : SimplicialObject (Over X)} (hK : IsPHyper (etSurj X) K) (n : ℕ) :
    IsPHyper (etSurj X) ((SimplicialObject.cosk n).obj K) := by
  have := etale_zero_of_isPHyper hK
  have := surjective_zero_of_isPHyper hK
  have : ∀ m, Etale (matchingHom K m) := fun m => (hK.2 m).1
  have : ∀ m, Surjective (matchingHom K m) := fun m => (hK.2 m).2
  exact isPHyper_etSurj _

variable {Ω : Type u} [Field Ω]

/-- **Rigid hypercoverings are étale hypercoverings** (`IsPHyper` form). -/
lemma RigidHypercover.isPHyper [IsSepClosed Ω]
    (hΩ₀ : ∀ z : X, Nonempty (X.residueField z ⟶ CommRingCat.of Ω)) (R : RigidHypercover Ω X) :
    IsPHyper (etSurj X) R.W := by
  have hRh := R.isHypercoveringAugmentation_of_isSepClosed hΩ₀
  have e₀ := etale_surjective_of_singleton_mem _ hRh.1
  have eₙ := fun n => etale_surjective_of_singleton_mem _
    (singleton_matchingHom_mem_of_isHypercoveringAugmentation _ R.W hRh n)
  have : Etale (R.W.obj (op ⦋0⦌)).hom := e₀.1
  have : Surjective (R.W.obj (op ⦋0⦌)).hom := e₀.2
  have : ∀ n, Etale (matchingHom R.W n) := fun n => (eₙ n).1
  have : ∀ n, Surjective (matchingHom R.W n) := fun n => (eₙ n).2
  exact isPHyper_etSurj _

lemma RigidHypercover.toCechNerve_aug (R : RigidHypercover Ω X) (m : SimplexCategoryᵒᵖ) :
    R.toCechNerve.app m ≫ (Arrow.mk R.A₀.totalMap).augmentedCechNerve.hom.app m =
      (R.W.obj m).hom := by
  have h := congrArg (fun φ => φ.app m)
    ((SimplicialObject.cechNerveAdjunction.homEquiv _ _) R.arrow₀).w
  simp only [NatTrans.comp_app] at h
  refine h.trans ?_
  have hr : ((SimplicialObject.cechNerveAdjunction.homEquiv _ _) R.arrow₀).right = 𝟙 X := rfl
  rw [hr]
  exact Category.comp_id _

/-- The comparison map to the Čech nerve of the degree-`0` cover, over `X`. -/
def RigidHypercover.toCechOver (R : RigidHypercover Ω X) :
    R.W ⟶ cechOver (Arrow.mk R.A₀.totalMap) where
  app m := Over.homMk (R.toCechNerve.app m) (R.toCechNerve_aug m)
  naturality _ _ φ := Over.OverMorphism.ext (R.toCechNerve.naturality φ)

end StableAdams.EtaleHomotopyType
