module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.HomotopyGroups
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Fiber.SharpHomotopyFiber
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology MonoidalCategory CartesianMonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.LocalizedTwoSphere.PositiveBar
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.KanQuillen
open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.MayGamma
open StableAdams.ArithmeticFractureSquare.SingRealHomotopy StableAdams.ArithmeticFractureSquare.CanonicalFibreSource

noncomputable section
namespace StableAdams.EvenPicardSpectrum

variable (X : SmashPow.PtSSet.{1}) (k : ℕ)
private abbrev M := SM X k
private abbrev S := TopCat.toSSet.obj (TopCat.of (M X k))
private abbrev B := (selfEqRankMonoidAction X k).actionCat.singNerve
private abbrev b := (selfEqRankMonoidAction X k).actionCat.singBase PUnit.unit (op ⦋0⦌)
private abbrev v (g : M X k) : (S X k) _⦋0⦌ := (TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ g)

private abbrev cylinder {A : SSet.{1}} (a : A _⦋0⦌) : (Δ[1] : SSet.{1}) ⟶ A ⊗ Δ[1] :=
  lift (SSet.const a) (𝟙 _)

private theorem cylinder_real {A : SSet.{1}} (a : A _⦋0⦌) (u : |(Δ[1] : SSet.{1})|) :
    (productHomeoOfCompact A Δ[1]).symm (vertex a,u) = rz (cylinder a) u := by
  apply (productHomeoOfCompact A Δ[1]).injective
  rw [Homeomorph.apply_symm_apply]
  change (vertex a,u) = coordEquiv _ _ (rz (cylinder a) u)
  rw [coordEquiv_apply]
  apply Prod.ext
  · change vertex a = rz (fst _ _) (rz (cylinder a) u)
    rw [rz_comp_apply, cylinder, lift_fst, const_eq_comp, ← rz_comp_apply]
    exact (realized_vertex_const _ _).symm
  · change u = rz (snd _ _) (rz (cylinder a) u)
    rw [rz_comp_apply, cylinder, lift_snd]
    simp [rz]

def selfEqRankMonoidLabelEdge (g : M X k) : (Δ[1] : SSet.{1}) ⟶ B X k :=
  cylinder (v X k g) ≫ selfEqRankMonoidBarEdgeFamily X k

theorem selfEqRankMonoidRealLoop_label (g : M X k) (t : unitInterval) :
    selfEqRankMonoidRealLoop X k (vertex (v X k g)) t =
      rz (selfEqRankMonoidLabelEdge X k g) (intervalHomeo t) := by
  rw [selfEqRankMonoidRealLoop_apply]
  change rz _ ((productHomeoOfCompact _ Δ[1]).symm (vertex (v X k g), intervalHomeo t)) = _
  rw [cylinder_real, rz_comp_apply]
  rfl

private theorem counit_label (g : M X k) :
    (sSetTopAdj.counit.app (TopCat.of (M X k))).hom (vertex (v X k g)) = g :=
  StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop.counit_vertex' (TopCat.of (M X k)) g

theorem selfEqRankMonoidBarPiOneEquiv_mk (g : M X k) :
    selfEqRankMonoidBarPiOneEquiv X k (ZerothHomotopy.mk g) =
      unitFinEquiv (vertex (b X k)) (pathComponentsEquiv (vertex (b X k))
        (ZerothHomotopy.mk (selfEqRankMonoidRealLoop X k (vertex (v X k g))))) := by
  let E := Equiv.ofBijective (zerothMap (sSetTopAdj.counit.app (TopCat.of (M X k))).hom)
    (isWeakHomotopyEquivalence_counit _).1
  have h : E.symm (ZerothHomotopy.mk g) = ZerothHomotopy.mk (vertex (v X k g)) :=
    E.symm_apply_eq.mpr (congrArg ZerothHomotopy.mk (counit_label X k g)).symm
  change unitFinEquiv _ (pathComponentsEquiv _ (zerothMap _ (E.symm _))) = _
  rw [h]
  rfl

end StableAdams.EvenPicardSpectrum
