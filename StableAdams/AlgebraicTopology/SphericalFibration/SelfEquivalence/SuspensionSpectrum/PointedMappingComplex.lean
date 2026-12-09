module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.PointedMappingIso
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.MappingSimplex
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.Replacement.GadgetSystem
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.FamilyEquiv
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.StableDegree.BottomHomotopyAction
public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.BottomClassCoordinate
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Realization.SingularCounit

@[expose] public section

open CategoryTheory Opposite Simplicial Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.CBar StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

private abbrev A (m : ℕ) := PtTop.sing (commonRealPointed X m)
private abbrev T (m : ℕ) := TopCat.of (SM X (m+1))

/-- The actual singular map of labels in the free-zero pointed mapping coordinate. -/
def nativePositiveRawSingularMapping (m : ℕ) :
    TopCat.toSSet.obj (T X m) ⟶ SSet.uliftFunctor.{1,0}.obj
      (PtSSet.toSSet.obj (PtSSet.mapObj (A X m) (A X m))) :=
  nativePositiveEnrichedSingMap X m ≫ SSet.uliftFunctor.{1,0}.map (nativeFreeZeroMappingIso _ _).hom

open private assembleSingMap from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.MappingSimplex

private theorem assembly_apply (D : TopCat.{1}) (K : SSet.{0})
    (F : ∀ {q : ℕ}, C(simplexParameter q, D) → ((Δ[q] : SSet.{0}) ⟶ K))
    (res : ∀ {q r : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (g : C(simplexParameter q, D)),
      SSet.stdSimplex.map θ ≫ F g = F (g.comp ⟨_, stdSimplex.continuous_map θ.toOrderHom⟩))
    (U : SimplexCategoryᵒᵖ) (s : (TopCat.toSSet.obj D).obj U) :
    ((assembleSingMap D K F res).app U s).down = SSet.yonedaEquiv (F (D.toSSetObjEquivSet U s)) := rfl

private theorem sing_apply (m : ℕ) (U : SimplexCategoryᵒᵖ) (s : (TopCat.toSSet.obj (T X m)).obj U) :
    ((nativePositiveEnrichedSingMap X m).app U s).down =
      SSet.yonedaEquiv (nativePositiveEnrichedLabel X ((T X m).toSSetObjEquivSet U s)) :=
  assembly_apply (T X m) _ (nativePositiveEnrichedLabel X (m := m))
    (nativePositiveEnrichedLabel_restriction X) U s

private theorem comp_apply (m : ℕ) (U : SimplexCategoryᵒᵖ) (s : (TopCat.toSSet.obj (T X m)).obj U) :
    ((nativePositiveRawSingularMapping X m).app U s).down =
      (nativeFreeZeroMappingIso (A X m) (A X m)).hom.app U (((nativePositiveEnrichedSingMap X m).app U s).down) := rfl

theorem nativePositiveEnrichedSingMap_mappingIso (m : ℕ) (U : SimplexCategoryᵒᵖ)
    (s : (TopCat.toSSet.obj (T X m)).obj U) :
    ((nativePositiveRawSingularMapping X m).app U s).down =
      SSet.yonedaEquiv (PtSSet.plusEquiv (PtSSet.curryEquivLeft
        (maySingularPowerFamily X ((T X m).toSSetObjEquivSet U s)))) := by
  rw [comp_apply, sing_apply]
  let g := (T X m).toSSetObjEquivSet U s
  let φ := nativePositiveEnrichedLabel X g
  let e := nativeFreeZeroMappingIso (A X m) (A X m)
  have hy := SSet.yonedaEquiv_comp φ e.hom
  exact hy.symm.trans (congrArg (fun f : SSet.stdSimplex.obj U.unop ⟶
    PtSSet.toSSet.obj (PtSSet.mapObj (A X m) (A X m)) => SSet.yonedaEquiv f)
    (nativePositiveEnrichedLabel_mappingIso X g))

theorem nativePositiveRawSingularMapping_read (m : ℕ) (U V : SimplexCategoryᵒᵖ)
    (s : (TopCat.toSSet.obj (T X m)).obj U) (α : V.unop ⟶ U.unop)
    (x : (A X m).obj V) (z : simplexParameter V.unop.len) :
    (commonRealPointed X m).X.toSSetObjEquivSet V
      ((((nativePositiveRawSingularMapping X m).app U s).down.app V α).toFun x) z =
      smallPowerTensorHomeo X m (sv (((T X m).toSSetObjEquivSet U s) (stdSimplex.map α.toOrderHom z))
        ((smallPowerTensorHomeo X m).symm ((commonRealPointed X m).X.toSSetObjEquivSet V x z))) := by
  rw [nativePositiveEnrichedSingMap_mappingIso]
  have h := singularEvalLabel_read X ((T X m).toSSetObjEquivSet U s) V α x
    ((simplexParameterHomeo _).symm z)
  simp only [Homeomorph.apply_symm_apply] at h
  exact h

end StableAdams.EvenPicardSpectrum.MayRectification
