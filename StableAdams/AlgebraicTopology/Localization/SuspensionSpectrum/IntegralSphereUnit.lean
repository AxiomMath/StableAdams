module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SmallModel.SimplicialUnit
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjoint
import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationUnit
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.Topology.CWComplex.HomotopyType.Pointed
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.LevelEquivalence
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.LevelwiseWeakEquivalence
import StableAdams.AlgebraicTopology.Localization.UniverseInvariance
import StableAdams.AlgebraicTopology.Localization.Sphere.SmallModel.RealizedMultiplication
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SegalSphereSpectrum.SphereCells
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree
open StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.ConnectiveComplexKTheory.CWTransport
open StableAdams.RetractiveCofiber.OrdinarySpanFibre

private def rawSingIso (A : PtTop.{0}) :
    sT A.X A.pt ≅ PointedSSet.fromSimplicialPointed.obj (PtTop.sing A) :=
  Under.isoMk (Iso.refl _) (by ext n x; rfl)

private theorem freeSing_transport (p : ℕ) {A B : PtTop.{0}} (f : A ⟶ B)
    (hf : WJp p ((freeSpectrum 0).map (ptMap (pointSingMap (TopCat.ofHom f.f) f.map_pt)))) :
    WJp p ((Lfree 0).map (PtTop.singMap f)) := by
  let raw := ptMap (pointSingMap (TopCat.ofHom f.f) f.map_pt)
  let native := PointedSSet.fromSimplicialPointed.map (PtTop.singMap f)
  have sq : raw ≫ (rawSingIso B).hom = (rawSingIso A).hom ≫ native := by
    apply Under.UnderMorphism.ext
    ext n x
    rfl
  have h := (WJp p).comp_mem _ _ hf
    (MorphismProperty.of_isIso (WJp p) ((freeSpectrum 0).map (rawSingIso B).hom))
  have eqn := congrArg (freeSpectrum 0).map sq
  simp only [Functor.map_comp] at eqn
  rw [eqn] at h
  exact (WJp p).of_precomp _ _
    (MorphismProperty.of_isIso (WJp p) ((freeSpectrum 0).map (rawSingIso A).hom)) h

private theorem freeZero_weak (p : ℕ) {A B : PtSSet.{0}} (f : A ⟶ B)
    (hf : SSetW.IsWeakEquivalence (PtSSet.toSSet.map f)) : WJp p ((Lfree 0).map f) :=
  WOmega_le_WJp p _ (levelW_le_WOmega _
    (freeMap_levelW_of_weak 0 (PointedSSet.fromSimplicialPointed.map f) hf))

private theorem freeSing_equivalence (p : ℕ) {A B : PtTop.{0}} (v : A ⟶ B)
    (E : ContinuousMap.HomotopyEquiv A.X B.X) (hv : v.f = E.toFun) :
    WJp p ((Lfree 0).map (PtTop.singMap v)) := by
  apply freeZero_weak
  apply StableAdams.ConnectiveComplexKTheory.isWeakEquivalence_toSSet_map (TopCat.ofHom v.f)
  rw [hv]
  exact SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence
    (Serre.isCubicalWeakEquivalence_of_homotopyEquiv E)

private theorem freeZero_unitPt (p : ℕ) (U : Spectrum.{0}) (n : ℕ) :
    WJp p ((Lfree 0).map (U.unitPt n)) :=
  freeZero_weak p _ (KanQuillen.isWeakEquivalence_unit _)

set_option maxHeartbeats 400000 in
/-- Free suspension of the actual positive integral sphere unit is a p-local equivalence. -/
theorem originalPositiveIntegralSimplicialUnit_free_WJp (p : ℕ) [Fact p.Prime] (m : ℕ) :
    WJp p ((Lfree 0).map (originalPositiveIntegralSimplicialUnit p m)) := by
  let S := LocalizationCalculus.Spos p
  let X := singularLocalTwoSphere p
  let A := symSphere.realPt (2*m+2)
  let D : PtSp.{0} := ⟨A.X, A.pt⟩
  let T := commonRealPointed X m
  obtain ⟨e, he, _⟩ := exists_basedEquiv_strictLocalization S D (spherePt.{1} (2*m+2))
    (originalPositiveIntegralChart m) (originalPositiveIntegralChart_point m)
  let q := originalMayPositiveDegreeSphereEquiv p m
  let h := smallPowerTensorHomeo X m
  let E := ((CWHEP.PointedCWHomotopyType.BasedHomotopyEquiv.toHomotopyEquiv e).trans
    (CWHEP.PointedCWHomotopyType.BasedHomotopyEquiv.toHomotopyEquiv q)).trans h.toHomotopyEquiv
  let Z : PtTop.{0} := ⟨TopCat.of (LS S D), lsBase S D⟩
  let u : A ⟶ Z := ⟨eta S D, eta_base S D⟩
  let v : Z ⟶ T := ⟨E.toFun, by
    change h (q.toFun (e.toFun (lsBase S D))) = _
    rw [e.map_base, q.map_base]
    exact smallPowerTensorHomeo_point X m⟩
  have hv : WJp p ((Lfree 0).map (PtTop.singMap v)) :=
    freeSing_equivalence p v E rfl
  have hu : WJp p ((Lfree 0).map (PtTop.singMap u)) :=
    freeSing_transport p u (StableAdams.PLocalPicardGroup.EtaAssembly.eta_WJp p S le_rfl D)
  have hη : WJp p ((Lfree 0).map (symSphere.unitPt (2*m+2))) :=
    freeZero_unitPt p symSphere _
  have fac : originalPositiveIntegralRealUnit p m = u ≫ v := by
    apply PtTop.hom_ext
    ext x
    exact congrArg (fun z => h (q.toFun z)) (DFunLike.congr_fun he x).symm
  unfold originalPositiveIntegralSimplicialUnit
  rw [fac, show PtTop.singMap (u ≫ v) = PtTop.singMap u ≫ PtTop.singMap v from
    PtTop.singFunctor.map_comp u v, Functor.map_comp, Functor.map_comp]
  exact (WJp p).comp_mem _ _ hη ((WJp p).comp_mem _ _ hu hv)

end StableAdams.EvenPicardSpectrum.MayRectification
