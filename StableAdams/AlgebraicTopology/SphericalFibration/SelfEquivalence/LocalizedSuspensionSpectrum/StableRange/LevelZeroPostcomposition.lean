module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.HomotopyGroupMap
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.LevelZeroMappingIso
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.HomotopyGroupMap
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.LocalizationUnitLift
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.HomotopyGroupBijective
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.FamilyEquiv

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialCategory Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SmashingLocalization
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.EvenPicardSpectrum.MayRectification
open private lower lower_post unitPt raw_unit_explicit from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.HomotopyGroupMap
open private up E K from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.LocalizationUnitLift
attribute [local instance] symSimplicial

private def test {T U : Type*} [TopologicalSpace T] [TopologicalSpace U]
    (j : ℕ) (f : C(T,U)) (x : T) := Function.Bijective (homotopyGroupMap (Fin (j+1)) f x)

private theorem test_comp_left {T U V : Type*} [TopologicalSpace T] [TopologicalSpace U] [TopologicalSpace V]
    (j : ℕ) (f : C(T,U)) (g : C(U,V)) (x : T) (hg : test j g (f x)) :
    test j (g.comp f) x ↔ test j f x := by
  unfold test
  rw [homotopyGroupMap_comp]
  exact Function.Bijective.of_comp_iff' hg _

private theorem test_comp_right {T U V : Type*} [TopologicalSpace T] [TopologicalSpace U] [TopologicalSpace V]
    (j : ℕ) (f : C(T,U)) (g : C(U,V)) (x : T) (hf : test j f x) :
    test j (g.comp f) x ↔ test j g (f x) := by
  unfold test
  rw [homotopyGroupMap_comp]
  exact Function.Bijective.of_comp_iff _ hf

private theorem test_based {T U : Type*} [TopologicalSpace T] [TopologicalSpace U]
    (j : ℕ) (f : C(T,U)) {x : T} {y : U} (h : f x = y) :
    Function.Bijective (basedHomotopyGroupMap (N := Fin (j+1)) f h) ↔ test j f x := by
  subst h
  have e : basedHomotopyGroupMap (N := Fin (j+1)) f (x := x) rfl = homotopyGroupMap (Fin (j+1)) f x := by
    funext a
    induction a using Quotient.inductionOn with | h t => rfl
  rw [e]
  rfl

variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
private abbrev A (m : ℕ) := PtTop.sing (commonRealPointed X m)
private abbrev M (B C : PtSSet.{0}) := PtSSet.toSSet.obj (PtSSet.mapObj B C)

def nativePositiveLevelZeroStabilization (p m : ℕ) : A X m ⟶ (Rlev 0).obj (Lc p (E X m)) :=
  (adjN 0).unit.app (A X m) ≫ (Rlev 0).map (centralUnit p (E X m))

private abbrev freeChart (m : ℕ) := (nativeFreeZeroMappingIso (A X m) (A X m)).hom
private def freeFamily (m : ℕ) := lower (nativePositiveEnrichedSingMap X m ≫ up.map (freeChart X m))
def nativePositiveIdentityMappingPoint (m : ℕ) : |M (A X m) (A X m)| := freeFamily X m (unitPt X m)
private abbrev post (p m : ℕ) := (SSet.toTop.map (PtSSet.toSSet.map (PtSSet.mapObjMap (A := A X m)
  (nativePositiveLevelZeroStabilization X p m)))).hom

theorem nativePositiveCentralMixed_levelZeroSquare (p m : ℕ) :
    (SSet.toTop.map (nativeMixedLevelZeroMappingIso (A X m) (Lc p (E X m))).hom).hom.comp
      (lower (nativePositiveEnrichedSingMap_toCentral X p m)) =
      (post X p m).comp (freeFamily X m) :=
  (lower_post _ _).symm.trans ((congrArg lower (nativePositiveCentralLevelZero_whole X p m)).trans
    (lower_post _ _))

theorem nativePositiveCentralEnrichedHomotopyMap_bijective_iff_levelZeroPost_of_raw (p m j : ℕ)
    (hf : Function.Bijective (homotopyGroupMap (Fin (j+1))
      (SSet.toTop.map (nativePositiveEnrichedSingMap X m)).hom (unitPt X m))) :
    Function.Bijective (nativePositiveCentralEnrichedHomotopyMap X p m j) ↔
      Function.Bijective (homotopyGroupMap (Fin (j+1)) (post X p m) (nativePositiveIdentityMappingPoint X m)) := by
  let e := nativeMixedLevelZeroMappingIso (A X m) (Lc p (E X m))
  let mixed := (SSet.toTop.map e.hom).hom
  let raw := lower (nativePositiveEnrichedSingMap_toCentral X p m)
  let x := unitPt X m
  have square : mixed.comp raw = (post X p m).comp (freeFamily X m) :=
    nativePositiveCentralMixed_levelZeroSquare X p m
  have hh : test j (lower (nativePositiveEnrichedSingMap X m)) x :=
    (test_comp_left j _ _ x ((IsWeakHomotopyEquivalence.of_homeomorph (realULiftHomeo.{1,0} _)).2 j _)).mpr hf
  have hfree : test j (freeFamily X m) x := by
    unfold freeFamily
    rw [lower_post]
    exact (test_comp_left j _ _ x ((SSetW.isWeakEquivalence_of_isIso (freeChart X m)).2 j _)).mpr hh
  refine (nativePositiveCentralEnrichedHomotopyMap_bijective_iff_raw X p m j).trans ?_
  exact (test_based j raw (raw_unit_explicit X p m)).trans
    (((test_comp_left j raw mixed x ((SSetW.isWeakEquivalence_of_isIso e.hom).2 j _)).symm.trans
      ((congrArg (fun f => test j f x) square).to_iff)).trans
      (test_comp_right j _ _ x hfree))

theorem nativePositiveCentralEnrichedHomotopyMap_bijective_iff_levelZeroPost (p m j : ℕ) :
    Function.Bijective (nativePositiveCentralEnrichedHomotopyMap X p m j) ↔
      Function.Bijective (homotopyGroupMap (Fin (j+1)) (post X p m) (nativePositiveIdentityMappingPoint X m)) := by
  apply nativePositiveCentralEnrichedHomotopyMap_bijective_iff_levelZeroPost_of_raw
  apply (test_comp_left j _ _ _ ((IsWeakHomotopyEquivalence.of_homeomorph (realULiftHomeo.{1,0} _)).2 j _)).mp
  exact (test_based j _ rfl).mp (nativePositiveEnrichedSingMap_higher_bijective X m j (unitPt X m))

end StableAdams.EvenPicardSpectrum.MayRectification
