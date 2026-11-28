module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SmallModel.SimplicialUnit
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy
open StableAdams.SectionedFibrationClassification.CBar StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SegalSphereSpectrum.SphereCells
open StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement StableAdams.GammaSpaceHomotopyTheory.PtSSet
open Simplicial Topology
open scoped TensorProduct
noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
local notation "T" => commonRealPointed (singularLocalTwoSphere p) m
local notation "A" => symSphere.E (2*m+2)
local notation "B" => PtTop.sing (T)
private abbrev I (m : ℕ) := spherePt.{1} (2*m+2)

private def mapPi {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (n : ℕ) (f : C(X,Y)) (h : f x = y) :=
  (HomotopyGroup.mapHom (N := Fin (n+2)) f h).toAdditive.toIntLinearMap

private def lin {M N : Type*} [AddCommGroup M] [AddCommGroup N] (e : M ≃+ N) : M ≃ₗ[ℤ] N := e.toIntLinearEquiv

private def L := Localization (LocalizationCalculus.Spos p)
private instance : CommRing (L p) := inferInstanceAs (CommRing (Localization (LocalizationCalculus.Spos p)))
private instance : Algebra ℤ (L p) := Ring.toIntAlgebra _
private def lag : Localization (LocalizationCalculus.Spos p) ≃ₐ[ℤ] L p :=
  AlgEquiv.ofRingEquiv (f := RingEquiv.refl _) fun z =>
    (eq_intCast (algebraMap ℤ (Localization (LocalizationCalculus.Spos p))) z).trans (eq_intCast (algebraMap ℤ (L p)) z).symm
private instance : IsLocalization (PLocal.P p).primeCompl (L p) :=
  IsLocalization.isLocalization_of_algEquiv _ (lag p)
private def el : L p ≃ₗ[ℤ] LocalizationCalculus.R (LocalizationCalculus.Spos p) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem tensorLoc (M : Type*) [AddCommGroup M] :
    IsLocalizedModule (PLocal.P p).primeCompl
      (TensorProduct.mk ℤ (LocalizationCalculus.R (LocalizationCalculus.Spos p)) M 1) := by
  let e := TensorProduct.congr (el p) (LinearEquiv.refl ℤ M)
  have h : IsLocalizedModule (PLocal.P p).primeCompl (TensorProduct.mk ℤ (L p) M 1) := inferInstance
  have eqn : TensorProduct.mk ℤ (LocalizationCalculus.R (LocalizationCalculus.Spos p)) M 1 =
      e.toLinearMap ∘ₗ TensorProduct.mk ℤ (L p) M 1 := LinearMap.ext fun _ => rfl
  rw [eqn]
  exact IsLocalizedModule.of_linearEquiv _ _ e (hf := h)

private theorem geomLoc (n : ℕ) : IsLocalizedModule (PLocal.P p).primeCompl
    (mapPi n (originalPositiveIntegralToSmallSphere p m) (originalPositiveIntegralToSmallSphere_point p m)) := by
  let S := LocalizationCalculus.Spos p
  let M := Additive (HomotopyGroup (Fin (n+2)) (I m).carrier (I m).base)
  let e := lin (originalPositiveSmallLocalizedPiEquiv p m n).symm
  have h : IsLocalizedModule (PLocal.P p).primeCompl (TensorProduct.mk ℤ (LocalizationCalculus.R S) M 1) :=
    tensorLoc p M
  have hh : mapPi n (originalPositiveIntegralToSmallSphere p m) (originalPositiveIntegralToSmallSphere_point p m) =
      e.toLinearMap ∘ₗ TensorProduct.mk ℤ (LocalizationCalculus.R S) M 1 := by
    ext a
    exact (originalPositiveSmallLocalizedPiEquiv p m n).symm_apply_eq.mpr
      (originalPositiveIntegralToSmallSphere_one_tmul p m n a).symm |>.symm
  rw [hh]
  exact IsLocalizedModule.of_linearEquiv (PLocal.P p).primeCompl _ e (hf := h)

private theorem realLoc (n : ℕ) : IsLocalizedModule (PLocal.P p).primeCompl
    (mapPi n (originalPositiveIntegralRealUnit p m).f (originalPositiveIntegralRealUnit p m).map_pt) := by
  let e := lin (HomotopyGroup.homeomorphMulEquivOfEq (N := Fin (n+2))
    (originalPositiveIntegralChart m) (originalPositiveIntegralChart_point m)).toAdditive
  let g := mapPi n (originalPositiveIntegralToSmallSphere p m) (originalPositiveIntegralToSmallSphere_point p m)
  have h : mapPi n (originalPositiveIntegralRealUnit p m).f (originalPositiveIntegralRealUnit p m).map_pt =
      g ∘ₗ e.toLinearMap := by
    apply LinearMap.ext
    intro a
    exact (HomotopyGroup.map_comp_apply _ (originalPositiveIntegralToSmallSphere_point p m) _
      (originalPositiveIntegralChart_point m) (Additive.toMul a)).symm
  rw [h]
  exact IsLocalizedModule.of_linearEquiv_right _ g e (hf := geomLoc p m n)

private theorem counitPt (Y : PtTop.{0}) :
    (sSetTopAdj.counit.app Y.X).hom (realBase (PtTop.sing Y)) = Y.pt := by
  rw [StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.realBase_eq_simplex _ default]
  refine Eq.trans (congrArg (sSetTopAdj.counit.app Y.X).hom ?_)
    (RigidReedyU.PlTop.counit_vertex' Y.X Y.pt)
  exact (TopCat.toSSetObj₀Equiv_eq_toSSetObjEquivSet _ _).symm

theorem originalPositiveIntegralSimplicialUnit_localization (n : ℕ) :
    IsLocalizedModule (PLocal.P p).primeCompl
      ((HomotopyGroup.mapHom (N := Fin (n+2)) (rmap (originalPositiveIntegralSimplicialUnit p m)).f
        (rmap (originalPositiveIntegralSimplicialUnit p m)).map_pt).toAdditive.toIntLinearMap) := by
  let f := rmap (originalPositiveIntegralSimplicialUnit p m)
  let c : C((rp B).X,(T).X) := (sSetTopAdj.counit.app (T).X).hom
  have hc : c (rp B).pt = (T).pt := counitPt (T)
  let e := LinearEquiv.ofBijective (mapPi n c hc)
    (bijective_map_of_bijective_sffc01 c hc
      ((SingularCounitTriad.isCubicalWeakEquivalence_counit (T).X).2.2 (n+2) _))
  let g := mapPi n (originalPositiveIntegralRealUnit p m).f (originalPositiveIntegralRealUnit p m).map_pt
  have h : mapPi n f.f f.map_pt = e.symm.toLinearMap ∘ₗ g := by
    apply LinearMap.ext
    intro a
    apply e.injective
    change HomotopyGroup.map c hc (HomotopyGroup.map f.f f.map_pt (Additive.toMul a)) = e (e.symm (g a))
    rw [LinearEquiv.apply_symm_apply, HomotopyGroup.map_comp_apply]
    have eqn : c.comp f.f = (originalPositiveIntegralRealUnit p m).f :=
      congrArg TopCat.Hom.hom (originalPositiveIntegralSimplicialUnit_evaluation p m)
    unfold g mapPi
    change HomotopyGroup.map _ _ _ = HomotopyGroup.map _ _ _
    congr 1
  change IsLocalizedModule _ (mapPi n f.f f.map_pt)
  rw [h]
  exact IsLocalizedModule.of_linearEquiv _ _ e.symm (hf := realLoc p m n)

end StableAdams.EvenPicardSpectrum.MayRectification
