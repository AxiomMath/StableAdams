module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.GammaSpaceComparison
public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.ChangeOfRings
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial

noncomputable section

namespace StableAdams.EilenbergMacLaneRingSpectrum

open StableAdams.ArithmeticFractureSquare.ReducedFree StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.KGeom
open StableAdams.SegalSphereSpectrum.SphereCells StableAdams.SectionedFibrationClassification.SymSp

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

def finiteCoefficient (X : FinPt) : finiteVecSpace R X →ₛₗ[φ] finiteVecSpace S X where
  toFun := vecMap φ.toAddMonoidHom X
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add φ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ map_mul φ _ _)

theorem finiteCoefficient_delta (X : FinPt) (x : X.Elt) :
    finiteCoefficient φ X (finiteDelta R X x) = finiteDelta S X x := by
  apply Subtype.ext
  funext y
  change φ (if y = x ∧ x ≠ 0 then 1 else 0) = _
  split_ifs <;> simp_all [finiteDelta]

theorem finiteToVec_coefficient (X : FinPt)
    (a : Lmod R (FinPt.toPointed.obj X)) :
    finiteToVec S X (coefficientMap φ (FinPt.toPointed.obj X) a) =
      finiteCoefficient φ X (finiteToVec R X a) := by
  have h : (finiteToVec S X).comp (coefficientMap φ (FinPt.toPointed.obj X)) =
      (finiteCoefficient φ X).comp (finiteToVec R X) := by
    apply reduced_semilinear_ext
    intro x
    rcases x with ⟨x⟩
    change finiteToVec S X (coefficientMap φ _ (e (ULift.up x))) =
      finiteCoefficient φ X (finiteToVec R X (e (ULift.up x)))
    erw [coefficientMap_e, finiteToVec_e, finiteToVec_e, finiteCoefficient_delta]
  exact LinearMap.congr_fun h a

theorem nativeLinear_coefficientHRIso (R : Type) [CommRing R] :
    (nativeLinearIso R).hom ≫ (coefficientHRIso R).hom =
      linearSpectrumMap R segalSymIso.inv ≫ (segalLinearIso R).hom := by
  simp [coefficientHRIso]
  rfl

theorem coefficientHRIso_simplex (R : Type) [CommRing R] (n : ℕ)
    (m : SimplexCategoryᵒᵖ)
    (a : Lmod R (pointedLevel (Sph n) m)) :
    (((coefficientHRIso R).hom.f n).app m).toFun a =
      finiteToVec R ((sphere n).obj m) (Lmap ((segalSymIso.inv.f n).app m) a) := by
  exact congrArg (fun f : linearSpectrum R symSphere ⟶ (gammaSpace R).nabla ↦
    ((f.f n).app m).toFun a) (nativeLinear_coefficientHRIso R)

theorem coefficientHRIso_natural :
    forgetSeq.map (coefficientSpectrumMap φ) ≫ (coefficientHRIso S).hom =
      (coefficientHRIso R).hom ≫ GammaSpace.nablaMap (gammaMonoidMap φ.toAddMonoidHom) := by
  apply Spectrum.hom_ext
  intro n
  apply NatTrans.ext
  funext m
  apply Pointed.Hom.ext
  funext a
  change (((coefficientHRIso S).hom.f n).app m).toFun
      (coefficientMap φ (pointedLevel (Sph n) m) a) =
    vecMap φ.toAddMonoidHom ((sphere n).obj m)
      ((((coefficientHRIso R).hom.f n).app m).toFun a)
  have h1 := coefficientHRIso_simplex S n m
    (coefficientMap φ (pointedLevel (Sph n) m) a)
  have h2 := congrArg (finiteToVec S ((sphere n).obj m))
    (coefficientMap_natural φ ((segalSymIso.inv.f n).app m) a).symm
  have h3 := finiteToVec_coefficient φ ((sphere n).obj m)
    (Lmap ((segalSymIso.inv.f n).app m) a)
  have h4 := congrArg (vecMap φ.toAddMonoidHom ((sphere n).obj m))
    (coefficientHRIso_simplex R n m a).symm
  exact h1.trans (h2.trans (h3.trans h4))

end StableAdams.EilenbergMacLaneRingSpectrum
