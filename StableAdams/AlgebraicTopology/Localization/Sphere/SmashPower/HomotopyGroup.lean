module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.DegreeSphereEquiv
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.GammaSpaceHomotopyTheory Topology TensorProduct
open scoped TensorProduct

noncomputable section
namespace StableAdams.SectionedFibrationClassification.CBar
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
local notation "X" => singularLocalTwoSphere p
private abbrev ordinarySphere (m : ℕ) := spherePt.{1} (2*m+2)
local notation "R" => LocalizationCalculus.R (LocalizationCalculus.Spos p)

def originalMayPositiveDegreeSpherePiEquiv (n : ℕ) :
    HomotopyGroup (Fin (n+2)) (Yloc.{1} p (2*m)) (yBase p (2*m)) ≃*
      HomotopyGroup (Fin (n+2)) (RV X (m+1)) (rpt X (m+1)) := by
  let e := originalMayPositiveDegreeSphereEquiv p m
  let h : ContinuousMap.HomotopyEquiv _ _ :=
    ⟨e.toFun, e.invFun, ⟨e.left.toHomotopy⟩, ⟨e.right.toHomotopy⟩⟩
  exact MulEquiv.ofBijective (HomotopyGroup.mapHom (N := Fin (n+2)) e.toFun e.map_base)
    (bijective_map_of_bijective_sffc01 e.toFun e.map_base
      ((Serre.isCubicalWeakEquivalence_of_homotopyEquiv h).2.2 (n+2) _))

def originalMayPositiveLocalizedPiEquiv (n : ℕ) :
    Additive (HomotopyGroup (Fin (n+2)) (RV X (m+1)) (rpt X (m+1))) ≃+
      R ⊗[ℤ] Additive (HomotopyGroup (Fin (n+2)) (ordinarySphere m).carrier (ordinarySphere m).base) := by
  exact (originalMayPositiveDegreeSpherePiEquiv p m n).symm.toAdditive.trans (thetaEquiv (S := LocalizationCalculus.Spos p) (ordinarySphere m)
    (isClosedHEP_base _) (hasPointedCWType_base _) n).symm.toAddEquiv

theorem originalMayPositiveLocalizedPiEquiv_unit (n : ℕ)
    (a : Additive (HomotopyGroup (Fin (n+2)) (ordinarySphere m).carrier (ordinarySphere m).base)) :
    let e := originalMayPositiveDegreeSphereEquiv p m
    originalMayPositiveLocalizedPiEquiv p m n
      ((HomotopyGroup.mapHom (N := Fin (n+2)) e.toFun e.map_base).toAdditive
        (etaPi (LocalizationCalculus.Spos p) (ordinarySphere m) n a)) = 1 ⊗ₜ[ℤ] a := by
  dsimp only
  unfold originalMayPositiveLocalizedPiEquiv
  simp only [AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv]
  rw [← thetaEquiv_symm_eta (S := LocalizationCalculus.Spos p) (ordinarySphere m)
    (isClosedHEP_base _) (hasPointedCWType_base _) n a]
  apply congrArg (thetaEquiv (S := LocalizationCalculus.Spos p) (ordinarySphere m) (isClosedHEP_base _) (hasPointedCWType_base _) n).symm
  exact (originalMayPositiveDegreeSpherePiEquiv p m n).toAdditive.symm_apply_apply _

end StableAdams.SectionedFibrationClassification.CBar
