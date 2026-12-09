module

public import StableAdams.AlgebraicTopology.RationalHomotopy.OddSphere.EilenbergMacLaneModel
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.AlgebraicTopology.Completion.Rational.Basic
public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.HomotopyGroup
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.CWComplex.HomotopyType.SequentialColimit
import StableAdams.Topology.CWComplex.HomotopyType.Attachment
import StableAdams.AlgebraicTopology.RationalHomotopy.OddSphere.HomologyEquivOfHomotopy
import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.SimplyConnected
import StableAdams.Tactic.Extensions

@[expose] public section

set_option autoImplicit false

open CategoryTheory
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization
open StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy
open StableAdams.SphereKTheory.EuclideanUnitSphere StableAdams.SphereKTheory.DiagonalSupport
open scoped Topology.Homotopy TensorProduct
noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational.EM.SpherePostnikovSection

theorem tensor_subsingleton_of_isMulTorsion {G : Type*} [CommGroup G]
    (hG : IsMulTorsion G) :
    Subsingleton (LocalizationCalculus.R LocalizationCalculus.Spositive ⊗[ℤ] Additive G) := by
  have h := (LocalizationCalculus.tensor_subsingleton_iff
    LocalizationCalculus.Spositive (Additive G)).mpr (by
      intro a
      obtain ⟨n, hn, hna⟩ := isOfFinOrder_iff_pow_eq_one.mp (hG a.toMul)
      refine ⟨(n : ℤ), ?_, ?_⟩
      · change 0 < (n : ℤ)
        exact_mod_cast hn
      · exact congrArg Additive.ofMul (by simpa using hna))
  convert! h using 1
  congr 1
  exact Subsingleton.elim _ _

def spherePt (n : ℕ) : PtSp := ⟨TopCat.of (Sphere n), sphereBasepoint n⟩

def modelPt (n : ℕ) : PtSp := ⟨SpherePostnikovSection n, incl n (sphereBasepoint n)⟩

def inclPt (n : ℕ) : PtHom (spherePt n) (modelPt n) := ⟨incl n, rfl⟩

theorem tensorPi_incl_bijective (n : ℕ)
    (hpi : ∀ j, n < j + 2 → IsMulTorsion (HomotopyGroup.Pi (j + 2) (Sphere n) (sphereBasepoint n)))
    (k : ℕ) (hn : 1 ≤ n) :
    Function.Bijective (tensorPi (S := LocalizationCalculus.Spositive) (inclPt n) k) := by
  by_cases hk : k + 2 ≤ n
  · have hb : Function.Bijective (piMap (inclPt n) k) :=
      (Additive.ofMul.bijective.comp
        (piMap_incl_bijective n (k + 2) hk (sphereBasepoint n))).comp
          Additive.toMul.bijective
    exact ((LinearEquiv.ofBijective _ hb).lTensor
      (LocalizationCalculus.R LocalizationCalculus.Spositive)).bijective
  · have hS := tensor_subsingleton_of_isMulTorsion (hpi k (by omega))
    have hP := subsingleton_pi_ne n (k + 2) hn (by omega) (incl n (sphereBasepoint n))
    have hT : Subsingleton (LocalizationCalculus.R LocalizationCalculus.Spositive ⊗[ℤ]
        Additive (HomotopyGroup.Pi (k + 2) (SpherePostnikovSection n) (incl n (sphereBasepoint n)))) :=
      inferInstance
    convert! (Function.bijective_of_subsingleton'
      (tensorPi (S := LocalizationCalculus.Spositive) (inclPt n) k))
    · convert! hS using 1
    · convert! hT using 1

theorem isRatHomologyEquiv_incl_of_torsion (n : ℕ) (hn : 2 ≤ n)
    (hpi : ∀ j, n < j + 2 → IsMulTorsion (HomotopyGroup.Pi (j + 2) (Sphere n) (sphereBasepoint n))) :
    BKRational.IsRatHomologyEquiv (TopCat.toSSet.map (TopCat.ofHom (incl n))) := by
  have hs : SimplyConnectedSpace (spherePt n).carrier := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree.simplyConnectedSpace_sphere k
  have hm : SimplyConnectedSpace (modelPt n).carrier := simplyConnectedSpace n hn
  exact isRatHomologyEquiv_of_tensorPi
    (X := spherePt n) (Y := modelPt n)
    (CWCat.isClosedHEP_singleton_univ (sphereBasepoint n))
    (CWCat.hasPointedCWType_of_cw (sphereWholeCW n) (sphereBasepoint n))
    (isClosedHEP_base n _) (hasPointedCWType n _) (inclPt n)
    (fun k => tensorPi_incl_bijective n hpi k (by omega))

end StableAdams.OddSphereHomotopyType.Rational.EM.SpherePostnikovSection
