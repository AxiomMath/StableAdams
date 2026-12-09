module

public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.HomotopyGroup
public import StableAdams.AlgebraicTopology.Completion.Rational.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopyGroup.SingularWeakEquivalence
import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.Complete
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Topology
import StableAdams.Tactic.Extensions

@[expose] public section

set_option autoImplicit false

open CategoryTheory
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization
open StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope
open scoped Topology.Homotopy

universe u

namespace StableAdams.OddSphereHomotopyType.Rational

theorem isCubicalWeakEquivalence_lsMap_of_tensorPi
    (S : Submonoid ℤ) {X Y : PtSp.{u}}
    [SimplyConnectedSpace X.carrier] [SimplyConnectedSpace Y.carrier]
    (hX : IsClosedHEP.{u} ({X.base} : Set X.carrier))
    (hXc : HasPointedCWType X.carrier X.base)
    (hY : IsClosedHEP.{u} ({Y.base} : Set Y.carrier))
    (hYc : HasPointedCWType Y.carrier Y.base)
    (f : PtHom X Y)
    (hf : ∀ k : ℕ, Function.Bijective (tensorPi (S := S) f k)) :
    Serre.IsCubicalWeakEquivalence (lsMap S f) := by
  have := StrictLocalization.simplyConnectedSpace_LS S X
  have := StrictLocalization.simplyConnectedSpace_LS S Y
  refine isCubicalWeakEquivalence_of_simplyConnected _ (lsBase S X) fun k => ?_
  refine bijective_sffc01_of_bijective_map _ (lsMap_base S f) ?_
  have hsq := congrArg DFunLike.coe (theta_natural (S := S) f k)
  simp only [LinearMap.coe_comp] at hsq
  have hL : Function.Bijective (lsPi (S := S) f k) := by
    refine (Function.Bijective.of_comp_iff _ (bijective_theta X hX hXc k)).1 ?_
    rw [hsq]
    exact (bijective_theta Y hY hYc k).comp (hf k)
  exact (Additive.toMul.bijective.comp hL).comp Additive.ofMul.bijective

theorem isRatHomologyEquiv_of_tensorPi
    {X Y : PtSp.{u}}
    [SimplyConnectedSpace X.carrier] [SimplyConnectedSpace Y.carrier]
    (hX : IsClosedHEP.{u} ({X.base} : Set X.carrier))
    (hXc : HasPointedCWType X.carrier X.base)
    (hY : IsClosedHEP.{u} ({Y.base} : Set Y.carrier))
    (hYc : HasPointedCWType Y.carrier Y.base)
    (f : PtHom X Y)
    (hf : ∀ k : ℕ, Function.Bijective
      (tensorPi (S := LocalizationCalculus.Spositive) f k)) :
    BKRational.IsRatHomologyEquiv (TopCat.toSSet.map (TopCat.ofHom f.toFun)) := by
  have hL := isCubicalWeakEquivalence_lsMap_of_tensorPi
    LocalizationCalculus.Spositive hX hXc hY hYc f hf
  have hLH := BKCompleteness.isRatHomologyEquiv_of_isWeakEquivalence
    (TopCat.toSSet.map (TopCat.ofHom (lsMap LocalizationCalculus.Spositive f)))
    (BKCompleteness.isWeakEquivalence_toSSet_map _
      (SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence hL))
  have hcomp := BKCompleteness.isRatHomologyEquiv_comp
    (BKRational.eta_isRatHomologyEquiv X hX hXc) hLH
  have heq :
      TopCat.toSSet.map (TopCat.ofHom (eta LocalizationCalculus.Spositive X)) ≫
        TopCat.toSSet.map (TopCat.ofHom (lsMap LocalizationCalculus.Spositive f)) =
      TopCat.toSSet.map (TopCat.ofHom f.toFun) ≫
        TopCat.toSSet.map (TopCat.ofHom (eta LocalizationCalculus.Spositive Y)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
  rw [heq] at hcomp
  exact BKCompleteness.isRatHomologyEquiv_of_comp_left
    (BKRational.eta_isRatHomologyEquiv Y hY hYc) hcomp

end StableAdams.OddSphereHomotopyType.Rational
