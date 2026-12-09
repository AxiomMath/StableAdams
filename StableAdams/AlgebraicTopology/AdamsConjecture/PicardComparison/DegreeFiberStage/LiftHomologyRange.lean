module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.Lift
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.BasepointConjugacy
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HurewiczReduction.RelativeHurewicz
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.HomologyStabilization.DegreeZero
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.Connectivity
open StableAdams.McDuffSegalGroupCompletion

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

theorem homology_iso_of_realized_based_range {X Y : SSet.{1}}
    [Subsingleton X.π₀] [Subsingleton Y.π₀] (f : X ⟶ Y) (q : ℕ)
    (x : SSet.toTop.obj X)
    (lower : ∀ i < q, Function.Bijective
      (homotopyGroupMap (Fin (i+1)) (SSet.toTop.map f).hom x))
    (top : Function.Surjective (homotopyGroupMap (Fin (q+1)) (SSet.toTop.map f).hom x)) :
    IsIso (SSet.homologyMap f liftedIntegerCoefficient q) := by
  let fReal := SSet.toTop.map f
  let fKan := TopCat.toSSet.map fReal
  let v := (TopCat.toSSetObj₀Equiv (X := SSet.toTop.obj X)).symm x
  have unitX := KanQuillen.isWeakEquivalence_unit X
  have unitY := KanQuillen.isWeakEquivalence_unit Y
  have xConn : Subsingleton (TopCat.toSSet.obj (SSet.toTop.obj X)).π₀ := by
    have : Subsingleton ((𝟭 SSet.{1}).obj X).π₀ := inferInstanceAs (Subsingleton X.π₀)
    exact unitX.bijective_mapπ₀.surjective.subsingleton
  have yConn : Subsingleton (TopCat.toSSet.obj (SSet.toTop.obj Y)).π₀ := by
    have : Subsingleton ((𝟭 SSet.{1}).obj Y).π₀ := inferInstanceAs (Subsingleton Y.π₀)
    exact unitY.bijective_mapπ₀.surjective.subsingleton
  have basepoint : TopCat.toSSetObj₀Equiv v = x := Equiv.apply_symm_apply _ _
  have compare (n : ℕ) :
      Conj (KanCx.mapπ (n := n) fKan (rfl : fKan.app _ v = _))
        (homotopyGroupMap (Fin n) fReal.hom x) := by
    rw [← basepoint]
    exact conj_sing fReal n v
  have connected := conn_of_connected_based_range fKan q v
    (fun i hi => (compare (i+1)).bijective_iff.mpr (lower i hi))
    ((compare (q+1)).surjective_iff.mpr top)
  exact homology_iso_of_kan_conn_square f fKan _ _ unitX unitY
    (sSetTopAdj.unit.naturality f) (q+1) q (Nat.lt_succ_self q) connected

variable (p : ℕ) [Fact p.Prime] (k : ℕ)

open StableAdams.PicardGammaSpace

variable {S : SSet.{1}} (source : S ⟶ originalMayUnaryFiber p k)
  (geometric : S ⟶ InvertibleFiberCore.invertibleCore (presentation p) (monoidalPresentation p))
  (square : geometric ≫ originalPicardCoreToUnary p = source ≫ originalMayAmbientDegreeFiberMap p k ≫
    ambientPicardUnaryDegreeFiberInclusion p (2 * (k : ℤ)))

private abbrev stage := originalMayCoreStageLift p k source geometric square

/-- The range required of the actual degree-fibre comparison, stated on its
realization at the given source point. -/
theorem originalMayCoreStageLift_homology_isIso_of_realized_range
    (weakSource : SSetW.IsWeakEquivalence source) (q : ℕ) (x : SSet.toTop.obj S)
    (lower : ∀ i < q, Function.Bijective
      (homotopyGroupMap (Fin (i+1)) (SSet.toTop.map (stage p k source geometric square)).hom x))
    (top : Function.Surjective
      (homotopyGroupMap (Fin (q+1)) (SSet.toTop.map (stage p k source geometric square)).hom x)) :
    IsIso (SSet.homologyMap (originalMayStrictEvenUnaryFiberMap p k) liftedIntegerCoefficient q) := by
  have : Subsingleton (originalMayUnaryFiber p k).π₀ :=
    originalMayUnaryFiber_components_subsingleton p k
  have : Subsingleton S.π₀ := weakSource.bijective_mapπ₀.injective.subsingleton
  have := originalPicardCoreDegreeFiber_connected p (2 * (k : ℤ))
  exact (originalMayCoreStageLift_homology_isIso_iff p k source geometric square weakSource q).1
    (homology_iso_of_realized_based_range (stage p k source geometric square) q x lower top)

end StableAdams.EvenPicardSpectrum.MayRectification
