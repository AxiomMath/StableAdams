module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Realization.SingularCounit
public import StableAdams.Topology.CWComplex.HomotopyType.WellPointed
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Topology.CWComplex.HomotopyType.SequentialColimit
import StableAdams.Topology.CWComplex.HomotopyType.Attachment
import StableAdams.Topology.CWComplex.HomotopyType.Pointed
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology

namespace StableAdams.SectionedFibrationClassification.RealizedFreeZeroCWCounit

open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.PtCGWH StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevel
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroCounit
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.CWHEP

theorem counit_weak (A : PtCGWH.{0}) :
    Serre.IsCubicalWeakEquivalence (counit A) := by
  exact SingularCounitTriad.isCubicalWeakEquivalence_of_conj
    (TopCat.homeoOfIso (SSet.toTop.mapIso (singIso A))) (Homeomorph.refl A)
    (fun _ ↦ rfl) (SingularCounitTriad.isCubicalWeakEquivalence_counit (TopCat.of A))

theorem exists_counit_basedHomotopyEquiv (A : PtCGWH.{0})
    (hA : IsClosedHEP.{0} ({A.pt} : Set A)) (hAc : HasCWType A) :
    ∃ e : BasedHomotopyEquiv (SSet.toTop.obj (sing A).right) A (base (sing A)) A.pt,
      e.toFun = counit A := by
  have : T2Space (SSet.toTop.obj (sing A).right) := Hausdorff.t2Space (sing A).right
  letI : CWComplex (Set.univ : Set (SSet.toTop.obj (sing A).right)) :=
    RealizationCW.instCWComplex (sing A).right
  exact exists_basedHomotopyEquiv_of_weakEquivalence_cwType
    (CWCat.isClosedHEP_singleton_univ _) hA
    (PointedCWHomotopyType.hasCWType_of_hasPointedCWType
      (CWCat.hasPointedCWType_of_cw inferInstance (base (sing A)))) hAc
    (counit A) (counit_base A) (counit_weak A)

theorem exists_counit_basedHomotopyEquiv_cw (A : PtCGWH.{0})
    [T2Space A] [CWComplex (Set.univ : Set A)] :
    ∃ e : BasedHomotopyEquiv (SSet.toTop.obj (sing A).right) A (base (sing A)) A.pt,
      e.toFun = counit A :=
  exists_counit_basedHomotopyEquiv A (CWCat.isClosedHEP_singleton_univ A.pt)
    (PointedCWHomotopyType.hasCWType_of_hasPointedCWType (CWCat.hasPointedCWType_of_cw inferInstance A.pt))

end StableAdams.SectionedFibrationClassification.RealizedFreeZeroCWCounit
