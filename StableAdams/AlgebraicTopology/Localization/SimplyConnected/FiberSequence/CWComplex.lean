module

public import StableAdams.Topology.Homotopy.HomotopyPullback.MappingPathZigzag
public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.FiberSequence.Comparison
import StableAdams.Topology.CWComplex.HomotopyType.SequentialColimit
import StableAdams.Topology.CWComplex.HomotopyType.Attachment
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.FiberSequence.WeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The strict localization `L_S` preserves fiber sequences of CW complexes

For pointed maps `F --j--> E --p--> B` of simply connected Hausdorff CW complexes (arbitrary
basepoints) with strict zero composite `PtHom.comp p j = PtHom.zero F B`, the comparison
`c = comparison j p S hpj : L_S F → hofib(L_S p)`, `z ↦ (L_S j(z), constant path)`, is a weak
equivalence as soon as `fiberComparison j p hpj : F → hofib(p)`, `z ↦ (j z, const)`, is one
(`isCubicalWeakEquivalence_comparison_of_cwComplex`). Here `hofib(f) = P(f; y₀)` is
`PathModels.pathFiber` and weak equivalence is `Serre.IsCubicalWeakEquivalence`.

This is `isCubicalWeakEquivalence_comparison`, whose well-pointedness and
`Telescope.HasPointedCWType` hypotheses hold for CW complexes.
-/

open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope
open scoped unitInterval Topology

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber

/-! ### Actual CW complexes -/

/-- **`c` is a weak equivalence for simply connected Hausdorff CW complexes** (arbitrary
basepoints), given a fiber sequence with strict zero composite. -/
theorem isCubicalWeakEquivalence_comparison_of_cwComplex (S : Submonoid ℤ) {F E B : PtSp.{u}}
    (j : PtHom F E) (p : PtHom E B) [SimplyConnectedSpace F.carrier] [T2Space F.carrier]
    [Topology.CWComplex (Set.univ : Set F.carrier)] [SimplyConnectedSpace E.carrier]
    [T2Space E.carrier] [Topology.CWComplex (Set.univ : Set E.carrier)]
    [SimplyConnectedSpace B.carrier] [T2Space B.carrier]
    [Topology.CWComplex (Set.univ : Set B.carrier)] (hpj : PtHom.comp p j = PtHom.zero F B)
    (hfib : IsCubicalWeakEquivalence (fiberComparison j p hpj)) :
    IsCubicalWeakEquivalence (comparison j p S hpj) :=
  isCubicalWeakEquivalence_comparison S j p hpj (CWCat.isClosedHEP_singleton_univ F.base)
    (CWCat.hasPointedCWType_of_cw inferInstance F.base) (CWCat.isClosedHEP_singleton_univ E.base)
    (CWCat.hasPointedCWType_of_cw inferInstance E.base) (CWCat.isClosedHEP_singleton_univ B.base)
    (CWCat.hasPointedCWType_of_cw inferInstance B.base) hfib

end StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber
