module

public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.ArithmeticLocalization
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.FiniteProduct
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.IntegralHomology
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankFiber
import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.PiZero
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift
import StableAdams.AlgebraicTopology.SphericalFibration.NormalizerComparison.HomologyFinitelyGenerated
import StableAdams.AlgebraicTopology.SingularHomology.ULift
import StableAdams.AlgebraicTopology.KTheory.Connective.DimensionPi0
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.SingularHomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual rank fibres in the domain of `𝒫_p`; the `𝒫_p`-localized unitary comparison

* `intCoeff0`, **`fgm_zero_coeff_iff`**, **`finite_singH_zero_iff`**: the universe-zero form of
  `finite_singH_ulift_iff` (`Module.Finite ℤ (singH (ULift ℤ) |K| k) ↔ FGM H_k(K; ℤ)` for `K : SSet.{0}`), through
  `fg_singH_iff_mathlibH`, `homologyMapIsoF`, the weak unit and homology invariance;
* **`hasGoodFib_of_goodU`**: `GoodU A` and a vertex give the universe-zero domain `HasGoodFib A` of the `𝒫_p`
  theorems (`realULiftHomeo`, homotopy-equivalence invariance of simple connectivity);
* **`hasGoodFib_rankHom`**, **`hasGoodFib_dimHom`**: every rank fibre of `KGeom(X)` and of the block-sum `BGLnat(X)` is
  in that domain (`GoodU`, vertices from the π₀-bijective ranks);
* **`klToBl_levelWeak_pU`**: for the actual `𝒫_p = pUFunctor p`, the localized unitary comparison
  `KLoc 𝒫_p ⟶ BLoc 𝒫_p` is a levelwise weak equivalence, with no hypothesis.
-/

open CategoryTheory Limits AlgebraicTopology Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ArithmeticFractureSquare.SerreSS
  StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates StableAdams.ConnectiveComplexKTheory.KGeom
  StableAdams.ConnectiveComplexKTheory.HZ StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ArithmeticFractureSquare.ModP

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

/-- Universe-zero `ULift ℤ` coefficients. -/
abbrev intCoeff0 : ModuleCat.{0} (ULift.{0} ℤ) := ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ)

/-- `H_n(K; ULift ℤ)` is finitely generated iff `H_n(K; ℤ)` is. -/
theorem fgm_zero_coeff_iff (K : SSet.{0}) (n : ℕ) : FGM (K.homology intCoeff0 n) ↔ FGM (K.homology intCoeff n) := by
  change AddGroup.FG ((forget₂ (ModuleCat.{0} (ULift.{0} ℤ)) AddCommGrpCat.{0}).obj (K.homology intCoeff0 n)) ↔
    AddGroup.FG ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).obj (K.homology intCoeff n))
  exact fg_iff_of_addEquiv (homologyMapIsoF (forget₂ (ModuleCat.{0} (ULift.{0} ℤ)) AddCommGrpCat.{0}) K intCoeff0 n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (((SSet.chainComplexFunctor AddCommGrpCat.{0}).mapIso
        ((AddEquiv.ulift : ULift.{0} ℤ ≃+ ℤ).toAddCommGrpIso)).app K) ≪≫
    (homologyMapIsoF (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}) K intCoeff n).symm).addCommGroupIsoToAddEquiv

/-- **The universe-zero integral finite-generation bridge.** -/
theorem finite_singH_zero_iff (K : SSet.{0}) (k : ℕ) :
    Module.Finite ℤ (singH (ULift.{0} ℤ) (TopCat.of (SSet.toTop.obj K)) k) ↔ FGM (K.homology intCoeff k) := by
  refine (Module.Finite.iff_addGroup_fg).trans ?_
  refine (fg_singH_iff_mathlibH (ULift.{0} ℤ) _ k).trans ?_
  rw [← fgm_zero_coeff_iff]
  have hq := StableAdams.ArithmeticFractureSquare.SimplicialModel.simplicial_weak_equivalences_induce_homology_isomorphisms
    (ULift.{0} ℤ) _ (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakEquivalence_unit K)
  have : IsIso (SSet.homologyMap (sSetTopAdj.unit.app K) intCoeff0 k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ k).1 inferInstance
  exact (fgm_iff_of_linearEquiv (asIso (SSet.homologyMap (sSetTopAdj.unit.app K) intCoeff0 k)).toLinearEquiv).symm

/-- **`GoodU` with a vertex gives the domain of the `𝒫_p` theorems.** -/
theorem hasGoodFib_of_goodU (A : SSet.{0}) (hA : GoodU A) (x : A _⦋0⦌) : HasGoodFib A := by
  obtain ⟨hsc, hfin⟩ := hA
  refine ⟨⟨x⟩, ?_, fun k => (finite_singH_zero_iff A k).2 ((finite_singH_ulift_iff A k).1 (hfin k))⟩
  exact (StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal.realULiftHomeo.{1, 0} A).symm.toHomotopyEquiv.simplyConnectedSpace

/-- **Every rank fibre of `KGeom(X)` is in the domain of `𝒫_p`.** -/
theorem hasGoodFib_rankHom (X : FinPt) (v : Vec ℕ X) : HasGoodFib (fib rankHom X v) := by
  have := ((bijective_iff_fib_connected rankHom X).1 (isPiZeroBij_rankHom X)) v
  obtain ⟨x⟩ : (fib rankHom X v).Nonempty := inferInstance
  exact hasGoodFib_of_goodU _ (goodU_fib_rankHom X v) x

/-- **Every rank fibre of the block-sum `BGLnat(X)` is in the domain of `𝒫_p`.** -/
theorem hasGoodFib_dimHom (X : FinPt) (v : Vec ℕ X) : HasGoodFib (fib dimHom X v) := by
  have := ((bijective_iff_fib_connected dimHom X).1 (isPiZeroBij_dimHom X)) v
  obtain ⟨x⟩ : (fib dimHom X v).Nonempty := inferInstance
  exact hasGoodFib_of_goodU _ (goodU_fib_dimHom X v) x

variable (p : ℕ) [Fact p.Prime]

/-- **The `𝒫_p`-localized unitary comparison is a levelwise weak equivalence**, unconditionally. -/
theorem klToBl_levelWeak_pU (X : FinPt) :
    SSetW.IsWeakEquivalence (PtSSet.toSSet.map ((klToBl (pUFunctor p)).hom.app X)) :=
  klToBl_weak_pU p (fun X v _ => hasGoodFib_rankHom X v) (fun X v _ => hasGoodFib_dimHom X v) X

end StableAdams.AlgebraicPermutativeCategories.RankLocal
