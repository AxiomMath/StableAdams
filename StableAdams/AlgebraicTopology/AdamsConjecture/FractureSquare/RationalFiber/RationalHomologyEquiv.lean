module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.LocalizationFiberComparison
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.AllGrades
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag
import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.GLInclusionRealization
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.DiagramFunctor
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder
open StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.Serre

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

theorem rationalSourceRealization_weak_of_rat {X Y : SSet.{u}} (f : X ⟶ Y)
    (x : X _⦋0⦌) (hf : IsRatHomologyEquiv f) :
    IsCubicalWeakEquivalence (rationalSourceRealization.map f).hom :=
  StableAdams.ConnectiveComplexKTheory.isCubicalWeakEquivalence_toTop_map _
    (isWeakEquivalence_toSSet_map _ (rat_completion_map_isWeakEquivalence f x hf).2)

theorem rationalKanSectionMap_weak_of_rat {A G : RigSObj.{u}} (f : A ⟶ G)
    (n : ℕ) (J : Vec n) (S : RS n)
    (x : ((A.X.sec n J).obj S) _⦋0⦌)
    (hf : IsRatHomologyEquiv ((StableAdams.ArithmeticFractureSquare.RigidReedyU.secNat f n J).app S)) :
    IsCubicalWeakEquivalence (rationalKanSectionMap f n J S).hom := by
  let h₁ := rationalSourceRealization_weak_of_rat ((StableAdams.ArithmeticFractureSquare.RigidReedyU.secNat f n J).app S) x hf
  let h₂ := rationalSourceRealization_weak
    (sSetTopAdj.unit.app ((G.X.sec n J).obj S))
    (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakEquivalence_unit _)
  simpa only [rationalKanSectionMap, Functor.map_comp, TopCat.hom_comp] using h₂.comp h₁

theorem rationalKanTauTop_weak (eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
    (n : ℕ) (J : Vec n) (S : RS n) :
    IsCubicalWeakEquivalence
      (rationalKanSectionMap (rigTau (singularAnalyticRealization (𝟭 SSet.{0})) eT₁ eT₃) n J S).hom := by
  exact rationalKanSectionMap_weak_of_rat _ n J S (topENVtx eT₁ n J S)
    (StableAdams.ArithmeticFractureSquare.DiskSphere.ratTauTop_all J eT₁ eT₃ S (topENVtx eT₁ n J S))

end StableAdams.RankOneFiberDegree
