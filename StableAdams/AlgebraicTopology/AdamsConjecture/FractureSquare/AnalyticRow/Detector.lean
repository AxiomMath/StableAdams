module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.ReedyReplacementDetector
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AnalyticRow.RationalFiberHomologyIso
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKRational
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop

noncomputable section

namespace StableAdams.RankOneFiberDegree

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))


variable (hpq : p ≠ q)
  (hz : ZWeak (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (R : Type 1) [CommRing R] (k n : ℕ) (J : Vec n) (S : RS n)
  [SimplyConnectedSpace (rationalSourceRealization.obj ((rigSObjAnU.X.sec n J).obj (zeroRS n)))]
  (hd : HasAFSRationalFibreDetector R k (kapAn p E eP eS eE e₁ e₃) n J S)
  (x : SSet.toTop.obj (((afsObj (kapAn p E eP eS eE e₁ e₃)).X.sec n J).obj (zeroRS n)))
  (y : SSet.toTop.obj (((RF.obj (afsObj (kapAn p E eP eS eE e₁ e₃))).X.sec n J).obj (zeroRS n)))
  (z : rationalSourceRealization.obj (((hatAn p E eP eS eE e₁).X.sec n J).obj (zeroRS n)))
  (w : rationalSourceRealization.obj ((rigSObjAnU.X.sec n J).obj (zeroRS n)))

def actualAnalyticRationalFibreDetector :
    anchoredFibreHomology R k (afsObj (kapAn p E eP eS eE e₁ e₃)) n J S y ⟶
      diagramFibreHomology R k ((rationalDiagramFunctor (RS n)).obj (rigSObjAnU.X.sec n J))
        (StableAdams.SectionedFibrationClassification.RigidSubset.retr (zeroRS_le n S)) w :=
  replacedAFSRationalFibreDetectorOf R k (kapAn p E eP eS eE e₁ e₃) n J S hd x y z ≫
    (hatAn_rationalFibreHomologyIso p E hpq R k n J
      (StableAdams.SectionedFibrationClassification.RigidSubset.retr (zeroRS_le n S)) eP eS eE e₁ hz z w).hom

theorem actualAnalyticRationalFibreDetector_mono :
    Mono (actualAnalyticRationalFibreDetector p E eP eS eE e₁ e₃ hpq hz R k n J S hd x y z w) := by
  have := replacedAFSRationalFibreDetectorOf_mono R k (kapAn p E eP eS eE e₁ e₃) n J S hd x y z
  unfold actualAnalyticRationalFibreDetector
  infer_instance

end StableAdams.RankOneFiberDegree
