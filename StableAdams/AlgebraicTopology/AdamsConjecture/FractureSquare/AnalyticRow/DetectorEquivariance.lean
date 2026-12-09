module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AnalyticRow.Detector
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AnalyticRow.AdamsRationalFiberSquare
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.DiagramFiberMap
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


private theorem compose_square {C : Type*} [Category C] {X Y Z : C}
    (d : X ⟶ Y) (e : Y ⟶ Z) (f : X ⟶ X) (g : Y ⟶ Y) (h : Z ⟶ Z)
    (hd : f ≫ d = d ≫ g) (he : g ≫ e = e ≫ h) :
    f ≫ (d ≫ e) = (d ≫ e) ≫ h := by
  rw [← Category.assoc, hd, Category.assoc, he, ← Category.assoc]

theorem actualAnalyticRationalFibreDetector_equivariant :
    letI : SimplyConnectedSpace (SSet.toTop.obj
      (((RF.obj (afsObj (kapAn p E eP eS eE e₁ e₃))).X.sec n J).obj (zeroRS n))) :=
        (section_replacement_simplyConnected_iff (afsObj (kapAn p E eP eS eE e₁ e₃))
          n J (zeroRS n)).mp hd.1
    letI : SimplyConnectedSpace
        (((rationalDiagramFunctor (RS n)).obj (rigSObjAnU.X.sec n J)).obj (zeroRS n)) :=
      inferInstanceAs (SimplyConnectedSpace
        (rationalSourceRealization.obj ((rigSObjAnU.X.sec n J).obj (zeroRS n))))
    anchoredReplacedFibreHomologyMap R k (psiAFSTop p E eP eS eE e₁ e₃) n J S y y ≫
      actualAnalyticRationalFibreDetector p E eP eS eE e₁ e₃ hpq hz R k n J S hd x y z w =
    actualAnalyticRationalFibreDetector p E eP eS eE e₁ e₃ hpq hz R k n J S hd x y z w ≫
      diagramFibreMap R k ((rationalDiagramFunctor (RS n)).map
        (StableAdams.ArithmeticFractureSquare.RigidReedyU.secNat (psiAnRigSU q (Fact.out : q.Prime).pos) n J))
        (StableAdams.SectionedFibrationClassification.RigidSubset.retr (zeroRS_le n S)) w w := by
  let _ := hd.1
  let _ := hd.2.choose
  let _ := (section_replacement_simplyConnected_iff (afsObj (kapAn p E eP eS eE e₁ e₃))
    n J (zeroRS n)).mp hd.1
  have hδ := actualAdams_replacedRationalFibre_homology_square p E eP eS eE e₁ e₃
    R k n J S x x y y z z
  rw [rationalSourceFibreMap_eq_diagram] at hδ
  exact compose_square
    (replacedAFSRationalFibreDetectorOf R k (kapAn p E eP eS eE e₁ e₃) n J S hd x y z)
    (hatAn_rationalFibreHomologyIso p E hpq R k n J
      (StableAdams.SectionedFibrationClassification.RigidSubset.retr (zeroRS_le n S)) eP eS eE e₁ hz z w).hom _ _ _ hδ
    (hatAn_rationalFibreHomologyIso_equivariant p E hpq R k n J
      (StableAdams.SectionedFibrationClassification.RigidSubset.retr (zeroRS_le n S)) eP eS eE e₁ hz z w)

end StableAdams.RankOneFiberDegree
