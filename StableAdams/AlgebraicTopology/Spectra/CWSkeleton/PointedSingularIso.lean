module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SmashLaxMonoidal
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.PointedCofiber
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pointed singular complexes of based homeomorphic spaces

* **`sTIso`**: a based homeomorphism induces an isomorphism of the pointed singular complexes `sT`;
* **`sTSing`**: for a based CGWH space `A`, `sT A A.pt` is the pointed singular complex
  `singFunctor.obj A`.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Topology Set
open StableAdams.RetractiveCofiber.RetractiveSpanBar StableAdams.RetractiveCofiber.OrdinarySpanFibre
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp
open HomotopicalAlgebra
open StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.SingularSmash
open StableAdams.GammaSpaceHomotopyTheory (Spectrum)

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.CWTransport

section Sing

/-- **Pointed singular complexes of based homeomorphic spaces.** -/
def sTIso {P Q : TopCat.{0}} (e : P ≅ Q) (p : P) (q : Q) (h : e.hom p = q) : sT P p ≅ sT Q q :=
  Under.isoMk (TopCat.toSSet.mapIso e) (pointSingMap e.hom h).hs

theorem sTIso_hom_right {P Q : TopCat.{0}} (e : P ≅ Q) (p : P) (q : Q) (h : e.hom p = q) :
    (sTIso e p q h).hom.right = TopCat.toSSet.map e.hom := rfl

/-- **`sT` is the pointed singular complex** of a based CGWH space. -/
def sTSing (A : PtCGWH.{0}) : sT A.X.obj A.pt ≅ singFunctor.obj A :=
  Under.isoMk (Iso.refl _) (by
    ext n x
    rfl)

end Sing

end StableAdams.ConnectiveComplexKTheory.CWTransport
