module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.HomotopyFiber
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pointed realization of vertex-preserving simplicial maps

* `realPt`: the pointed realization `|ULift f|` of a simplicial map preserving chosen vertices;
* `realPt_comp_eq`: a commuting square of such maps realizes to a commuting square of pointed maps;
* `singMap_vF`: `Sing` of a continuous map `f` sends the vertex of a point `a` to the vertex of
  `f a`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory
  StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization
  StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

set_option linter.unusedSectionVars false

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

/-- The pointed realization `|ULift f|` of a simplicial map preserving chosen vertices. -/
def realPt {X Y : SSet.{0}} (f : X ⟶ Y) {x : X _⦋0⦌} {y : Y _⦋0⦌} (h : f.app _ x = y) :
    PtHom (⟨|SSet.uliftFunctor.{1, 0}.obj X|, vertex (upV x)⟩ : PtSp.{1})
      ⟨|SSet.uliftFunctor.{1, 0}.obj Y|, vertex (upV y)⟩ :=
  ⟨(SSet.toTop.map (SSet.uliftFunctor.{1, 0}.map f)).hom, by
    change SSet.toTop.map _ (vertex _) = _
    rw [← vertex_naturality]
    exact congrArg (fun z => vertex (upV z)) h⟩

theorem realPt_comp_eq {X Y Y' Z : SSet.{0}} {x : X _⦋0⦌} {y : Y _⦋0⦌} {y' : Y' _⦋0⦌} {z : Z _⦋0⦌}
    (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X ⟶ Y') (g' : Y' ⟶ Z) (hf : f.app _ x = y) (hg : g.app _ y = z)
    (hf' : f'.app _ x = y') (hg' : g'.app _ y' = z) (h : f ≫ g = f' ≫ g') :
    PtHom.comp (realPt g hg) (realPt f hf) = PtHom.comp (realPt g' hg') (realPt f' hf') := by
  refine PtHom.ext (ContinuousMap.ext fun w => ?_)
  change SSet.toTop.map _ (SSet.toTop.map _ w) = SSet.toTop.map _ (SSet.toTop.map _ w)
  rw [StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFibre.toTop_map_comp_apply', StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFibre.toTop_map_comp_apply',
    ← Functor.map_comp, ← Functor.map_comp, h]

variable (n : ℕ) (I : Fin n → ℕ)

theorem singMap_vF {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : TopCat.of A ⟶ TopCat.of B) (a : A) :
    (TopCat.toSSet.map f).app _ (Untwist.vF a) = Untwist.vF (f a) := rfl

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
