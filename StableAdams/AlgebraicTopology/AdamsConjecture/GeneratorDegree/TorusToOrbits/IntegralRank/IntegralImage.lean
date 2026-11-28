module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.LoopClass.Hom
public import StableAdams.AlgebraicTopology.GammaSpace.Graded.IntegralGrading
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The integral coefficient image of the original rank-one fibre

The integer grading is invariant under the actual sectioned Adams map. The
original rank-one inclusion maps to the integer coefficient vertex with value
one. These equations concern the original universe-one source and do not
assert that an arbitrary forward target admits an integral-rank equivalence.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.SuspensionSpectrumHomEquiv StableAdams.FreeSequentialSpectra StableAdams.HomotopyCoequalizerBoundary

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open RankOneFractureZero SegalIntegralGrading

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
local notation "G" => base p E eP eS eE e₁ e₃
local notation "R₀" => GammaSpace.nabla (GradedGamma.E G)

/-- The integer Γ-map on the original replaced fracture base. -/
def segalOriginalIntegerGrade : GradedGamma.E G ⟶ integerGamma.{1} := integerGrade G

/-- The original actual Segal spectrum map to the integer coefficient spectrum. -/
def segalOriginalIntegerSpectrum : R₀ ⟶ integerGamma.{1}.nabla := integerGradeSpectrum G
local notation "r" => segalOriginalIntegerSpectrum p E eP eS eE e₁ e₃

/-- The integer vector of the literal rank-one grading has nonbasepoint coefficient one. -/
theorem segalRankOneIntegerVec_one : (integerVec.{1} rankOne).1 1 = (1 : ULift.{1} ℤ) := rfl

/-- The original rank-one stable class has the actual integer coefficient vertex image. -/
theorem segalOriginalIntegerSpectrum_stable_incl
    (y : (X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌)) :
    stableHomotopyGroupMap r 0 (vertexStable R₀ ((incl p E eP eS eE e₁ e₃).app (op ⦋0⦌) y)) =
      vertexStable integerGamma.{1}.nabla (integerVertex.{1} rankOne) :=
  integerGradeSpectrum_stable_vertex G rankOne y

section Forward
variable (y : (X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))
  {D : GammaSpace.{1}} (g : D ⟶ D)
  (h : GradedGamma.E (base p E eP eS eE e₁ e₃) ⟶ D)
  (hh : GradedHom.f (adams p E eP eS eE e₁ e₃) ≫ h = h ≫ g)
  (cy : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
    ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) y) y)
  (j : D ⟶ integerGamma.{1})
  (hj : h ≫ j = segalOriginalIntegerGrade p E eP eS eE e₁ e₃)
local notation "vf" => segalRankOneFixedVertex p E eP eS eE e₁ e₃ y cy g h hh
local notation "t₀" => segalRankOneStableTraceClass p E eP eS eE e₁ e₃ y g h hh cy

include hj in
/-- A supplied actual forward rank triangle preserves the original integer coefficient image. -/
theorem segalRankOneForwardIntegerImage :
    stableHomotopyGroupMap (GammaSpace.nablaMap j) 0 (vf).val =
      vertexStable integerGamma.{1}.nabla (integerVertex.{1} rankOne) := by
  change stableHomotopyGroupMap (GammaSpace.nablaMap j) 0
    (vertexStable D.nabla (((GammaSpace.nablaMap h).f 0).app (op ⦋0⦌)
      ((incl p E eP eS eE e₁ e₃).app (op ⦋0⦌) y))) = _
  have hs := congrArg (fun m => stableHomotopyGroupMap (nablaFunctor.map m) 0) hj
  rw [Functor.map_comp, stableHomotopyGroupMap_comp] at hs
  have hv := ConcreteCategory.congr_hom hs
    (vertexStable R₀ ((incl p E eP eS eE e₁ e₃).app (op ⦋0⦌) y))
  exact (congrArg (stableHomotopyGroupMap (GammaSpace.nablaMap j) 0)
    (vertexStable_natural (GammaSpace.nablaMap h) _).symm).trans
      (hv.trans (segalOriginalIntegerSpectrum_stable_incl p E eP eS eE e₁ e₃ y))

include hj in
/-- The actual positive closed-loop boundary has the same coefficient image along a forward rank triangle. -/
theorem segalRankOnePositiveBoundaryIntegerImage :
    stableHomotopyGroupMap (GammaSpace.nablaMap j) 0
      (positiveBoundary D.nabla (GammaSpace.nablaMap g) t₀) =
        vertexStable integerGamma.{1}.nabla (integerVertex.{1} rankOne) := by
  have hb := congrArg Subtype.val
    (segalRankOneStableTraceClass_boundary p E eP eS eE e₁ e₃ y g h hh cy)
  exact (congrArg (stableHomotopyGroupMap (GammaSpace.nablaMap j) 0) hb).trans
    (segalRankOneForwardIntegerImage p E eP eS eE e₁ e₃ y g h hh cy j hj)
end Forward

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
