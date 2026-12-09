module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.Realization
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ClosingEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ClosingPath
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.EdgePath

@[expose] public section

/-!
# The rank-one mapping-torus loop and its spectral trace

The equivariant map from the grading fibre induces a map on the ordinary mapping torus. On the
loop determined by a closing simplex this map gives the actual two-edge spectral parameter.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.MappingTorusLoopClass StableAdams.SuspensionSpectrumHomEquiv StableAdams.SequentialMappingCone.SequentialCone
open StableAdams.SequentialMappingCone.OrderedStableSuspension
open scoped unitInterval

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

open RankOneFractureZero ClosedMappingTorus

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))

local notation "Xr" => X₁ p E eP eS eE e₁ e₃
local notation "fX" => f₁ p E eP eS eE e₁ e₃
local notation "G" => base p E eP eS eE e₁ e₃
local notation "A" => adams p E eP eS eE e₁ e₃
local notation "R" => GammaSpace.nabla (GradedGamma.E G)
local notation "f" => GammaSpace.nablaMap (GradedHom.f A)
local notation "i" => incl p E eP eS eE e₁ e₃
local notation "Cyl" => StableAdams.FreeSequentialSpectra.parallelCylinder (𝟙 R) f

/-- The actual rank-one mapping torus maps to the realization of the actual spectral cylinder. -/
def compare : C(Torus (realizedEnd fX), SSet.toTop.obj (toSSet.obj ((Cyl).E 0))) :=
  spectrumCompareAlong f i (incl_adams p E eP eS eE e₁ e₃)

variable (x : (X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))
variable (c : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
  ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) x) x)

private def realizedClosing : Path (realizedEnd fX (RealizationPiZero.vertex (K := Xr) x))
    (RealizationPiZero.vertex (K := Xr) x) :=
  (RankOneFractureClose.closingPath p E eP eS eE e₁ e₃ x c).cast
    (vertex_naturality fX x).symm rfl

/-- The increasing interval followed by the affine realization of the closing simplex. -/
def loop : Path (ClosedMappingTorus.vertex (realizedEnd fX) (RealizationPiZero.vertex (K := Xr) x))
    (ClosedMappingTorus.vertex (realizedEnd fX) (RealizationPiZero.vertex (K := Xr) x)) :=
  ClosedMappingTorus.loop (realizedEnd fX) (RealizationPiZero.vertex (K := Xr) x)
    (realizedClosing p E eP eS eE e₁ e₃ x c)

/-- The image of the ordinary loop is the specified spectral loop, pointwise in the interval. -/
theorem compare_loop_apply (t : unitInterval) :
    compare p E eP eS eE e₁ e₃ (loop p E eP eS eE e₁ e₃ x c t) =
      closedRealLoop f ((i).app (op ⦋0⦌) x) (RankOneFractureTrace.closing p E eP eS eE e₁ e₃ x c) t := by
  exact spectrumCompareAlong_loop_apply (a := fX) f i (incl_adams p E eP eS eE e₁ e₃)
    x (RankOneFractureTrace.closing p E eP eS eE e₁ e₃ x c)
    (realizedClosing p E eP eS eE e₁ e₃ x c)
    (fun s => (congrArg (SSet.toTop.map i)
      (RankOneFractureClose.closingPath_apply p E eP eS eE e₁ e₃ x c s)).trans
        (simplex_naturality i c.edge (stdSimplexHomeomorphUnitInterval.symm s))) t

/-- The trace of the ordinary loop is the trace obtained using the directly included closing
simplex after spectrum replacement. -/
theorem stableTrace_eq_replacementTrace :
    stableTrace Cyl ((loop p E eP eS eE e₁ e₃ x c).map (compare p E eP eS eE e₁ e₃).continuous) =
      replacementTrace R f
        ((inclQ p E eP eS eE e₁ e₃).app (op ⦋0⦌) x)
        (RankOneFractureTrace.closingQ p E eP eS eE e₁ e₃ x c) :=
  (stableTrace_ext Cyl _ _ (compare_loop_apply p E eP eS eE e₁ e₃ x c)).trans
    (RankOneFractureTrace.replacementTrace_eq p E eP eS eE e₁ e₃ x c).symm

/-- The positive boundary of the trace of the mapped ordinary loop is the suspension of the
included rank-one vertex class. -/
theorem stableTrace_boundary :
    stableHomotopyGroupMap (StableAdams.FreeSequentialSpectra.collapse (𝟙 R) f) 1
      (stableTrace Cyl ((loop p E eP eS eE e₁ e₃ x c).map (compare p E eP eS eE e₁ e₃).continuous)) =
      (Positive.sIso R 1).hom (vertexStable R ((i).app (op ⦋0⦌) x)) := by
  rw [stableTrace_eq_replacementTrace]
  exact RankOneFractureTrace.replacementTrace_boundary p E eP eS eE e₁ e₃ x c

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
