module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.LoopClass.GammaHomotopy
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.EdgeHomotopy
import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.EdgeExtension
import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.EdgePostcomposition
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Original rank-one traces from enriched Γ edges

The two homotopy endpoints are the faces of an actual mapping-complex edge.
The original rank-one inclusion, affine closing simplex and winding are retained.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.MappingTorusLoopClass StableAdams.SuspensionSpectrumHomEquiv StableAdams.SectionedFibrationClassification.BFGamma StableAdams.SequentialMappingCone.SequentialCone
open scoped unitInterval Topology.Homotopy
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open RankOneFractureZero ClosedMappingTorus SegalInterval

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))

local notation "B" => GradedGamma.E (base p E eP eS eE e₁ e₃)
local notation "f" => GradedHom.f (adams p E eP eS eE e₁ e₃)
local notation "ι" => incl p E eP eS eE e₁ e₃
local notation "a" => realizedEnd (f₁ p E eP eS eE e₁ e₃)

variable {C D : GammaSpace.{1}}
  (j : GradedGamma.E (base p E eP eS eE e₁ e₃) ⟶ C)
  (e : SSet.Edge (X := mapC (GradedGamma.E (base p E eP eS eE e₁ e₃)) C)
    (gammaMapVertex j) (gammaMapVertex (GradedHom.f (adams p E eP eS eE e₁ e₃) ≫ j)))

local notation "h₀" => gammaEdge_endpoint e false
local notation "h₁" => gammaEdge_endpoint e true
local notation "vC" => (realizedSpectrumMap (GammaSpace.nablaMap j)).comp (SSet.toTop.map ι).hom

/-- Restriction of the entire enriched edge through the original rank-one inclusion. -/
def segalRankOneEdgeHomotopy : (vC).Homotopy ((vC).comp a) :=
  segalRankOneHomotopy p E eP eS eE e₁ e₃ j e.edge h₀ h₁

/-- The edge determines descent from the original quotient rank-one torus. -/
theorem segalRankOneEdgeHomotopy_compare :
    (realizedSpectrumMap (segalEdgeHomotopyExtension f j e)).comp
      (compare p E eP eS eE e₁ e₃) =
      descHomotopy a vC (segalRankOneEdgeHomotopy p E eP eS eE e₁ e₃ j e) :=
  segalRankOneHomotopy_compare p E eP eS eE e₁ e₃ j e.edge h₀ h₁

variable (x : (X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))
  (c : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
    ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) x) x)
local notation "z" => RealizationPiZero.vertex (K := X₁ p E eP eS eE e₁ e₃) x

/-- The edge track followed by the original affine closing simplex, with its exact endpoint cast. -/
def segalRankOneEdgeClosing : Path (vC z) (vC z) :=
  segalRankOneHomotopyClosing p E eP eS eE e₁ e₃ j e.edge h₀ h₁ x c

/-- The actual spectral edge extension sends the original replacement trace to this full loop. -/
theorem segalRankOneEdge_replacementTrace :
    stableHomotopyGroupMap (segalEdgeHomotopyExtension f j e) 1
      (replacementTrace (B).nabla (GammaSpace.nablaMap f)
        ((inclQ p E eP eS eE e₁ e₃).app (op ⦋0⦌) x)
        (RankOneFractureTrace.closingQ p E eP eS eE e₁ e₃ x c)) =
      stableTrace C.nabla (segalRankOneEdgeClosing p E eP eS eE e₁ e₃ j e x c) := by
  have h := segalRankOneHomotopy_replacementTrace p E eP eS eE e₁ e₃ j e.edge h₀ h₁ x c
  rw [← ConcreteCategory.comp_apply, ← stableHomotopyGroupMap_comp] at h
  exact h

variable (d : C ⟶ D)
local notation "eD" => gammaHomotopyEdgePostcomp f j e d

universe u
variable [SimplyConnectedSpace (SSet.toTop.obj (X₁ p E eP eS eE e₁ e₃))]
  {M : Type u} [TopologicalSpace M] [SimplyConnectedSpace M] (b : C(M, M))
  (i : C(M, SSet.toTop.obj (X₁ p E eP eS eE e₁ e₃)))
  (hi : ∀ y, i (b y) = (realizedEnd (f₁ p E eP eS eE e₁ e₃)) (i y))
  (y : M) (hxy : i y = RealizationPiZero.vertex (K := X₁ p E eP eS eE e₁ e₃) x)

include hxy

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
