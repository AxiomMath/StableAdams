module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.LoopClass.EnrichedEdge
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.UniversalEdge
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The original rank-one loop in the universal Γ cylinder

The Γ pushout supplies the full interval edge. The forward Segal comparison maps
the original closed loop to its track followed by the original affine closing path.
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
local notation "j" => gammaBase (𝟙 B) f
local notation "e" => gammaEndomorphismEdge f
local notation "v" => (realizedSpectrumMap (GammaSpace.nablaMap j)).comp (SSet.toTop.map ι).hom

/-- The actual forward comparison agrees with descent of the entire universal rank-one edge. -/
theorem segalRankOneUniversalCompare :
    (realizedSpectrumMap (endomorphismComparison f)).comp
      (compare p E eP eS eE e₁ e₃) =
      descHomotopy a v (segalRankOneEdgeHomotopy p E eP eS eE e₁ e₃ j e) := by
  have h := segalRankOneEdgeHomotopy_compare p E eP eS eE e₁ e₃ j e
  rw [segalUniversalEdgeExtension] at h
  exact h

/-- The image vertex is the original included vertex followed by the Γ base leg. -/
theorem segalRankOneUniversalCompare_vertex
    (x : SSet.toTop.obj (X₁ p E eP eS eE e₁ e₃)) :
    realizedSpectrumMap (endomorphismComparison f)
      (compare p E eP eS eE e₁ e₃ (ClosedMappingTorus.vertex a x)) = v x :=
  ContinuousMap.congr_fun (segalRankOneUniversalCompare p E eP eS eE e₁ e₃)
    (ClosedMappingTorus.vertex a x)

variable (x : (X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))
  (c : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
    ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) x) x)
local notation "z" => RealizationPiZero.vertex (K := X₁ p E eP eS eE e₁ e₃) x

/-- Equality of the whole original loop image, with both actual image-vertex casts. -/
theorem segalRankOneUniversalCompare_loop :
    (((loop p E eP eS eE e₁ e₃ x c).map
      (compare p E eP eS eE e₁ e₃).continuous).map
      (realizedSpectrumMap (endomorphismComparison f)).continuous).cast
        (segalRankOneUniversalCompare_vertex p E eP eS eE e₁ e₃ z).symm
        (segalRankOneUniversalCompare_vertex p E eP eS eE e₁ e₃ z).symm =
      segalRankOneEdgeClosing p E eP eS eE e₁ e₃ j e x c := by
  apply Path.ext
  funext t
  change realizedSpectrumMap (endomorphismComparison f)
    (compare p E eP eS eE e₁ e₃ (loop p E eP eS eE e₁ e₃ x c t)) = _
  have h := ContinuousMap.congr_fun (segalRankOneUniversalCompare p E eP eS eE e₁ e₃)
    (loop p E eP eS eE e₁ e₃ x c t)
  exact h.trans (congrArg (fun k => k t)
    (descHomotopy_loop a v (segalRankOneEdgeHomotopy p E eP eS eE e₁ e₃ j e) z
      ((RankOneFractureClose.closingPath p E eP eS eE e₁ e₃ x c).cast
        (vertex_naturality (f₁ p E eP eS eE e₁ e₃) x).symm rfl)))

/-- The original replacement trace has the actual universal Γ-loop image. -/
theorem segalRankOneUniversalReplacementTrace :
    stableHomotopyGroupMap (endomorphismComparison f) 1
      (replacementTrace (B).nabla (GammaSpace.nablaMap f)
        ((inclQ p E eP eS eE e₁ e₃).app (op ⦋0⦌) x)
        (RankOneFractureTrace.closingQ p E eP eS eE e₁ e₃ x c)) =
      stableTrace (gammaCylinder (𝟙 B) f).nabla
        (segalRankOneEdgeClosing p E eP eS eE e₁ e₃ j e x c) := by
  have h := segalRankOneEdge_replacementTrace p E eP eS eE e₁ e₃ j e x c
  rw [segalUniversalEdgeExtension] at h
  exact h

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
