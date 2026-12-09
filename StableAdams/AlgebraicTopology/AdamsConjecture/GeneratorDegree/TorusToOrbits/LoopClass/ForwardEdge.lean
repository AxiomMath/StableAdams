module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.CoconeHomotopyAlong
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ClosingPath
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.EdgeHomotopy
import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.CylinderNaturality
import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.EdgePrecomposition
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The forward target edge on the original rank-one source

The restricted edge track is the actual target track at the forward included
point. The full original affine closing path is retained with its endpoint casts.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.MappingTorusLoopClass StableAdams.SuspensionSpectrumHomEquiv StableAdams.SectionedFibrationClassification.BFGamma StableAdams.SequentialMappingCone.SequentialCone
open StableAdams.FreeSequentialSpectra StableAdams.SequentialMappingCone.OrderedStableSuspension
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
local notation "Xr" => X₁ p E eP eS eE e₁ e₃
local notation "a" => realizedEnd (f₁ p E eP eS eE e₁ e₃)
variable {C D : GammaSpace.{1}} (g : D ⟶ D)
  (h : GradedGamma.E (base p E eP eS eE e₁ e₃) ⟶ D)
  (hh : GradedHom.f (adams p E eP eS eE e₁ e₃) ≫ h = h ≫ g)
  (k : D ⟶ C)
  (e : SSet.Edge (X := mapC D C) (gammaMapVertex k) (gammaMapVertex (g ≫ k)))
local notation "ih" => (realizedSpectrumMap (GammaSpace.nablaMap h)).comp (SSet.toTop.map ι).hom
local notation "kr" => realizedSpectrumMap (GammaSpace.nablaMap k)
local notation "eB" => gammaHomotopyEdgePrecomp f g h hh k e

include hh in
/-- The original rank-one inclusion followed by the actual forward Γ map is equivariant. -/
theorem segalRankOneForwardInclusion_equivariant :
    f₁ p E eP eS eE e₁ e₃ ≫ (ι ≫ toSSet.map ((GammaSpace.nablaMap h).f 0)) =
      (ι ≫ toSSet.map ((GammaSpace.nablaMap h).f 0)) ≫
        toSSet.map ((GammaSpace.nablaMap g).f 0) := by
  have hm := congrArg (fun m => toSSet.map (m.f 0)) (nabla_parallelMap h h hh)
  change toSSet.map ((GammaSpace.nablaMap f).f 0 ≫ (GammaSpace.nablaMap h).f 0) =
    toSSet.map ((GammaSpace.nablaMap h).f 0 ≫ (GammaSpace.nablaMap g).f 0) at hm
  rw [Functor.map_comp, Functor.map_comp] at hm
  rw [← Category.assoc, incl_adams p E eP eS eE e₁ e₃, Category.assoc,
    hm, ← Category.assoc]

local notation "hg" => realized_intertwines (GammaSpace.nablaMap g)
  (ι ≫ toSSet.map ((GammaSpace.nablaMap h).f 0))
  (segalRankOneForwardInclusion_equivariant p E eP eS eE e₁ e₃ g h hh)

/-- The actual target edge pulled back along the literal forward inclusion of the original source. -/
def segalRankOneForwardTargetHomotopy : ((kr).comp ih).Homotopy (((kr).comp ih).comp a) :=
  homotopyAlong a (realizedEnd (toSSet.map ((GammaSpace.nablaMap g).f 0))) ih
    (by
      intro x
      have hx := hg x
      rw [Functor.map_comp] at hx
      exact hx)
    kr (segalEdgeRealizedHomotopy g k e)

variable (x : (X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))
  (c : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
    ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) x) x)
local notation "z" => RealizationPiZero.vertex (K := Xr) x
local notation "closing" => (RankOneFractureClose.closingPath p E eP eS eE e₁ e₃ x c).cast
  (vertex_naturality (f₁ p E eP eS eE e₁ e₃) x).symm rfl

/-- The target-edge track followed by the full original affine path at the forward included source. -/
def segalRankOneForwardTargetClosing : Path (kr (ih z)) (kr (ih z)) :=
  homotopyClosingLoop a ((kr).comp ih)
    (segalRankOneForwardTargetHomotopy p E eP eS eE e₁ e₃ g h hh k e) z closing

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
