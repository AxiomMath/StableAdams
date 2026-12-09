module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.Loop
public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.OmegaReplacement
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Boundary.Naturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fundamental-group map of the rank-one torus comparison
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.MappingTorusLoopClass StableAdams.SuspensionSpectrumHomEquiv StableAdams.HomotopyCoequalizerBoundary
open scoped Topology.Homotopy

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

open RankOneFractureZero ClosedMappingTorus SequentialTrace

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))

local notation "Xr" => X₁ p E eP eS eE e₁ e₃
local notation "a" => realizedEnd (f₁ p E eP eS eE e₁ e₃)
local notation "G" => base p E eP eS eE e₁ e₃
local notation "R" => GammaSpace.nabla (GradedGamma.E G)
local notation "ψ" => GammaSpace.nablaMap (GradedHom.f (adams p E eP eS eE e₁ e₃))
local notation "Cyl" => StableAdams.FreeSequentialSpectra.parallelCylinder (𝟙 R) ψ
local notation "j" => incl p E eP eS eE e₁ e₃
local notation "k" => compare p E eP eS eE e₁ e₃

variable (x : (X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))
variable (c : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
  ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) x) x)

local notation "z" => RealizationPiZero.vertex (K := Xr) x
local notation "v" => ClosedMappingTorus.vertex a z

/-- The literal torus comparison followed by the realized level-zero replacement unit. -/
def compareQ : C(Torus a, SSet.toTop.obj (toSSet.obj ((Cyl).qSpectrum.E 0))) :=
  (realMap (Cyl).qUnitHom 0).f.comp k

/-- The fundamental-group map of `compareQ` computed in the unreplaced stable group. -/
def compareStableHom : FundamentalGroup (Torus a) v →* Multiplicative ((Cyl).stableHomotopyGroup 1) :=
  (replacementTraceEquiv Cyl (k v)).toMonoidHom.comp
    (FundamentalGroup.map (compareQ p E eP eS eE e₁ e₃) v)

/-- After the actual replacement unit, the comparison still computes the same ordered trace. -/
theorem compareStableHom_loop (l : Path v v) :
    compareStableHom p E eP eS eE e₁ e₃ x (FundamentalGroup.fromPath ⟦l⟧) =
      Multiplicative.ofAdd (stableTrace Cyl (l.map (k).continuous)) := by
  change replacementTraceEquiv Cyl (k v) (FundamentalGroup.fromPath
    ⟦l.map (compareQ p E eP eS eE e₁ e₃).continuous⟧) = _
  rw [← replacementTraceEquiv_map_loop Cyl (l.map (k).continuous)]
  apply congrArg (replacementTraceEquiv Cyl (k v))
  apply congrArg FundamentalGroup.fromPath
  apply congrArg Quotient.mk''
  exact Path.ext (funext fun _ => rfl)

/-- The positive spectral boundary of the actual π₁ image is the included vertex class. -/
theorem compareStableHom_boundary :
    positiveBoundary R ψ (Multiplicative.toAdd
      (compareStableHom p E eP eS eE e₁ e₃ x (FundamentalGroup.fromPath
        ⟦RankOneFractureMappingTorus.loop p E eP eS eE e₁ e₃ x c⟧))) =
      vertexStable R ((j).app (op ⦋0⦌) x) := by
  rw [compareStableHom_loop]
  change (StableAdams.SequentialMappingCone.OrderedStableSuspension.Positive.sIso R 1).inv
    (stableHomotopyGroupMap (StableAdams.FreeSequentialSpectra.collapse (𝟙 R) ψ) 1 (stableTrace Cyl
      ((RankOneFractureMappingTorus.loop p E eP eS eE e₁ e₃ x c).map (k).continuous))) = _
  rw [stableTrace_boundary]
  let s := StableAdams.SequentialMappingCone.OrderedStableSuspension.Positive.sIso R 1
  exact ConcreteCategory.congr_hom s.hom_inv_id (vertexStable R ((j).app (op ⦋0⦌) x))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
