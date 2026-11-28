module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.InvariantExtension
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.EquivariantMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.GradingFiber
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.LoopClass.ForwardEdge
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Forward target-edge descent on the original rank-one torus

The literal quotient map retains the entire interval and the original affine
closing path under the actual forward included-source map.
-/

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial Topology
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
variable {D : GammaSpace.{1}} (g : D ⟶ D)
  (h : GradedGamma.E (base p E eP eS eE e₁ e₃) ⟶ D)
  (hh : GradedHom.f (adams p E eP eS eE e₁ e₃) ≫ h = h ≫ g)
local notation "ih" => (realizedSpectrumMap (GammaSpace.nablaMap h)).comp (SSet.toTop.map ι).hom
local notation "ag" => realizedEnd (toSSet.map ((GammaSpace.nablaMap g).f 0))

include hh in
/-- Realized equivariance of the literal forward inclusion of the original rank-one source. -/
theorem segalRankOneForward_realizedEquivariant (x : SSet.toTop.obj Xr) :
    ih (a x) = ag (ih x) := by
  have hx := realized_intertwines (GammaSpace.nablaMap g)
    (ι ≫ toSSet.map ((GammaSpace.nablaMap h).f 0))
    (segalRankOneForwardInclusion_equivariant p E eP eS eE e₁ e₃ g h hh) x
  rw [Functor.map_comp] at hx
  exact hx

/-- The actual quotient torus map induced by the forward included-source map. -/
def segalRankOneForwardTorus : C(Torus a, Torus ag) :=
  ClosedMappingTorus.map a ag ih
    (segalRankOneForward_realizedEquivariant p E eP eS eE e₁ e₃ g h hh)

/-- The torus map has the actual forward included-source value on the vertex space. -/
theorem segalRankOneForwardTorus_vertex (x : SSet.toTop.obj Xr) :
    segalRankOneForwardTorus p E eP eS eE e₁ e₃ g h hh (ClosedMappingTorus.vertex a x) =
      ClosedMappingTorus.vertex ag (ih x) := rfl

/-- The torus map preserves every actual interval coordinate. -/
theorem segalRankOneForwardTorus_cylinder (t : unitInterval) (x : SSet.toTop.obj Xr) :
    segalRankOneForwardTorus p E eP eS eE e₁ e₃ g h hh (cylinder a (t, x)) =
      cylinder ag (t, ih x) := rfl

variable {C : GammaSpace.{1}} (k : D ⟶ C)
  (e : SSet.Edge (X := mapC D C) (gammaMapVertex k) (gammaMapVertex (g ≫ k)))

variable (x : (X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))
  (c : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
    ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) x) x)
local notation "z" => RealizationPiZero.vertex (K := Xr) x

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
