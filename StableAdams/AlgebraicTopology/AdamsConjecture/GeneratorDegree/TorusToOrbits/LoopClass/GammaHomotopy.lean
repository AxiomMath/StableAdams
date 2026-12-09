module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.SpectrumHomotopyExtension
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.CoconeHomotopyAlong
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ClosingPath
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.Loop
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Nonconstant Segal images of the original rank-one closing simplex

The actual Adams map and rank-one inclusion feed the full supplied Γ homotopy.
The original closing simplex, endpoint casts and directed winding are preserved.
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
local notation "R" => GammaSpace.nabla B
local notation "ψ" => GammaSpace.nablaMap f
local notation "a" => realizedEnd (f₁ p E eP eS eE e₁ e₃)
local notation "Xr" => X₁ p E eP eS eE e₁ e₃
local notation "ι" => incl p E eP eS eE e₁ e₃

variable {C : GammaSpace.{1}}
  (j : GradedGamma.E (base p E eP eS eE e₁ e₃) ⟶ C)
  (H : tensObj (GradedGamma.E (base p E eP eS eE e₁ e₃)) interval ⟶ C)
  (h₀ : gammaEndpoint (GradedGamma.E (base p E eP eS eE e₁ e₃)) 0 ≫ H = j)
  (h₁ : gammaEndpoint (GradedGamma.E (base p E eP eS eE e₁ e₃)) 1 ≫ H =
    GradedHom.f (adams p E eP eS eE e₁ e₃) ≫ j)

local notation "e" => segalHomotopyExtension f j H h₀ h₁
local notation "hb" => segalHomotopyExtension_base f j H h₀ h₁
local notation "vmap" => (realizedSpectrumMap (GammaSpace.nablaMap j)).comp (SSet.toTop.map ι).hom

/-- The full Segal homotopy restricted through the original rank-one fibre inclusion. -/
def segalRankOneHomotopy : (vmap).Homotopy ((vmap).comp a) :=
  spectrumCoconeHomotopyAlong ψ (GammaSpace.nablaMap j) e hb
    (f₁ p E eP eS eE e₁ e₃) ι (incl_adams p E eP eS eE e₁ e₃)

/-- Descent on the original rank-one torus retains its base and entire supplied homotopy. -/
theorem segalRankOneHomotopy_compare :
    (realizedSpectrumMap e).comp (compare p E eP eS eE e₁ e₃) =
      descHomotopy a vmap (segalRankOneHomotopy p E eP eS eE e₁ e₃ j H h₀ h₁) :=
  spectrumCocone_compareAlong ψ (GammaSpace.nablaMap j) e hb
    (f₁ p E eP eS eE e₁ e₃) ι (incl_adams p E eP eS eE e₁ e₃)

variable (x : (X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))
  (c : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
    ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) x) x)
local notation "z" => RealizationPiZero.vertex (K := Xr) x

/-- The exact nonconstant track followed by the affine realization of the original closing simplex. -/
def segalRankOneHomotopyClosing : Path (vmap z) (vmap z) :=
  homotopyClosingLoop a vmap (segalRankOneHomotopy p E eP eS eE e₁ e₃ j H h₀ h₁) z
    ((RankOneFractureClose.closingPath p E eP eS eE e₁ e₃ x c).cast
      (vertex_naturality (f₁ p E eP eS eE e₁ e₃) x).symm rfl)

/-- The original replacement trace has the full nonconstant rank-one homotopy image. -/
theorem segalRankOneHomotopy_replacementTrace :
    stableHomotopyGroupMap (GammaSpace.nablaMap
        (gammaHomotopyExtension (𝟙 B) f j H (h₀.trans (Category.id_comp j).symm) h₁)) 1
      (stableHomotopyGroupMap (comparison (𝟙 B) f) 1
        (replacementTrace R ψ ((inclQ p E eP eS eE e₁ e₃).app (op ⦋0⦌) x)
          (RankOneFractureTrace.closingQ p E eP eS eE e₁ e₃ x c))) =
      stableTrace C.nabla (segalRankOneHomotopyClosing p E eP eS eE e₁ e₃ j H h₀ h₁ x c) := by
  rw [← ConcreteCategory.comp_apply, ← stableHomotopyGroupMap_comp,
    ← stableTrace_eq_replacementTrace p E eP eS eE e₁ e₃ x c]
  exact spectrumCocone_stableTraceAlong ψ (GammaSpace.nablaMap j) e hb
    (f₁ p E eP eS eE e₁ e₃) ι (incl_adams p E eP eS eE e₁ e₃) z _

universe u
variable [SimplyConnectedSpace (SSet.toTop.obj (X₁ p E eP eS eE e₁ e₃))]
  {M : Type u} [TopologicalSpace M] [SimplyConnectedSpace M] (b : C(M, M))
  (i : C(M, SSet.toTop.obj (X₁ p E eP eS eE e₁ e₃)))
  (hi : ∀ y, i (b y) = (realizedEnd (f₁ p E eP eS eE e₁ e₃)) (i y))
  (y : M) (hxy : i y = RealizationPiZero.vertex (K := X₁ p E eP eS eE e₁ e₃) x)

include hxy

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
