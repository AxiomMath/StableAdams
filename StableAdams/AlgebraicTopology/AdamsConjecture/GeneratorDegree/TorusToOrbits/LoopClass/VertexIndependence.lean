module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.Loop
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.PathConjugation
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ClosingPath
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.LoopClass.VertexTransport
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.HomotopyInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Vertex independence of the original positive Adams trace

The actual connectivity ladder and jointly continuous conjugation square remove
the vertex-path conjugation without changing affine closures or spectral models.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ArithmeticFractureSquare.PointNerve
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
variable
  (eS₁ eS₃ : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (v : 𝟙_ SSet.{1} ⟶ etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))
  (eH₁ eH eH₃ : Vtx (tgtF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eL₁ eL eL₃ : Vtx (liftF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eR₁ eR eR₃ : Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (e0 : Vtx (diagF (𝟭 SSet.{0}))) (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
  (hz : ZWeak (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (hαS : AlphaWeak p _ goodFactors_SN) (hαE : AlphaWeak p _ goodFactors_EN)
  (hαG : AlphaWeak p _ goodFactors_DGL) (hpq : p ≠ q)
  (hzR : RigSObj.IsEquiv (rigZ (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eR₁ eR))
  (eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (hzT : ZWeak (singularAnalyticRealization (𝟭 SSet.{0})))
include eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT

variable (x y : (X₁ p E eP eS eE e₁ e₃).obj (op ⦋0⦌))
  (cx : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
    ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) x) x)
  (cy : SSet.Edge (X := X₁ p E eP eS eE e₁ e₃)
    ((f₁ p E eP eS eE e₁ e₃).app (op ⦋0⦌) y) y)
local notation "Xr" => X₁ p E eP eS eE e₁ e₃
local notation "fX" => f₁ p E eP eS eE e₁ e₃
local notation "a₀" => realizedEnd fX
local notation "zx" => RealizationPiZero.vertex (K := Xr) x
local notation "zy" => RealizationPiZero.vertex (K := Xr) y
variable (w : Path (RealizationPiZero.vertex (K := X₁ p E eP eS eE e₁ e₃) x)
  (RealizationPiZero.vertex (K := X₁ p E eP eS eE e₁ e₃) y))
local notation "P" => w.map (ClosedMappingTorus.vertex a₀).continuous
local notation "lx" => loop p E eP eS eE e₁ e₃ x cx
local notation "ly" => loop p E eP eS eE e₁ e₃ y cy
include w in
/-- Any actual forward map into a spectrum gives equal traces along the specified vertex path. -/
theorem segalRankOneMapped_vertex_trace (S : Spectrum.{1})
    (g : C(Torus a₀, |toSSet.obj (S.E 0)|)) :
    stableTrace S ((ly).map g.continuous) = stableTrace S ((lx).map g.continuous) := by
  exact (StableTracePathHomotopy.stableTrace_homotopy S
    (segalRankOneVertexTransportMapHomotopy p E eP eS eE e₁ e₃
      eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
      hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT x y cx cy w g)).trans
    (PathConjugationSquare.stableTrace_conjugation S ((P).map g.continuous)
      ((lx).map g.continuous))

/-- The full original ladder supplies the vertex path, so no path or homotopy is assumed. -/
theorem segalRankOneMapped_vertex_independent (S : Spectrum.{1})
    (g : C(Torus a₀, |toSSet.obj (S.E 0)|)) :
    stableTrace S ((ly).map g.continuous) = stableTrace S ((lx).map g.continuous) := by
  let _ := RankOneFractureClose.rankOne_simplyConnected p E eP eS eE e₁ e₃
    eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
    hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT
  obtain ⟨w⟩ := PathConnectedSpace.joined zx zy
  exact segalRankOneMapped_vertex_trace p E eP eS eE e₁ e₃
    eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
    hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT x y cx cy w S g

variable {A M N D : GammaSpace.{1}} (F : A ⟶ A)
  (h : GradedGamma.E (base p E eP eS eE e₁ e₃) ⟶ A)
  (hh : GradedHom.f (adams p E eP eS eE e₁ e₃) ≫ h = h ≫ F)
  {u₀ u₁ : A ⟶ M} {v₀ v₁ : M ⟶ N} {w₀ w₁ : N ⟶ D}
  (e : SSet.Edge (X := mapC A M) (gammaMapVertex u₀) (gammaMapVertex u₁))
  (d : SSet.Edge (X := mapC M N) (gammaMapVertex v₀) (gammaMapVertex v₁))
  (k : SSet.Edge (X := mapC N D) (gammaMapVertex w₀) (gammaMapVertex w₁))
  (hf : u₁ ≫ v₁ ≫ w₁ = F ≫ (u₀ ≫ v₀ ≫ w₀))
include hh hf

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
