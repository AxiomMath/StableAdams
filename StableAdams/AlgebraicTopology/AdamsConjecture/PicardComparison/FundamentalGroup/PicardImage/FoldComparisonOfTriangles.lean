module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.PicardImage.FoldComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.PairGammaCylinder
import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.RectangleFaces
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.PicardGammaSpace StableAdams.PicardFundamentalGroup StableAdams.PicardCoreUnitCoordinate
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree StableAdams.PLocalStableAdamsConjecture.GammaBinary
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.RankOneFiberDegree
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime] (J : Vec 1)
  (g : GK (rankOneFactors (singularLocalTwoSphere p) J))
  (h : MayOperatorBarGrothLaws (singularLocalTwoSphere p))

private abbrev B (p : ℕ) [Fact p.Prime] := PicardGamma.gamma (picardCoreProjection p)
private abbrev Qp (p : ℕ) := (WCW (WJp p)).Q
private abbrev fi (p : ℕ) [Fact p.Prime] := gammaFibreInclude (picardCoreProjection p) 1

variable (D U V : CofSp)
  (evU : (Qp p).obj (U ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
  (evV : (Qp p).obj (V ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
  (a b : U ⟶ V) (ha : WCW (WJp p) a) (hb : WCW (WJp p) b)

private abbrev pm (f : FinPt.of 2 ⟶ FinPt.of 1) := nativePairGammaTgt p D U V evU evV f
private abbrev second := FinPt.proj 2 1
private abbrev fold := FinPt.fold 2
private abbrev f₀ := (nativePairCoreEdge p D a ha).map (pm p D U V evU evV second)
private abbrev f₁ := (nativePairCoreEdge p D b hb).map (pm p D U V evU evV second)

theorem originalMayF4RightTrace_eq_fold_of_retainedFaces
    (T₀ S₀ T₁ S₁ : (rightF4Fibre p) _⦋2⦌)
    (he₀ : (rightF4Fibre p).δ 2 T₀ = (rightF4InitialEdge p J g h).edge)
    (he₁ : (rightF4Fibre p).δ 2 T₁ = (rightF4TerminalEdge p J g h).edge)
    (hf₀ : (rightF4Fibre p).δ 0 S₀ = (f₀ p D U V evU evV a ha).edge)
    (hf₁ : (rightF4Fibre p).δ 0 S₁ = (f₁ p D U V evU evV b hb).edge)
    (diag₀ : (rightF4Fibre p).δ 1 T₀ = (rightF4Fibre p).δ 1 S₀)
    (diag₁ : (rightF4Fibre p).δ 1 T₁ = (rightF4Fibre p).δ 1 S₁)
    (source : (rightF4Fibre p).δ 2 S₀ = (rightF4Fibre p).δ 2 S₁)
    (target : (rightF4Fibre p).δ 0 T₀ = (rightF4Fibre p).δ 0 T₁) :
    gammaCutTrace (B p) (originalMayF4RightInitial p J g h) (originalMayF4RightTerminal p J g h) =
      gammaCutTrace (B p)
        ((nativePairCoreEdge p D a ha).map (pm p D U V evU evV fold ≫ fi p))
        ((nativePairCoreEdge p D b hb).map (pm p D U V evU evV fold ≫ fi p)) := by
  obtain ⟨r, s, d₀, d₁, ⟨l₀⟩, ⟨r₀⟩, ⟨l₁⟩, ⟨r₁⟩⟩ :=
    markedCompStruct_of_rectangleFaces (rightF4InitialEdge p J g h) (rightF4TerminalEdge p J g h)
      (f₀ p D U V evU evV a ha) (f₁ p D U V evU evV b hb)
      T₀ S₀ T₁ S₁ he₀ hf₀ he₁ hf₁ diag₀ diag₁ source target
  exact originalMayF4RightTrace_eq_fold p J g h D U V evU evV a b ha hb
    (r.map (fi p)) (s.map (fi p)) (d₀.map (fi p)) (d₁.map (fi p))
    (l₀.map (fi p)) (r₀.map (fi p)) (l₁.map (fi p)) (r₁.map (fi p))

end StableAdams.EvenPicardSpectrum.MayRectification
