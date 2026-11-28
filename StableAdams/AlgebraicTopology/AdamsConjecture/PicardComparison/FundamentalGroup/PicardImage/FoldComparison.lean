module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.PicardImage.FiberEdges
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.PairCore
public import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.StableClass
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.PairGammaCylinder
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.FoldLoopClass
public import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.StableClassRectangle
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.PicardImage.RectifiedEdgeImage
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.PicardCoreFactorization
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.PicardGammaSpace StableAdams.PicardFundamentalGroup StableAdams.PicardCoreUnitCoordinate
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree StableAdams.PLocalStableAdamsConjecture.GammaBinary
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.RankOneFiberDegree
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev B (p : ℕ) [Fact p.Prime] := PicardGamma.gamma (picardCoreProjection p)
private abbrev K (p : ℕ) [Fact p.Prime] := PtSSet.toSSet.obj ((B p).obj.obj (FinPt.of 1))
private abbrev fi (p : ℕ) [Fact p.Prime] := gammaFibreInclude (picardCoreProjection p) 1
private abbrev Qp (p : ℕ) := (WCW (WJp p)).Q

section Actual

variable (p : ℕ) [Fact p.Prime] (J : Vec 1)
  (g : GK (rankOneFactors (singularLocalTwoSphere p) J))
  (h : MayOperatorBarGrothLaws (singularLocalTwoSphere p))

private abbrev e₀ := (rightF4InitialEdge p J g h).map (fi p)
private abbrev e₁ := (rightF4TerminalEdge p J g h).map (fi p)
private abbrev mayRight := PtSSet.toSSet.map ((sphereMayOperatorBarToPicard p h).hom.app (FinPt.of 1))
private abbrev initialSimplex := (mayRight p h).app (op ⦋1⦌)
  (mayF4RectifiedInitialEdge (singularLocalTwoSphere p) J g)
private abbrev terminalSimplex := (mayRight p h).app (op ⦋1⦌)
  (mayF4RectifiedEdge (singularLocalTwoSphere p) J g)

private theorem initial_read : initialSimplex p J g h = (e₀ p J g h).edge :=
  originalMayRightLeg_initial p J g h

private theorem terminal_read : terminalSimplex p J g h = (e₁ p J g h).edge :=
  originalMayRightLeg_terminal p J g h

def originalMayF4RightInitial :
    (K p).Edge ((fi p).app _ (rightF4Source p J g h)) ((fi p).app _ (rightF4Target p J g h)) :=
  SSet.Edge.mk (initialSimplex p J g h)
    ((congrArg ((K p).δ 1) (initial_read p J g h)).trans (e₀ p J g h).src_eq)
    ((congrArg ((K p).δ 0) (initial_read p J g h)).trans (e₀ p J g h).tgt_eq)

def originalMayF4RightTerminal :
    (K p).Edge ((fi p).app _ (rightF4Source p J g h)) ((fi p).app _ (rightF4Target p J g h)) :=
  SSet.Edge.mk (terminalSimplex p J g h)
    ((congrArg ((K p).δ 1) (terminal_read p J g h)).trans (e₁ p J g h).src_eq)
    ((congrArg ((K p).δ 0) (terminal_read p J g h)).trans (e₁ p J g h).tgt_eq)

theorem originalMayF4RightInitial_read : originalMayF4RightInitial p J g h = e₀ p J g h :=
  SSet.Edge.ext (initial_read p J g h)

theorem originalMayF4RightTerminal_read : originalMayF4RightTerminal p J g h = e₁ p J g h :=
  SSet.Edge.ext (terminal_read p J g h)

section Pair

variable (D U V : CofSp)
  (evU : (Qp p).obj (U ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
  (evV : (Qp p).obj (V ⊗ D) ≅ (Qp p).obj (𝟙_ CofSp))
  (a b : U ⟶ V) (ha : WCW (WJp p) a) (hb : WCW (WJp p) b)

private abbrev mp (f : FinPt.of 2 ⟶ FinPt.of 1) := nativePairGammaTgt p D U V evU evV f ≫ fi p
private abbrev f₀ (f : FinPt.of 2 ⟶ FinPt.of 1) := (nativePairCoreEdge p D a ha).map (mp p D U V evU evV f)
private abbrev f₁ (f : FinPt.of 2 ⟶ FinPt.of 1) := (nativePairCoreEdge p D b hb).map (mp p D U V evU evV f)
private abbrev second := FinPt.proj 2 1
private abbrev fold := FinPt.fold 2
private abbrev u := (fi p).app _ (rightF4Source p J g h)
private abbrev v := (fi p).app _ (rightF4Target p J g h)
private abbrev u' := (mp p D U V evU evV second).app _ (nativePairCoreSrc p D U V)
private abbrev v' := (mp p D U V evU evV second).app _ (nativePairCoreTgt p D U V)

theorem originalMayF4RightTrace_eq_fold
    (r : (K p).Edge (u p J g h) (u' p D U V evU evV))
    (s : (K p).Edge (v p J g h) (v' p D U V evU evV))
    (d₀ d₁ : (K p).Edge (u p J g h) (v' p D U V evU evV))
    (l₀ : SSet.Edge.CompStruct (e₀ p J g h) s d₀)
    (r₀ : SSet.Edge.CompStruct r (f₀ p D U V evU evV a ha second) d₀)
    (l₁ : SSet.Edge.CompStruct (e₁ p J g h) s d₁)
    (r₁ : SSet.Edge.CompStruct r (f₁ p D U V evU evV b hb second) d₁) :
    gammaCutTrace (B p) (originalMayF4RightInitial p J g h) (originalMayF4RightTerminal p J g h) =
      gammaCutTrace (B p) (f₀ p D U V evU evV a ha fold) (f₁ p D U V evU evV b hb fold) := by
  rw [originalMayF4RightInitial_read, originalMayF4RightTerminal_read]
  exact (gammaCutTrace_normalizedRectangles (B p) (e₀ p J g h) (e₁ p J g h)
    (f₀ p D U V evU evV a ha second) (f₁ p D U V evU evV b hb second) r s d₀ d₁ l₀ r₀ l₁ r₁).trans
    (nativePairTrace_fold_eq_second p D U V evU evV a b ha hb).symm

end Pair
end Actual

end StableAdams.EvenPicardSpectrum.MayRectification
