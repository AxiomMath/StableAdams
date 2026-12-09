module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.PicardImage.FiberImage
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.LocalizedEdges
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve StableAdams.PicardGammaSpace StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.RankOneFiberDegree
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime] (J : Vec 1)
  (g : GK (rankOneFactors (singularLocalTwoSphere p) J))
  (h : MayOperatorBarGrothLaws (singularLocalTwoSphere p))

abbrev rightF4Fibre (p : ℕ) [Fact p.Prime] : SSet.{1} :=
  CommaRect.Eb (picardCoreProjection p) (CoCart.pt 1)

private abbrev ambientMap (p : ℕ) [Fact p.Prime] :=
  (CommaRect.Eb (picardCoreProjection p) (CoCart.pt 1)).ι ≫
    InvertiblePresentation.inclusion (presentation p) (monoidalPresentation p)

private theorem face_eq_of_ambient {A B T : SSet.{1}} (k : A ⟶ T) [Mono k]
    (j : B ⟶ T) (s t : A _⦋1⦌) (e e' : B _⦋1⦌)
    (hs : k.app _ s = j.app _ e) (ht : k.app _ t = j.app _ e')
    (i : Fin 2) (he : B.δ i e = B.δ i e') : A.δ i s = A.δ i t := by
  let φ := (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌).op
  apply (CategoryTheory.mono_iff_injective (k.app (op ⦋0⦌))).1 inferInstance
  exact (NatTrans.naturality_apply k φ s).trans
    ((congrArg _ hs).trans ((NatTrans.naturality_apply j φ e).symm.trans
      ((congrArg (j.app _) he).trans ((NatTrans.naturality_apply j φ e').trans
        ((congrArg _ ht.symm).trans (NatTrans.naturality_apply k φ t).symm)))))

private theorem ambientMap_mono : Mono (ambientMap p) := by
  unfold ambientMap InvertiblePresentation.inclusion
  infer_instance

set_option maxHeartbeats 1000000 in
theorem mayF4RightFibre_face_eq (i : Fin 2) :
    (rightF4Fibre p).δ i (mayF4RightFibreInitial p J g h) =
      (rightF4Fibre p).δ i (mayF4RightFibreTerminal p J g h) := by
  let _ := ambientMap_mono p
  apply face_eq_of_ambient (ambientMap p) (fiberIncl (specY (WJp p)) (CoCart.pt 1))
    _ _ (nativeF4InitialLocalizedSimplex p J g) (nativeF4TerminalLocalizedSimplex p J g)
    (mayF4InitialRightAmbient p J g h) (mayF4TerminalRightAmbient p J g h) i
  fin_cases i
  · exact nativeF4LocalizedSimplex_target_eq p J g
  · exact nativeF4LocalizedSimplex_source_eq p J g

abbrev rightF4Source := (rightF4Fibre p).δ 1 (mayF4RightFibreInitial p J g h)
abbrev rightF4Target := (rightF4Fibre p).δ 0 (mayF4RightFibreInitial p J g h)

def rightF4InitialEdge :
    (rightF4Fibre p).Edge (rightF4Source p J g h) (rightF4Target p J g h) :=
  SSet.Edge.mk (mayF4RightFibreInitial p J g h) rfl rfl

def rightF4TerminalEdge :
    (rightF4Fibre p).Edge (rightF4Source p J g h) (rightF4Target p J g h) :=
  SSet.Edge.mk (mayF4RightFibreTerminal p J g h)
    (mayF4RightFibre_face_eq p J g h 1).symm (mayF4RightFibre_face_eq p J g h 0).symm

end StableAdams.EvenPicardSpectrum.MayRectification
