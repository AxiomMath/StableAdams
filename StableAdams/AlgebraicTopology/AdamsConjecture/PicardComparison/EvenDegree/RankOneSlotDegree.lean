module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitCoordinate.SelfMapDescent
public import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.LevelwiseWeakEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.VertexEvaluation
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
open StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.Telescope
open StableAdams.SmashingLocalization StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison StableAdams.SectionedFibrationClassification.CBar
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

def nativeUnarySuspensionIso (p : ℕ) [Fact p.Prime] :
    obP p (asCofSpectrum (PtTop.sing (commonRealPointed (singularLocalTwoSphere p) 0))) ≅
      obP p (SA (SA (𝟙_ CofSp))) := by
  let Y := commonRealPointed (singularLocalTwoSphere p) 0
  let T := localizedSphere p
  let Z : PtTop.{0} := ⟨TopCat.of T, T.pt⟩
  let model : BasedHomotopyEquiv Y.X T Y.pt T.pt := nativeUnarySpecifiedModel p 0
  let f : PtTop.sing Y ⟶ PtTop.sing Z := PtTop.singMap ⟨model.toFun, model.map_base⟩
  let h : ContinuousMap.HomotopyEquiv Y.X T :=
    ⟨model.toFun, model.invFun, ⟨model.left.toHomotopy⟩, ⟨model.right.toHomotopy⟩⟩
  have he : SSetW.IsWeakEquivalence (toSSet.map f) :=
    StableAdams.ConnectiveComplexKTheory.isWeakEquivalence_toSSet_map (TopCat.ofHom model.toFun)
      (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence
        (StableAdams.ArithmeticFractureSquare.Serre.isCubicalWeakEquivalence_of_homotopyEquiv h))
  letI : IsIso ((obPF p).map (asCofSpectrumMap f)) :=
    obPF_inverts p _ (asCofSpectrumMap_WCW p f he)
  let e : obP p (asCofSpectrum (PtTop.sing Y)) ≅ obP p (asCofSpectrum (PtTop.sing Z)) :=
    asIso ((obPF p).map (asCofSpectrumMap f))
  exact e ≪≫ (originalEtaIso p).symm ≪≫ theta2 p

def nativeUnarySlotSuspensionIso (p : ℕ) [Fact p.Prime] (q : ℕ) :
    obP p (powerSlotSpectrum (singularLocalTwoSphere p) q 1) ≅
      obP p (SA (SA (𝟙_ CofSp))) := by
  let X := singularLocalTwoSphere p
  let Y := smallPointed X
  let v : ⦋0⦌ ⟶ ⦋q⦌ := SimplexCategory.const _ _ 0
  let f := cotensorAtVertex v (maySingularPower Y 1)
  have hIso : IsIso ((obPF p).map (asCofSpectrumMap f)) :=
    obPF_inverts p _ (asCofSpectrumMap_WCW p f (nativeCotensorAtVertex_weak Y 1 v))
  let e := @asIso _ _ _ _ ((obPF p).map (asCofSpectrumMap f)) hIso
  exact e ≪≫ nativeUnarySuspensionIso p

theorem picSetDegree_of_doubleSusp (p : ℕ) [Fact p.Prime] (A : CofSp)
    (hA : IsPicSpectrum p A) (e : obP p A ≅ obP p (SA (SA (𝟙_ CofSp)))) :
    picSetDegree p (picMk p ⟨A, hA⟩) = 2 := by
  let U := SA (𝟙_ CofSp)
  let hU := suspUnit_isInv p
  have he : picSetToHP p (picMk p ⟨A, hA⟩) =
      Quotient.mk (hpPicSetoid p) ⟨obP p (SA U), susp_isInv p U hU⟩ :=
    Quotient.sound ⟨e⟩
  change hpDeg p (picSetToHP p (picMk p ⟨A, hA⟩)) = _
  rw [he, hpDeg_susp p U hU, hpDeg_suspUnit p]
  rfl

theorem nativeUnarySlot_picSetDegree (p : ℕ) [Fact p.Prime] (q : ℕ)
    (h : IsPicSpectrum p (powerSlotSpectrum (singularLocalTwoSphere p) q 1)) :
    picSetDegree p (picMk p ⟨powerSlotSpectrum (singularLocalTwoSphere p) q 1, h⟩) = 2 :=
  picSetDegree_of_doubleSusp p _ h (nativeUnarySlotSuspensionIso p q)

end StableAdams.EvenPicardSpectrum.MayRectification
