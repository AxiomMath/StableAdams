module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.Zigzag.InversePairLabel
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Smash.Defs
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.Zigzag.RectifiedTotal
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.SingularFamily
public import StableAdams.AlgebraicTopology.SimplicialSet.CategoryOfSimplices.FirstVertexMap
import StableAdams.AlgebraicTopology.SimplicialSet.CategoryOfSimplices.FirstVertexMapOnChains
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

def powerSlotSpectrum (q : ℕ) : ℕ → CofSp :=
  Nat.rec (𝟙_ CofSp)
    (fun n _ ↦ asCofSpectrum (ptCotensor (Δ[q] : SSet.{0}) (PtTop.sing (commonRealPointed X n))))

abbrev mayOperatorBar := OpRec.TB (rectifiedTotalDiagram (inversePairLabelMay X))

def mayOperatorBarFirstVertex {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌) :
    OpRec.El (OpRec.ofFunctor (rectifiedTotalDiagram (inversePairLabelMay X))) q :=
  s.obj (0 : Fin (q + 1))

abbrev mayOperatorBarFirstTag {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌) : CoCart.FinS.{1} :=
  (mayOperatorBarFirstVertex X s).1

def mayOperatorBarGrade {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌) :
    StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec (ULift.down (mayOperatorBarFirstTag X s)).n :=
  (mayGradedE (selfEqDiscreteFixedSmash X)).grade
    (ULift.down (mayOperatorBarFirstTag X s)).n (op ⦋q⦌) (mayOperatorBarFirstVertex X s).2

def mayOperatorBarTuple {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌) :
    SObj CofSp (ULift.down (mayOperatorBarFirstTag X s)).n :=
  ⟨_, Fin.succ, fun i ↦ powerSlotSpectrum X q ((mayOperatorBarGrade X s).1 i.succ)⟩

abbrev mayOperatorBarTag : mayOperatorBar X ⟶ CoCart.NFin.{1} :=
  operatorBarProjection (inversePairLabelMay X)

def mayOperatorBarSimplex {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌) :
    simplexCategoryOf (mayOperatorBar X) :=
  ULiftHom.objUp ((mayOperatorBar X).elementsMk (op ⦋q⦌) s)

omit [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)] in
theorem mayOperatorBarTag_at_first {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌) :
    (firstTag (mayOperatorBarTag X)).obj (mayOperatorBarSimplex X s) =
      mayOperatorBarFirstTag X s := by
  let c := ComposableArrows.mk₀ (mayOperatorBarSimplex X s)
  have h := congrArg (fun f : ComposableArrows CoCart.FinS.{1} 0 ↦ f.obj 0)
    (firstTag_onChain (mayOperatorBarTag X) c)
  change _ = ((mayOperatorBarTag X).app (op ⦋q⦌) s).obj
    ((firstIndices c).toOrderHom 0) at h
  rw [firstIndices_zero] at h
  exact h

end StableAdams.EvenPicardSpectrum.MayRectification
