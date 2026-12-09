module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.PreservesWeakEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Label.FiberRanks
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

def orderedCofibrantRestriction {L K : SSet.{0}} (α : K ⟶ L) :
    (xs : List PtSSet.{0}) →
    orderedSpectrum (xs.map (ptCotensor L)) ⟶ orderedSpectrum (xs.map (ptCotensor K)) :=
  List.rec (motive := fun xs ↦
    orderedSpectrum (xs.map (ptCotensor L)) ⟶ orderedSpectrum (xs.map (ptCotensor K)))
    (𝟙 _) (fun A _ f ↦ asCofSpectrumMap (cotensorRestriction α A) ⊗ₘ f)

variable (X : PtSSet.{u})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

def maySingularPowerOperatorOfSimplex {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (is : List ℕ) (g : C(simplexParameter q, SM X is.sum)) :
    orderedSpectrum ((is.map (maySingularPower (smallPointed X))).map (ptCotensor (Δ[q] : SSet.{0}))) ⟶
      asCofSpectrum (ptCotensor (Δ[r] : SSet.{0}) (maySingularPower (smallPointed X) is.sum)) :=
  orderedCofibrantRestriction (SSet.stdSimplex.map θ) (is.map (maySingularPower (smallPointed X))) ≫
    maySingularPowerOperator X is (g.comp ⟨_, stdSimplex.continuous_map θ.toOrderHom⟩)

variable (X₁ : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X₁).obj U)]

def mayOperatorBarFiberArrow {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (s : (mayOperatorBar X₁) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X₁ s (θ.toOrderHom 0))).n) :
    let is := mayOperatorBarFiberRanks X₁ s (θ.toOrderHom 0) j
    orderedSpectrum ((is.map (maySingularPower (smallPointed X₁))).map (ptCotensor (Δ[q] : SSet.{0}))) ⟶
      asCofSpectrum (ptCotensor (Δ[r] : SSet.{0}) (maySingularPower (smallPointed X₁) is.sum)) := by
  refine maySingularPowerOperatorOfSimplex X₁ θ _ ?_
  exact (mayOperatorBarFiberRanks_sum X₁ s (θ.toOrderHom 0) j).symm ▸
    mayOperatorBarFiberLabel X₁ s (θ.toOrderHom 0) j

end StableAdams.EvenPicardSpectrum.MayRectification
