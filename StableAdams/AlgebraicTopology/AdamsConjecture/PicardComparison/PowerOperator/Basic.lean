module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Smash.Defs
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.SingularFamily
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

def ignoreFamilyParameter (L : SSet.{0}) (A : PtSSet.{0}) :
    smash (plus.obj L) A ⟶ A where
  app U := PointedSmash.lift (fun t x ↦ t.elim (A.obj U).point (fun _ ↦ x))
    (fun _ ↦ rfl) (fun t ↦ by cases t <;> rfl)
  naturality U V θ := PointedSmash.hom_ext fun t x ↦ by
    cases t
    · exact ((A.map θ).map_point).symm
    · rfl

variable (X : PtSSet.{u})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

def maySingularPowerFamily {q n : ℕ} (g : C(simplexParameter q, SM X n)) :
    smash (plus.obj (Δ[q] : SSet.{0})) (maySingularPower (smallPointed X) n) ⟶
      maySingularPower (smallPointed X) n := by
  cases n with
  | zero => exact ignoreFamilyParameter Δ[q] ptS0
  | succ n => exact singularEvalLabel X g

/-- The ordinary cofibrant arrow before the transport from the original finite-pointed fiber. -/
def maySingularPowerOperator {q : ℕ} (is : List ℕ) (g : C(simplexParameter q, SM X is.sum)) :
    orderedSpectrum ((is.map (maySingularPower (smallPointed X))).map (ptCotensor (Δ[q] : SSet.{0}))) ⟶
      asCofSpectrum (ptCotensor (Δ[q] : SSet.{0}) (maySingularPower (smallPointed X) is.sum)) :=
  cofibrantOrderedAction
    (smashMap (𝟙 _) (maySingularPowerFold (smallPointed X) is) ≫ maySingularPowerFamily X g)

end StableAdams.EvenPicardSpectrum.MayRectification
