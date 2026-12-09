module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.LocalSphere.Pi1Units
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.FundamentalGroup.LabelProduct
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Topology
open StableAdams.SectionedFibrationClassification.CBar StableAdams.LocalizedTwoSphere.PositiveBar StableAdams.EvenPicardSpectrum StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ArithmeticFractureSquare

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime] (m : ℕ)
private abbrev X := singularLocalTwoSphere p
private abbrev M := SM (X p) (m+1)
private abbrev edge (f : M p m) :=
  selfEqRankMonoidBarPiOneEquiv (X p) (m+1) (ZerothHomotopy.mk f)

/-- It suffices to compute products on the actual one-simplex labels. -/
def originalMayPositiveBarPiOneUnitsMulEquiv_of_labelProduct
    (h : ∀ f g : M p m, edge p m (f*g) = edge p m f * edge p m g) :
    HomotopyGroup (Fin 1) |singularBar (M p m) kcont_mul_seq| (positiveBasepoint (M p m) kcont_mul_seq) ≃* (PLocal.R p)ˣ where
  toEquiv := originalMayPositiveBarPiOneUnits p m
  map_mul' a b := by
    obtain ⟨c, rfl⟩ := (selfEqRankMonoidBarPiOneEquiv (X p) (m+1)).surjective a
    obtain ⟨d, rfl⟩ := (selfEqRankMonoidBarPiOneEquiv (X p) (m+1)).surjective b
    induction c using Quotient.inductionOn with
    | h f =>
      induction d using Quotient.inductionOn with
      | h g =>
        change originalMayPositiveBarPiOneUnits p m (edge p m f * edge p m g) =
          originalMayPositiveBarPiOneUnits p m (edge p m f) * originalMayPositiveBarPiOneUnits p m (edge p m g)
        rw [← h f g]
        simpa only [edge, originalMayPositiveBarPiOneUnits, Equiv.trans_apply,
          Equiv.symm_apply_apply, originalMayPositiveLabelComponentsEquiv_mk] using
            (originalMayPositiveLabelDegree p m).map_mul f g

/-- The positive finite May bar has fundamental group the p-local scalar units. -/
def originalMayPositiveBarPiOneUnitsMulEquiv :
    HomotopyGroup (Fin 1) |singularBar (M p m) kcont_mul_seq|
      (positiveBasepoint (M p m) kcont_mul_seq) ≃* (PLocal.R p)ˣ :=
  originalMayPositiveBarPiOneUnitsMulEquiv_of_labelProduct p m fun f g => by
    have e : ZerothHomotopy.mk (f*g) = ZerothHomotopy.mk (g*f) := by
      apply (originalMayPositiveLabelComponentsEquiv p m).injective
      simp only [originalMayPositiveLabelComponentsEquiv_mk, map_mul, mul_comm]
    exact (congrArg (selfEqRankMonoidBarPiOneEquiv (X p) (m+1)) e).trans
      (selfEqRankMonoidBarPiOneEquiv_labelProduct (X p) (m+1) g f)

end StableAdams.EvenPicardSpectrum.MayRectification
