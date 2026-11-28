module

public import StableAdams.AlgebraicTopology.Spectra.Homology.ScalarMap
public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.Boundary
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual comparison from the cofiber of multiplication by `p` to `Hk`

* `HR`, `Hk`, `mp`, `qp`, **`Cp`**: the actual multiplication by `p`, its cofibrant replacement and its actual mapping
  cone `C(Q p)` (`cofC`, internal cocones);
* `qp_quot_zero`, **`gam0`**, **`base_gam0`**: the comparison `C(Q p) ⟶ Hk`, quotient on the base and zero on the cone,
  from the strict vanishing `multP_quotient` (the constant nullhomotopy);
* `gam_lift`: a lift to `QHk`.
-/

open CategoryTheory Limits MonoidalCategory MonObj

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefBockstein

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.EilenbergMacLaneRingSpectrum StableAdams.IntervalObjectMappingCone
  StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
  StableAdams.SectionedFibrationClassification.SymSp

variable (p : ℕ) [Fact p.Prime]

/-- `HR`, `Hk`. -/
abbrev HR : SymmetricSpectrum := coefficientSpectrum (StableAdams.ArithmeticFractureSquare.PLocal.R p)
abbrev Hk : SymmetricSpectrum := coefficientSpectrum (ZMod p)

/-- The actual multiplication by `p` on `HR`. -/
abbrev mp : HR p ⟶ HR p := multSp (StableAdams.ArithmeticFractureSquare.PLocal.pR p)

/-- Its cofibrant replacement `Q(p) : QHR ⟶ QHR`. -/
abbrev qp : cofRep.obj (HR p) ⟶ cofRep.obj (HR p) := cofRep.map (mp p)

/-- **The actual mapping cone** `C(Q p)` of the cofibrant replacement of multiplication by `p`. -/
abbrev Cp : CofSp := cofC (A := Hom.Kq (HR p)) (B := Hom.Kq (HR p)) (qp p)

theorem qp_quot_zero : qp p ≫ cofRepπ.app (HR p) ≫ coefficientQuotient p = 0 := by
  rw [← Category.assoc, cofRepπ.naturality]
  change (cofRepπ.app (HR p) ≫ mp p) ≫ coefficientQuotient p = 0
  rw [Category.assoc, multP_quotient, comp_zero]

/-- **The comparison** `C(Q p) ⟶ Hk`: the quotient `QHR ⟶ HR ⟶ Hk` on the base, zero on the cone; its compatibility
is the strict vanishing `multSp p ≫ coefficientQuotient p = 0`. -/
def gam0 : (Cp p).obj ⟶ Hk p :=
  pushout.desc (cofRepπ.app (HR p) ≫ coefficientQuotient p) 0 (by rw [qp_quot_zero, comp_zero])

/-- The comparison restricts on the base to the actual quotient. -/
theorem base_gam0 :
    attachedBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) (qp p) ≫ gam0 p =
      cofRepπ.app (HR p) ≫ coefficientQuotient p :=
  pushout.inl_desc _ _ _

/-- A lift of the comparison to the cofibrant replacement `QHk`. -/
theorem gam_lift : ∃ g : (Cp p).obj ⟶ cofRep.obj (Hk p), g ≫ cofRepπ.app (Hk p) = gam0 p := by
  have hc : genI.rlp.llp (initial.to (Cp p).obj) := (Cp p).property
  have := hc _ (cofRepπ_rlp (Hk p))
  have sq : CommSq (initial.to (cofRep.obj (Hk p))) (initial.to (Cp p).obj) (cofRepπ.app (Hk p)) (gam0 p) :=
    ⟨initial.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

end StableAdams.AlgebraicPermutativeCategories.CoefBockstein
