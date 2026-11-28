module

public import StableAdams.AlgebraicTopology.Spectra.Homology.Bockstein.EilenbergMacLaneHomotopy
public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.TensoredPuppeSequence
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.TensoredPuppeExactness
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The cofiber exactness on true groups, for any map of cofibrant spectra

The unconditional `cofiberExactH` (`H`-level), transferred to true groups along `Φ0`.
-/

open CategoryTheory Limits MonoidalCategory MonObj

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefBockstein

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab StableAdams.EilenbergMacLaneRingSpectrum
  StableAdams.EilenbergMacLanePiZero StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho
  StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SectionedFibrationClassification.CWedge StableAdams.IntervalObjectMappingCone StableAdams.MonoidalStableHomotopyCategory
  StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab

variable {A B : CofSp} (h : A.obj ⟶ B.obj)

/-- The base inclusion `B ⟶ C(h)`. -/
abbrev bse : B.obj ⟶ (cofC h).obj := attachedBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) h

/-- The actual cofiber boundary `π_{q+1} C(h) ⟶ π_q A` on true groups. -/
def bdG (q : ℤ) (c : T (q + 1) (cofC h).obj) : T q A.obj :=
  Φ0 q A (bdry q (cofBdry h) ((Φ0 (q + 1) (cofC h)).symm c))

theorem gtg_h (q : ℤ) (x : piH q (ob A)) :
    Φ0 q B (pmap q (cofibrantToMonoidalHo.map (cofHom (X := A) (Y := B) h)) x) = (trueGroups q).map h (Φ0 q A x) := by
  rw [Φ0_natural, Hom.cofHom_hom]

theorem gtg_b (q : ℤ) (x : piH q (ob B)) :
    Φ0 q (cofC h) (pmap q (cofibrantToMonoidalHo.map (baseC h)) x) = (trueGroups q).map (bse h) (Φ0 q B x) := by
  rw [Φ0_natural, Hom.cofHom_hom]

set_option maxHeartbeats 1600000 in
/-- **Exactness at `π_q B`.** -/
theorem gE1 (q : ℤ) (y : T q B.obj) : (trueGroups q).map (bse h) y = 0 ↔ ∃ x, (trueGroups q).map h x = y := by
  have hx := (cofiberExactH A B h q).1 ((Φ0 q B).symm y)
  have e1 : (trueGroups q).map (bse h) y =
      Φ0 q (cofC h) (pmap q (cofibrantToMonoidalHo.map (baseC h)) ((Φ0 q B).symm y)) := by
    rw [gtg_b, AddEquiv.apply_symm_apply]
  rw [e1, AddEquiv.map_eq_zero_iff, hx]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨Φ0 q A x, by rw [← gtg_h, hx, AddEquiv.apply_symm_apply]⟩
  · rintro ⟨x, hx⟩
    refine ⟨(Φ0 q A).symm x, ?_⟩
    apply (Φ0 q B).injective
    rw [gtg_h, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hx]

set_option maxHeartbeats 1600000 in
/-- **Exactness at `π_{q+1} C(h)`.** -/
theorem gE2 (q : ℤ) (c : T (q + 1) (cofC h).obj) : bdG h q c = 0 ↔ ∃ a, (trueGroups (q + 1)).map (bse h) a = c := by
  have hx := (cofiberExactH A B h q).2.1 ((Φ0 (q + 1) (cofC h)).symm c)
  rw [bdG, AddEquiv.map_eq_zero_iff, hx]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨Φ0 (q + 1) B a, by rw [← gtg_b, ha, AddEquiv.apply_symm_apply]⟩
  · rintro ⟨a, ha⟩
    refine ⟨(Φ0 (q + 1) B).symm a, ?_⟩
    apply (Φ0 (q + 1) (cofC h)).injective
    rw [gtg_b, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, ha]

set_option maxHeartbeats 1600000 in
/-- **Exactness at `π_q A`.** -/
theorem gE3 (q : ℤ) (z : T q A.obj) : (trueGroups q).map h z = 0 ↔ ∃ c, bdG h q c = z := by
  have hx := (cofiberExactH A B h q).2.2 ((Φ0 q A).symm z)
  have e1 : (trueGroups q).map h z =
      Φ0 q B (pmap q (cofibrantToMonoidalHo.map (cofHom (X := A) (Y := B) h)) ((Φ0 q A).symm z)) := by
    rw [gtg_h, AddEquiv.apply_symm_apply]
  rw [e1, AddEquiv.map_eq_zero_iff, hx]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨Φ0 (q + 1) (cofC h) w, by rw [bdG, AddEquiv.symm_apply_apply, hw, AddEquiv.apply_symm_apply]⟩
  · rintro ⟨c, hc⟩
    refine ⟨(Φ0 (q + 1) (cofC h)).symm c, ?_⟩
    apply (Φ0 q A).injective
    rw [AddEquiv.apply_symm_apply, ← hc, bdG]

end StableAdams.AlgebraicPermutativeCategories.CoefBockstein
