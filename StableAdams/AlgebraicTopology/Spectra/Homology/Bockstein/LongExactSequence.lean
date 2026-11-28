module

public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.StableHomotopyGroupExactness
public import StableAdams.AlgebraicTopology.Spectra.Homology.Bockstein.CofiberComparison
public import StableAdams.AlgebraicTopology.Spectra.Homology.ChangeOfCoefficients
public import StableAdams.AlgebraicTopology.Spectra.Homology.EilenbergMacLane
import Mathlib.RingTheory.WittVector.IsPoly
import StableAdams.AlgebraicTopology.Spectra.Homology.Bockstein.CofiberHomotopyGroups
import StableAdams.AlgebraicTopology.Spectra.Homology.ScalarMapHomology
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.CofibrantDetection
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Bockstein long exact sequence of `H_*(E; R) --p--> H_*(E; R) --> H_*(E; k)`
-/

open CategoryTheory Limits MonoidalCategory MonObj

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefBockstein

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab StableAdams.EilenbergMacLaneRingSpectrum
  StableAdams.EilenbergMacLanePiZero StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho
  StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SectionedFibrationClassification.CWedge StableAdams.IntervalObjectMappingCone StableAdams.MonoidalStableHomotopyCategory
  StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.AlgebraicPermutativeCategories.CoefProduct.TensorCone

variable (p : ℕ) [Fact p.Prime] (E : SymmetricSpectrum)

/-- `QE ⊗ QHR`. -/
abbrev AE : CofSp := Hom.Kq E ⊗ Hom.Kq (HR p)

/-- `QE ◁ Q(p)`, the cofibrant model of multiplication by `p` on `HR ∧ E`. -/
abbrev hE : (AE p E).obj ⟶ (AE p E).obj := cofRep.obj E ◁ qp p

/-- The comparison `π_q (QE ⊗ QHR) ⟶ H_q(E; R)`: the braiding followed by `q_HR ▷ QE`. -/
abbrev eRm : (AE p E).obj ⟶ HR p ⊗ cofRep.obj E :=
  (β_ (cofRep.obj E) (cofRep.obj (HR p))).hom ≫ cofRepπ.app (HR p) ▷ cofRep.obj E

/-- The comparison `π_q C(QE ◁ Q p) ⟶ H_q(E; k)`: `C(M ◁ h) ≅ M ⊗ C(h)`, then `QE ◁ gam0`, then the
braiding. -/
abbrev eKm : (cofC (hE p E)).obj ⟶ Hk p ⊗ cofRep.obj E :=
  (attIso (cofRep.obj E) (qp p)).hom ≫ cofRep.obj E ◁ gam0 p ≫ (β_ (cofRep.obj E) (Hk p)).hom

theorem tg_bij_iso {X Y : SymmetricSpectrum} (e : X ≅ Y) (q : ℤ) : Function.Bijective ((trueGroups q).map e.hom) :=
  ConcreteCategory.bijective_of_isIso _

theorem tg_bij_comp {X Y Z : SymmetricSpectrum} (f : X ⟶ Y) (g : Y ⟶ Z) (q : ℤ)
    (hf : Function.Bijective ((trueGroups q).map f)) (hg : Function.Bijective ((trueGroups q).map g)) :
    Function.Bijective ((trueGroups q).map (f ≫ g)) := by
  rw [Functor.map_comp]
  exact hg.comp hf

theorem eR_bij (q : ℤ) : Function.Bijective ((trueGroups q).map (eRm p E)) :=
  tg_bij_comp _ _ q (tg_bij_iso _ q) (Hom.sc (HR p) q E).bijective

theorem eK_bij (q : ℤ) : Function.Bijective ((trueGroups q).map (eKm p E)) := by
  obtain ⟨g, hg⟩ := gam_lift p
  have e : eKm p E = (attIso (cofRep.obj E) (qp p)).hom ≫ cofRep.obj E ◁ g ≫
      (β_ (cofRep.obj E) (cofRep.obj (Hk p))).hom ≫ cofRepπ.app (Hk p) ▷ cofRep.obj E := by
    rw [eKm, ← hg, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      BraidedCategory.braiding_naturality_right]
  have hw : WOmega (cofRep.obj E ◁ g) :=
    whiskerLeft_WOmega_of_cof (cofRep_cofibrant E) g (Cp p).property (cofRep_cofibrant _) (gamLift_WOmega p g hg)
  rw [e]
  exact tg_bij_comp _ _ q (tg_bij_iso _ q) (tg_bij_comp _ _ q (Hom.trueGroups_bij _ hw q)
    (tg_bij_comp _ _ q (tg_bij_iso _ q) (Hom.sc (Hk p) q E).bijective))


theorem sq_mp_mor : hE p E ≫ eRm p E = eRm p E ≫ mp p ▷ cofRep.obj E := by
  rw [eRm, ← Category.assoc, BraidedCategory.braiding_naturality_right, Category.assoc, Category.assoc,
    ← comp_whiskerRight, ← comp_whiskerRight, cofRepπ.naturality]
  rfl

theorem sq_quot_mor : bse (hE p E) ≫ eKm p E = eRm p E ≫ coefficientQuotient p ▷ cofRep.obj E := by
  rw [eKm, attIso_base_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, base_gam0,
    BraidedCategory.braiding_naturality_right, eRm, Category.assoc, ← comp_whiskerRight]

/-- `π_q (QE ⊗ QHR) ≃+ H_q(E; R)`. -/
def eR (q : ℤ) : T q (AE p E).obj ≃+ Spec.H (StableAdams.ArithmeticFractureSquare.PLocal.R p) q E :=
  AddEquiv.ofBijective ((trueGroups q).map (eRm p E)).hom (eR_bij p E q)

/-- `π_q C(QE ◁ Q p) ≃+ H_q(E; k)`. -/
def eK (q : ℤ) : T q (cofC (hE p E)).obj ≃+ Spec.H (ZMod p) q E :=
  AddEquiv.ofBijective ((trueGroups q).map (eKm p E)).hom (eK_bij p E q)

theorem eR_apply (q : ℤ) (x : T q (AE p E).obj) : eR p E q x = (trueGroups q).map (eRm p E) x := rfl

theorem eK_apply (q : ℤ) (x : T q (cofC (hE p E)).obj) : eK p E q x = (trueGroups q).map (eKm p E) x := rfl

theorem pR_eq : StableAdams.ArithmeticFractureSquare.PLocal.pR p = (p : StableAdams.ArithmeticFractureSquare.PLocal.R p) := by
  simp [StableAdams.ArithmeticFractureSquare.PLocal.pR]

set_option maxHeartbeats 1600000 in
/-- **The left square**: the actual `p`-action on `H_q(E; R)` is `π_q(QE ◁ Q p)`. -/
theorem sq_mp (q : ℤ) (x : T q (AE p E).obj) :
    (p : StableAdams.ArithmeticFractureSquare.PLocal.R p) • eR p E q x = eR p E q ((trueGroups q).map (hE p E) x) := by
  rw [← pR_eq, ← cmap_multSp, eR_apply, eR_apply]
  change ((trueGroups q).map (mp p ▷ cofRep.obj E)) ((trueGroups q).map (eRm p E) x) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← sq_mp_mor, Functor.map_comp,
    ConcreteCategory.comp_apply]

set_option maxHeartbeats 1600000 in
/-- **The middle square**: the actual coefficient quotient on `H_q` is `π_q` of the cone base. -/
theorem sq_quot (q : ℤ) (x : T q (AE p E).obj) :
    Hom.cmap (coefficientQuotient p) q E (eR p E q x) = eK p E q ((trueGroups q).map (bse (hE p E)) x) := by
  rw [eR_apply, eK_apply]
  change ((trueGroups q).map (coefficientQuotient p ▷ cofRep.obj E)) ((trueGroups q).map (eRm p E) x) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← sq_quot_mor, Functor.map_comp,
    ConcreteCategory.comp_apply]

/-- **The Bockstein** `∂ : H_{i+1}(E; k) ⟶ H_i(E; R)`: the actual cofiber boundary of `QE ◁ Q p`, transported
through the comparisons. -/
def bock (i : ℤ) (c : Spec.H (ZMod p) (i + 1) E) : Spec.H (StableAdams.ArithmeticFractureSquare.PLocal.R p) i E :=
  eR p E i (bdG (hE p E) i ((eK p E (i + 1)).symm c))

set_option maxHeartbeats 1600000 in
/-- **Exactness at `H_i(E; R)` (middle)**: `ker quot = im p`. -/
theorem bock_exact_quot (i : ℤ) (y : Spec.H (StableAdams.ArithmeticFractureSquare.PLocal.R p) i E) :
    Hom.cmap (coefficientQuotient p) i E y = 0 ↔ ∃ x, (p : StableAdams.ArithmeticFractureSquare.PLocal.R p) • x = y := by
  obtain ⟨y, rfl⟩ := (eR p E i).surjective y
  rw [sq_quot, AddEquivClass.map_eq_zero_iff, gE1]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨eR p E i x, sq_mp p E i x⟩
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := (eR p E i).surjective x
    exact ⟨x, (eR p E i).injective ((sq_mp p E i x).symm.trans hx)⟩

set_option maxHeartbeats 1600000 in
/-- **Exactness at `H_{i+1}(E; k)`**: `ker ∂ = im quot`. -/
theorem bock_exact_bock (i : ℤ) (c : Spec.H (ZMod p) (i + 1) E) :
    bock p E i c = 0 ↔ ∃ y, Hom.cmap (coefficientQuotient p) (i + 1) E y = c := by
  obtain ⟨c, rfl⟩ := (eK p E (i + 1)).surjective c
  rw [bock, AddEquiv.symm_apply_apply, AddEquivClass.map_eq_zero_iff, gE2]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨eR p E (i + 1) a, sq_quot p E (i + 1) a⟩
  · rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := (eR p E (i + 1)).surjective y
    exact ⟨a, (eK p E (i + 1)).injective ((sq_quot p E (i + 1) a).symm.trans hy)⟩

set_option maxHeartbeats 1600000 in
/-- **Exactness at `H_i(E; R)` (left)**: `ker p = im ∂`. -/
theorem bock_exact_mp (i : ℤ) (z : Spec.H (StableAdams.ArithmeticFractureSquare.PLocal.R p) i E) :
    (p : StableAdams.ArithmeticFractureSquare.PLocal.R p) • z = 0 ↔ ∃ c, bock p E i c = z := by
  obtain ⟨z, rfl⟩ := (eR p E i).surjective z
  rw [sq_mp, AddEquivClass.map_eq_zero_iff, gE3]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨eK p E (i + 1) c, by rw [bock, AddEquiv.symm_apply_apply]⟩
  · rintro ⟨c, hc⟩
    exact ⟨(eK p E (i + 1)).symm c, (eR p E i).injective hc⟩

end StableAdams.AlgebraicPermutativeCategories.CoefBockstein
