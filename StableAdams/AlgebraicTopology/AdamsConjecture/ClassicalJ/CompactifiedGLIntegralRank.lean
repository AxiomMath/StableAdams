module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ClassicalJ.CompactifiedGL
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.Defs
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The source comparison over `Hℤ`

Kitchloo defines `ku_(p)` as a pullback over `Hℤ` (Section 1), the spectra of `Γ`-spaces over `𝒩`
lie over `∇(𝒩) = Hℤ` (Example 3.13), and the proof of Theorem 5.12 identifies `ku_(p)` with the
spectrum of the `p`-localization of Example 3.14. This file shows that this identification is one
over `Hℤ`.

* `reedyZeroSectionIntegralRank A`: the integral rank map of the spectrum of `reedyZeroSection A` to
  `Hℤ`, induced by the grading of the zero-section `Γ`-space of the Reedy replacement of `A` over `𝒩`.
* `IsZeroSectionZigzag.integralRank`: every zigzag comparison of zero-section spectra commutes with
  the integral rank maps.
* `kuIsoCompactifiedBGL_integral`: `kuIsoCompactifiedBGL p` carries the integral rank map of the
  `p`-localization of Example 3.14 to the map `kuUnderlineToHZ p` of `ku_(p)` to `Hℤ`.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory MonoidalCategory
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift
open StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RigSHom
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneIntegralGamma

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace StableAdams.PLocalStableAdamsConjecture

/-- The integral rank map of the spectrum of `reedyZeroSection A` to `Hℤ`: Segal's spectrum of the
grading of the zero-section `Γ`-space of the Reedy replacement of `A` over `𝒩`, followed by
`𝒩 ⟶ ℤ`. -/
def reedyZeroSectionIntegralRank (A : RigSObj.{1}) :
    Ho.obj ((reedyZeroSection A).nabla : Spectrum.{1}) ⟶ Ho.obj liftedIntegerGamma.nabla :=
  Ho.map (zeroSpectrumIntegralRank (RF.obj A).X.zeroGraded)

theorem ho_zeroSpectrumIntegralRank_natural {G H : GradedGamma.{1}} (f : GradedHom G H) :
    Ho.map (GammaSpace.nablaMap f.f) ≫ Ho.map (zeroSpectrumIntegralRank H) =
      Ho.map (zeroSpectrumIntegralRank G) :=
  (Ho.map_comp _ _).symm.trans (congrArg Ho.map (zeroSpectrumIntegralRank_natural f))

/-- The zero-section isomorphism of an equivalence commutes with the integral rank maps. -/
theorem rfZeroMapIso_hom_integralRank {A B : RigSObj.{1}} (g : A ⟶ B)
    (hg : RigSObj.IsEquiv (RF.map g)) :
    (rfZeroMapIso g hg).hom ≫ reedyZeroSectionIntegralRank B = reedyZeroSectionIntegralRank A :=
  ho_zeroSpectrumIntegralRank_natural (zeroNatGraded (RF.map g))

private theorem inv_comp_of_hom_comp {C : Type*} [Category* C] {A B D : C} (e : A ≅ B)
    (f : A ⟶ D) (g : B ⟶ D) (h : e.hom ≫ g = f) : e.inv ≫ f = g := by
  rw [← h, Iso.inv_hom_id_assoc]

/-- Every zigzag comparison of zero-section spectra commutes with the integral rank maps. -/
theorem IsZeroSectionZigzag.integralRank {A B : RigSObj.{1}} {e} (h : IsZeroSectionZigzag A B e) :
    e.hom ≫ reedyZeroSectionIntegralRank B = reedyZeroSectionIntegralRank A := by
  induction h with
  | rel g hg => exact rfZeroMapIso_hom_integralRank g (isEquiv_RF_map hg)
  | refl A => exact Category.id_comp _
  | symm _ ih => exact inv_comp_of_hom_comp _ _ _ ih
  | trans _ _ ih jk => exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) jk).trans ih)

variable (p : ℕ) [Fact p.Prime]

local notation "Bcl" => PLoc.componentwisePLocalization p
  (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) analyticBaseVertex)

/-- The source comparison of the localized row carries its integral rank map to `kuUnderlineToHZ`. -/
theorem kuIsoLocalizedBGL_hom_integralRank :
    (kuIsoLocalizedBGL p).hom ≫ reedyZeroSectionIntegralRank Bcl = kuUnderlineToHZ p := by
  rw [← Iso.eq_inv_comp]
  apply (cancel_epi (classicalRowUnitIso p).hom).1
  exact ((ho_zeroSpectrumIntegralRank_natural (zeroNatGraded (ηR.app Bcl))).trans
    (kuIsoLocalizedBGL_integral p).symm)

/-- **The source comparison over `Hℤ`** (Kitchloo, proof of Theorem 5.12):
`kuIsoCompactifiedBGL p` carries the integral rank map of the `p`-localization of Example 3.14 to
the map `kuUnderlineToHZ p` of `ku_(p)` to `Hℤ`. -/
theorem kuIsoCompactifiedBGL_integral :
    (kuIsoCompactifiedBGL p).hom ≫
        reedyZeroSectionIntegralRank
          (PLoc.componentwisePLocalization p compactifiedGLRigidSections) =
      kuUnderlineToHZ p := by
  rw [← kuIsoLocalizedBGL_hom_integralRank p, kuIsoCompactifiedBGL, Iso.trans_hom, Category.assoc]
  exact congrArg (_ ≫ ·) (rowToCompactifiedIso_zigzag p).integralRank

end StableAdams.PLocalStableAdamsConjecture
