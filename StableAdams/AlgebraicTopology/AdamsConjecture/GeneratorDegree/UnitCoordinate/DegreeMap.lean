module

public import StableAdams.AlgebraicTopology.Localization.Sphere.TwoSphere.LocalSuspensionSpectrum
import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.HomotopyInvarianceCGWH
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory
open StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison
open StableAdams.ArithmeticFractureSquare.LocalizationCalculus StableAdams.ArithmeticFractureSquare.SphereDegree
open StableAdams.ArithmeticFractureSquare.Telescope StableAdams.LocalizationTelescopeStages.UnitTransport
open StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.SymSp

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

/-- The native degree map on the specified pointed two-sphere. -/
def nativeDegreeMap (s : ℤ) : originalSphere ⟶ originalSphere :=
  ⟨degreeMap s 2, degreeMap_base s 2⟩

/-- Stagewise localization of the native degree map. -/
def localizedDegreeMap (p : ℕ) [Fact p.Prime] (s : ℤ) :
    localizedSphere p ⟶ localizedSphere p :=
  lsCGWHMap (Spos p) (nativeDegreeMap s)

theorem localizedDegreeMap_unit (p : ℕ) [Fact p.Prime] (s : ℤ) :
    (originalEtaIso p).hom ≫ (sigmaP p).map (localizedDegreeMap p s) =
      (sigmaP p).map (nativeDegreeMap s) ≫ (originalEtaIso p).hom := by
  rw [originalEtaIso_hom, ← (sigmaP p).map_comp, ← (sigmaP p).map_comp]
  exact congrArg (sigmaP p).map (etaCGWH_natural (Spos p) (nativeDegreeMap s))

theorem localizedDegreeMap_unit_inv (p : ℕ) [Fact p.Prime] (s : ℤ) :
    (sigmaP p).map (localizedDegreeMap p s) ≫ (originalEtaIso p).inv =
      (originalEtaIso p).inv ≫ (sigmaP p).map (nativeDegreeMap s) := by
  apply (cancel_mono (originalEtaIso p).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← localizedDegreeMap_unit p s, Iso.inv_hom_id_assoc]

/-- The specified suspension comparison carries a marked localized degree map to the
ordered suspension of the corresponding native map. -/
theorem specifiedComparison_degree_square (p : ℕ) [Fact p.Prime] {X : PtCGWH.{0}}
    (model : BasedHomotopyEquiv X (localizedSphere p) X.pt (localizedSphere p).pt)
    (f : X ⟶ X) (s : ℤ)
    (track : (f ≫ basedForward model).toFun.HomotopyRel
      (basedForward model ≫ localizedDegreeMap p s).toFun {X.pt}) :
    (sigmaP p).map f ≫ (specifiedComparison p model).hom =
      (specifiedComparison p model).hom ≫
        ((theta2 p).inv ≫ (sigmaP p).map (nativeDegreeMap s) ≫ (theta2 p).hom) := by
  have naturality := sigmaP_map_eq_of_rel p (forward := f ≫ basedForward model)
    (backward := basedForward model ≫ localizedDegreeMap p s) track
  rw [Functor.map_comp, Functor.map_comp] at naturality
  simp only [specifiedComparison_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc ((sigmaP p).map f), naturality]
  simpa only [Category.assoc] using congrArg
    (fun h ↦ (sigmaP p).map (basedForward model) ≫ h ≫ (theta2 p).hom)
    (localizedDegreeMap_unit_inv p s)

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
