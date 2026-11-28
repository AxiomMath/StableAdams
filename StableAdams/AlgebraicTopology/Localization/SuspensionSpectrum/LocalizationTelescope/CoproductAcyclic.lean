module

public import StableAdams.AlgebraicTopology.Spectra.Hurewicz.PLocalVanishing
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FirstFactorScalar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.CofibrantDetection
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry
open StableAdams.IntervalObjectMappingCone StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge StableAdams.AlgebraicPermutativeCategories.CoefProduct
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.SmashingLocalization
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open Limits.CoproductsFromFiniteFiltered

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.LocalizedTwoSphere.LocalizationStages

theorem cof_lpi_iff (p : ℕ) (E : SymmetricSpectrum) (hE : IsCof E) (q : ℤ) :
    Subsingleton (lpi p q E) ↔ Subsingleton ((trueGroups q).obj (Rp p ⊗ E)) := by
  have hb := Hom.trueGroups_bij _ (whiskerLeft_WOmega_of_cof (Rp_cof p)
    (cofRepπ.app E) (cofRep_cofibrant E) hE (q_WOmega E)) q
  exact ⟨fun h ↦ subsingleton_of_bijective _ hb h,
    fun h ↦ subsingleton_of_bijective_inv _ hb h⟩

theorem finite_coproduct_PV (p : ℕ) {ι : Type} (E : ι → SymmetricSpectrum)
    (hE : ∀ i, IsCof (E i)) (q : ℤ)
    (hz : ∀ i, Subsingleton (lpi p q (E i))) (s : Finset (Discrete ι)) :
    PV p q (∐ fun i : s ↦ E i.1.as) := by
  let F : s → SymmetricSpectrum := fun i ↦ E i.1.as
  have hgood : ∀ i, GoodT q (Rp p ⊗ E i) := fun i ↦
    ⟨tensor_cof (Rp_cof p) (hE i), (cof_lpi_iff p (E i) (hE i) q).1 (hz i)⟩
  have hfin := finset_good q (fun i ↦ Rp p ⊗ E i) hgood s
  let e : Rp p ⊗ (∐ F) ≅ ∐ fun i : s ↦ Rp p ⊗ F i :=
    PreservesCoproduct.iso (tensorLeft (Rp p)) F
  have ht : GoodT q (Rp p ⊗ ∐ F) := GoodT.of_iso e.symm hfin
  exact (PV_iff_lpi p q _).2
    ((cof_lpi_iff p (∐ F) (sigma_cof F (fun i ↦ hE i.1.as)) q).2 ht.2)

theorem cof_coproduct_lpi_zero (p : ℕ) {ι : Type} (E : ι → SymmetricSpectrum)
    (hE : ∀ i, IsCof (E i)) (q : ℤ)
    (hz : ∀ i, Subsingleton (lpi p q (E i))) :
    Subsingleton (lpi p q (∐ E)) := by
  let F := liftToFinsetObj (Discrete.functor E)
  have hs : ∀ s, PV p q (F.obj s) := fun s ↦ finite_coproduct_PV p E hE q hz s
  have hcol := PV_colimit p F q hs
  let e : colimit F ≅ ∐ E :=
    (colimit.isColimit F).coconePointUniqueUpToIso (isColimitFiniteSubproductsCocone E)
  exact (PV_iff_lpi p q _).1 ((PV_iff_of_iso p e q).1 hcol)

theorem coproduct_lpi_zero (p : ℕ) {ι : Type} (K : ι → PointedSSet.{0}) (q : ℤ)
    (hK : ∀ i, Subsingleton (lpi p q ((freeSpectrum 0).obj (K i)))) :
    Subsingleton (lpi p q (∐ fun i ↦ (freeSpectrum 0).obj (K i))) :=
  cof_coproduct_lpi_zero p _ (fun i ↦ free_cof_initial 0 (K i)) q hK

end StableAdams.LocalizedTwoSphere.LocalizationStages
