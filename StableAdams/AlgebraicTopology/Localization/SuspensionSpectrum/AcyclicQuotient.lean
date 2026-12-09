module

public import StableAdams.AlgebraicTopology.Spectra.CWSkeleton.SingularCofiber
public import StableAdams.AlgebraicTopology.Spectra.CWSkeleton.EmbeddingRange
public import StableAdams.AlgebraicTopology.Localization.StableHomotopyCategory.HomotopyLowerBound
import StableAdams.AlgebraicTopology.Spectra.Hurewicz.HomologyDetection
import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.FreeCofibration
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Singular inclusions with `p`-locally acyclic quotient are `p`-local equivalences

For a space `T`, a subspace `A ∋ x` with the closed homotopy extension property, the pointed singular inclusion
`iP : Sing A ⟶ Sing T` (`StableAdams.ConnectiveComplexKTheory.CWTransport.iP`) and the singular complex `sQ = Sing (T/A)` of the actual
quotient:

* `lpi_of_HIso`: `lpi p i` is invariant under isomorphisms of replaced objects in the stable homotopy category `H`;
* **`singQcofIso`**: `[C(Q F₀ iP)] ≅ [Q F₀ Sing (T/A)]` in `H`. It is the composite of `qcof_cof_iso` (the
  derived cofiber of a cofibration of cofibrant spectra is its strict quotient), `cofGIso` (`F₀` carries the pointed
  simplicial cofiber to the spectral cofiber) and the level equivalence `F₀ cofSingP` (`freeCofSing_levelW`, closed HEP);
* **`singIncl_WJp`**: if `lpi p q (F₀ Sing (T/A)) = 0` for every `q`, then `F₀ iP` is a `p`-local equivalence
  (`WJp_of_lpi_cone`);
* **`singPtMap_WJp`**: the same for the pointed singular map `F₀ Sing φ` of an embedding `φ : P ⟶ Q` with closed-HEP
  range, through `rangeIso` (`Sing P ≅ Sing (range φ)`).
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.PLocalPicardGroup.SuspHomology

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.MonoidalStableHomotopyCategory
open StableAdams.IntervalObjectMappingCone StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.SmashingLocalization StableAdams.FiniteCellSpectra StableAdams.SectionedFibrationClassification.CWedge StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.ConnectiveComplexKTheory.CWTransport StableAdams.SectionedFibrationClassification.SymSp.ProjLevel
open StableAdams.PLocalPicardGroup.InvertibleSpectra.CellSusp StableAdams.ArithmeticFractureSquare.NDR StableAdams.RetractiveCofiber.OrdinarySpanFibre

variable (r : ℕ)

/-- `lpi` is invariant under isomorphisms of replaced objects in `H`. -/
theorem lpi_of_HIso {X Y : SymmetricSpectrum} (e : ob (Hom.Kq X) ≅ ob (Hom.Kq Y)) (i : ℤ)
    (h : Subsingleton (lpi r i Y)) : Subsingleton (lpi r i X) := by
  have h1 : Subsingleton (piH i (ob (RpC r) ⊗ ob (Hom.Kq Y))) :=
    (lpiH_equiv r i Y).toEquiv.subsingleton_congr.1 h
  have h2 : Subsingleton (piH i (ob (RpC r) ⊗ ob (Hom.Kq X))) :=
    (pE i (whiskerLeftIso (ob (RpC r)) e)).toEquiv.subsingleton_congr.2 h1
  exact (lpiH_equiv r i X).toEquiv.subsingleton_congr.2 h2

/-- `[QX] ≅ [X]` for a cofibrant `X`. -/
def kqIso (X : SymmetricSpectrum) (hX : IsCof X) : ob (Hom.Kq X) ≅ ob (⟨X, hX⟩ : CofSp) :=
  isoOfW (X := Hom.Kq X) (Y := ⟨X, hX⟩) (cofRepπ.app X) (q_WOmega X)

variable (T : TopCat.{0}) (A : Set T) (x : T) (hx : x ∈ A)

theorem freeIP_cof : genI.rlp.llp ((freeSpectrum 0).map (iP T A x hx)) :=
  free_cof 0 (iP T A x hx) (StableAdams.RetractiveCofiber.OrdinarySpanFibre.singularInclusion_mono T A x hx)

/-- **The derived cofiber of `F₀` of a closed-HEP singular inclusion is `F₀` of the singular quotient.** -/
def singQcofIso (hA : IsClosedHEP.{0} A) :
    ob (Hom.Kq (qcof ((freeSpectrum 0).map (iP T A x hx)))) ≅
      ob (Hom.Kq ((freeSpectrum 0).obj (sQ T A))) :=
  qcof_cof_iso _ (free_cof_initial 0 _) (free_cof_initial 0 _) (freeIP_cof T A x hx) ≪≫
    cofibrantToMonoidalHo.mapIso
      (cofIso (X := ⟨cofA ((freeSpectrum 0).map (iP T A x hx)), cofA_cof _ (freeIP_cof T A x hx)⟩)
        (Y := ⟨(freeSpectrum 0).obj (cofP T A x hx), free_cof_initial 0 _⟩)
        (cofGIso T A x hx (freeSpectrum 0))) ≪≫
    isoOfW (X := ⟨(freeSpectrum 0).obj (cofP T A x hx), free_cof_initial 0 _⟩)
      (Y := ⟨(freeSpectrum 0).obj (sQ T A), free_cof_initial 0 _⟩)
      ((freeSpectrum 0).map (cofSingP T A x hx)) (levelW_le_WOmega _ (freeCofSing_levelW T A x hx hA)) ≪≫
    (kqIso _ (free_cof_initial 0 _)).symm

/-- **A closed-HEP singular inclusion whose quotient is `p`-locally acyclic is a `p`-local equivalence.** -/
theorem singIncl_WJp (hA : IsClosedHEP.{0} A)
    (hQ : ∀ q, Subsingleton (lpi r q ((freeSpectrum 0).obj (sQ T A)))) :
    WJp r ((freeSpectrum 0).map (iP T A x hx)) :=
  WJp_of_lpi_cone r _ fun q => lpi_of_HIso r (singQcofIso T A x hx hA) q (hQ q)

omit hx in
/-- **`F₀ Sing φ` of an embedding with closed-HEP range and `p`-locally acyclic quotient is a `p`-local
equivalence.** -/
theorem singPtMap_WJp {P Q : TopCat.{0}} (φ : P ⟶ Q) (hφ : Topology.IsEmbedding φ) (x₀ : P)
    (hA : IsClosedHEP.{0} (Set.range φ))
    (hQ : ∀ q, Subsingleton (lpi r q ((freeSpectrum 0).obj (sQ Q (Set.range φ))))) :
    WJp r ((freeSpectrum 0).map (singPtMap φ x₀)) := by
  rw [← rangeIso_hom_iP φ hφ x₀, Functor.map_comp]
  exact (WJp r).comp_mem _ _ (MorphismProperty.of_isIso (WJp r) _)
    (singIncl_WJp r Q (Set.range φ) (φ x₀) (stepPt_mem x₀) hA hQ)

end StableAdams.PLocalPicardGroup.SuspHomology
