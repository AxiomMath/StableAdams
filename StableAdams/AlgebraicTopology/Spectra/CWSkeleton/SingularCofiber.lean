module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.PointedCofiber
public import StableAdams.AlgebraicTopology.Spectra.FiniteCell.GeneratingCofibration
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.LevelEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Free-zero transport of the singular cofiber

Let `G : PointedSSet ⥤ SymmetricSpectrum` preserve pushouts and the initial object (e.g. the free-zero functor
`F₀ = freeSpectrum 0`, or `F₀ ⋙ (X ⊗ −)` for any symmetric spectrum `X`). For the actual singular pair
`(T, A, p)`:

* **`cofGIso G : cofA (G iP) ≅ G cofP`**: the actual spectral cofiber `G(Sing T) ⊔_{G(Sing A)} 0` of the image of
  the singular inclusion is the image of the pointed simplicial cofiber (`G` preserves `isPushout_cofP` and
  `G ∗ = 0`).

Free-zero / smash specializations: `smashF X = F₀ ⋙ (X ⊗ −)`, the free-zero functor `fzF` into
cofibrant spectra, and

* **`freeCofSing_levelW`**: under `IsClosedHEP A`, `F₀ cofSingP` is a level equivalence (Ken Brown,
  `freeMap_levelW_of_weak`).
-/

open CategoryTheory Limits MonoidalCategory Simplicial
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.RetractiveCofiber.RetractiveSpanBar StableAdams.RetractiveCofiber.OrdinarySpanFibre
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.PLocalPicardGroup.InvertibleSpectra.CellSusp StableAdams.ConnectiveComplexKTheory.SymStab
open scoped ZeroObject
open StableAdams.IntervalObjectMappingCone

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.CWTransport

variable (T : TopCat.{0}) (A : Set T) (p : T) (hp : p ∈ A)

section General

variable (G : PointedSSet.{0} ⥤ SymmetricSpectrum) [PreservesColimitsOfShape WalkingSpan G]
  [PreservesColimit (Functor.empty.{0} PointedSSet.{0}) G]

omit [PreservesColimitsOfShape WalkingSpan G] in
theorem isZero_G_zP : IsZero (G.obj zP) :=
  (isZero_zero SymmetricSpectrum).of_iso
    ((IsInitial.isInitialObj G zP isZero_zP.isInitial).uniqueUpToIso (isZero_zero SymmetricSpectrum).isInitial)

/-- The image under `G` of the actual pointed cofiber square, with `G ∗` replaced by the zero spectrum. -/
theorem isPushout_G :
    IsPushout (G.map (iP T A p hp)) (0 : G.obj (sA T A p hp) ⟶ 0) (G.map (leftP T A p hp))
      ((isZero_G_zP G).isoZero.inv ≫ G.map (baseP T A p hp)) := by
  have h1 := (isPushout_cofP T A p hp).map G
  refine h1.of_iso (Iso.refl _) (Iso.refl _) (isZero_G_zP G).isoZero (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · exact (isZero_zero _).eq_of_tgt _ _
  · simp
  · simp

/-- **The actual spectral cofiber of `G iP` is `G cofP`.** -/
def cofGIso : cofA (G.map (iP T A p hp)) ≅ G.obj (cofP T A p hp) :=
  (IsPushout.of_hasPushout (G.map (iP T A p hp)) (0 : G.obj (sA T A p hp) ⟶ 0)).isoIsPushout _ _
    (isPushout_G T A p hp G)

end General

/-! ### Free-zero and smash specializations -/

instance : PreservesColimitsOfSize.{0, 0} (freeSpectrum 0) := (freeSpectrumAdj 0).leftAdjoint_preservesColimits

/-- `X ∧ F₀ −`. -/
abbrev smashF (X : SymmetricSpectrum) : PointedSSet.{0} ⥤ SymmetricSpectrum := freeSpectrum 0 ⋙ tensorLeft X

theorem freeCofSing_levelW (hA : IsClosedHEP.{0} A) : levelW ((freeSpectrum 0).map (cofSingP T A p hp)) :=
  freeMap_levelW_of_weak 0 _ (cofSingP_weak T A p hp hA)

/-- The free-zero functor into cofibrant spectra. -/
abbrev fzF : PointedSSet.{0} ⥤ CofSp := ObjectProperty.lift IsCof (freeSpectrum 0) (fun K => free_cof_initial 0 K)

variable (q : ℕ)

end StableAdams.ConnectiveComplexKTheory.CWTransport
