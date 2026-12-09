module

public import StableAdams.AlgebraicTopology.Picard.FundamentalGroup.LoopEdge
public import StableAdams.AlgebraicTopology.Picard.Spectrum.ZeroSpaceComponents
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Picard.Spectrum.CoreToLevelOne
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Picard core through level one of the zero-space Γ-presentation

For `p : E ⟶ CoCart.NFin` and `hm : CoCart.IsSymMonPresentation p`, with the original core `K`, the
zero space `Z` and the comparison `u₀ : K ⟶ Z`: `Dg = PicardGamma.diagram (coreProjection p hm)` is
the comma Γ-diagram `D`, and `GZ = ParametrizedSpectrification.GAs (PicardSpectrum.gamma p hm)` is
the zero-space Γ-presentation. The levelwise comparison `Ψ 𝐧 : D(𝐧) ⟶ GZ(𝐧)` is the quotient map
`GammaNormalize.quotientMap` followed by the unit `PicardSpectrum.parametrizedUnit`, and
`zIso : GZ(𝟏) ≅ Z` is `PicardSpectrumRankOne.zeroIso`.

* `invertibleCoreToZero_factor`: `u₀ = jK ≫ Ψ 𝟏 ≫ zIso.hom`, with
  `jK = unitFibreIso⁻¹ ≫ fibreIncl 1 : K ⟶ D(𝟏)`; on vertices this is `level_vertex`;
* `coord i`, `foldMap : D(𝟐) ⟶ GZ(𝟏)`: the two Segal coordinates `D(pᵢ) ≫ Ψ 𝟏` and the fold
  `D(fold) ≫ Ψ 𝟏` of `D(𝟐)`.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.PicardFundamentalGroup

open SSet StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory RealizationPiZero StableAdams.PicardGammaSpace

variable {E : SSet.{u}} (p : E ⟶ CoCart.NFin.{u}) (hm : CoCart.IsSymMonPresentation p)

/-- The comma Γ-diagram `D`. -/
abbrev Dg : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ SSet.{u} := PicardGamma.diagram (PicardSpectrum.coreProjection p hm)

/-- The zero-space Γ-presentation `GZ = G_Γ^s`. -/
abbrev GZ : GammaSpace.{u} := ParametrizedSpectrification.GAs (PicardSpectrum.gamma p hm)

/-- The actual levelwise comparison `Ψ 𝐧 : D(𝐧) ⟶ GZ(𝐧)`. -/
def Ψ (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) :
    (Dg p hm).obj n ⟶ PtSSet.toSSet.obj ((GZ p hm).obj.obj n) :=
  (GammaNormalize.quotientMap (Dg p hm)).app n ≫
    PtSSet.toSSet.map ((PicardSpectrum.parametrizedUnit p hm).hom.app n)

/-- The inclusion `j : K ⟶ D(𝟏)` of the original core. -/
def jK : K p hm ⟶ (Dg p hm).obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1) :=
  (InvertibleFiberCore.unitFibreIso p hm).inv ≫
    PicardSpecial.fibreIncl (InvertiblePresentation.projection p hm) 1

/-- The zero-level isomorphism `GZ(𝟏) ≅ Z`. -/
abbrev zIso : PtSSet.toSSet.obj ((GZ p hm).obj.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1)) ≅ Z p hm :=
  PicardSpectrumRankOne.zeroIso (PicardSpectrum.gamma p hm)

/-- **The factorization of the actual comparison** `u₀ = j ≫ Ψ 𝟏 ≫ zeroIso`. -/
theorem invertibleCoreToZero_factor : u₀ p hm = jK p hm ≫ Ψ p hm _ ≫ (zIso p hm).hom := by
  refine (PicardCoreToGammaLevelOne.originalToGamma_zero p hm).symm.trans ?_
  unfold PicardCoreToGammaLevelOne.originalToGamma jK Ψ
  simp only [Category.assoc]
  erw [PicardSpectrumRankOne.unitG_zeroIso (PicardSpectrum.gamma p hm)]
  rfl

/-! ### The binary Segal pair of `D(𝟐)` -/

/-- The Segal coordinates `D(𝟐) ⟶ GZ(𝟏)`. -/
abbrev coord (i : Fin 2) : (Dg p hm).obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 2) ⟶
    PtSSet.toSSet.obj ((GZ p hm).obj.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1)) :=
  (Dg p hm).map (StableAdams.GammaSpaceHomotopyTheory.FinPt.proj 2 i) ≫ Ψ p hm _

/-- The fold `D(𝟐) ⟶ GZ(𝟏)`. -/
abbrev foldMap : (Dg p hm).obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 2) ⟶
    PtSSet.toSSet.obj ((GZ p hm).obj.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1)) :=
  (Dg p hm).map (StableAdams.GammaSpaceHomotopyTheory.FinPt.fold 2) ≫ Ψ p hm _

variable (w : ((Dg p hm).obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 2)) _⦋0⦌)

/-! ### The Picard dictionary through level one -/

lemma level_vertex (x : (K p hm) _⦋0⦌) :
    (zIso p hm).hom.app _ ((jK p hm ≫ Ψ p hm _).app _ x) = (u₀ p hm).app _ x := by
  rw [invertibleCoreToZero_factor p hm]
  rfl

end StableAdams.PicardFundamentalGroup
