module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.PathFibration
public import StableAdams.CategoryTheory.Monoidal.Closed.InternalHomTensor
public import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Edge
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.FiberCriterion
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Monoidal
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.DetectionFibrantTarget
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.Whitehead
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `∂Δ[1]₊ ≅ S⁰`, and pullbacks over a terminal object as fibres

* `bdIso : ∂Δ[1]₊ ≅ S⁰` (based at vertex `1`) and `cotBdIso : [F₀∂Δ[1], Y] ≅ Y`; for an
  injective-fibrant `Ω`-spectrum `Y`, `[F₀∂Δ[1], Y]` is again injective-fibrant, level Kan and an
  `Ω`-spectrum (`cotBd_valid`);
* `isIso_toFibre` (generic, simplicial sets): a pullback of `g` along a map out of a terminal
  object is the fibre of `g` over the image vertex.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory MonoidalClosed HomotopicalAlgebra

namespace StableAdams.ConnectiveComplexKTheory.SymStab.Deloop

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.CotPath

noncomputable section

/-! ### `∂Δ[1]₊ ≅ S⁰` -/

lemma const_yoneda {X : SSet.{0}} (g : (Δ[0] : SSet.{0}) ⟶ X) : (SSet.const (yonedaEquiv g) : Δ[0] ⟶ X) = g :=
  yonedaEquiv.injective (by rw [yonedaEquiv_const])

/-- `∂Δ[1] ⟶ S⁰`: vertex `0` to the non-base vertex, vertex `1` to the base point. -/
def bdToUnit : bd ⟶ 𝟙_ PointedSSet.{0} :=
  Under.homMk (StableAdams.GammaSpaceHomotopyTheory.Models.Riou.boundary₁.desc (PointedSSet.tensorUnitSimplex _)
      (yonedaEquiv (𝟙_ PointedSSet.{0}).hom))
    ((StableAdams.GammaSpaceHomotopyTheory.Models.Riou.boundary₁.ι₁_desc _ _).trans (const_yoneda _))

/-- `S⁰ ⟶ ∂Δ[1]`. -/
def unitToBd : 𝟙_ PointedSSet.{0} ⟶ bd :=
  fromUnit bd (yonedaEquiv StableAdams.GammaSpaceHomotopyTheory.Models.Riou.boundary₁.ι₀)

lemma toZero_zero_map {X : SSet.{0}} (x : X _⦋0⦌) : X.map (toZero (op ⦋0⦌)) x = x := by
  have : toZero (op ⦋0⦌) = 𝟙 _ := Subsingleton.elim _ _
  rw [this, X.map_id]
  rfl

lemma bdToUnit_v0 :
    bdToUnit.right.app _ (yonedaEquiv StableAdams.GammaSpaceHomotopyTheory.Models.Riou.boundary₁.ι₀) =
      PointedSSet.tensorUnitSimplex _ := by
  rw [← yonedaEquiv_comp]
  change yonedaEquiv (StableAdams.GammaSpaceHomotopyTheory.Models.Riou.boundary₁.ι₀ ≫
    StableAdams.GammaSpaceHomotopyTheory.Models.Riou.boundary₁.desc _ _) = _
  rw [StableAdams.GammaSpaceHomotopyTheory.Models.Riou.boundary₁.ι₀_desc, yonedaEquiv_const]

/-- **`∂Δ[1]₊ ≅ S⁰`.** -/
def bdIso : bd ≅ 𝟙_ PointedSSet.{0} where
  hom := bdToUnit
  inv := unitToBd
  hom_inv_id := by
    apply Under.UnderMorphism.ext
    apply StableAdams.GammaSpaceHomotopyTheory.Models.Riou.boundary₁.hom_ext
    · rw [Under.comp_right, ← Category.assoc]
      change (StableAdams.GammaSpaceHomotopyTheory.Models.Riou.boundary₁.ι₀ ≫ StableAdams.GammaSpaceHomotopyTheory.Models.Riou.boundary₁.desc _ _) ≫
        unitToBd.right = _
      rw [StableAdams.GammaSpaceHomotopyTheory.Models.Riou.boundary₁.ι₀_desc, SSet.const_comp]
      change SSet.const (bd.right.map (toZero _) (yonedaEquiv StableAdams.GammaSpaceHomotopyTheory.Models.Riou.boundary₁.ι₀)) = _
      rw [toZero_zero_map, const_yoneda]
      exact (Category.comp_id _).symm
    · rw [Under.comp_right, ← Category.assoc]
      change (StableAdams.GammaSpaceHomotopyTheory.Models.Riou.boundary₁.ι₁ ≫ StableAdams.GammaSpaceHomotopyTheory.Models.Riou.boundary₁.desc _ _) ≫
        unitToBd.right = _
      rw [StableAdams.GammaSpaceHomotopyTheory.Models.Riou.boundary₁.ι₁_desc, const_yoneda]
      exact (Under.w unitToBd).trans (Category.comp_id _).symm
  inv_hom_id := by
    rw [unitToBd, fromUnit_comp, bdToUnit_v0, fromUnit_unit]

/-- `[F₀ S⁰, Y] ≅ Y`. -/
def cotUnitIso (Y : SymmetricSpectrum) : (Gc.obj (op (𝟙_ PointedSSet.{0}))).obj Y ≅ Y :=
  ((internalHom.mapIso freeZeroUnitIso.op).app Y).symm ≪≫
    ⟨IhomComp.unitHomInv Y, IhomComp.unitHom Y, IhomComp.inv_unitHom Y, IhomComp.unitHom_inv Y⟩

/-- **`[F₀∂Δ[1], Y] ≅ Y`.** -/
def cotBdIso (Y : SymmetricSpectrum) : (Gc.obj (op bd)).obj Y ≅ Y :=
  ((Gc.mapIso bdIso.op).app Y).symm ≪≫ cotUnitIso Y

/-- For an injective-fibrant `Ω`-spectrum `Y`, `[F₀∂Δ[1], Y]` is again an admissible test object. -/
theorem cotBd_valid {Y : SymmetricSpectrum} (hY : IsInjectiveFibrant Y) (hΩ : IsOmegaSpectrum Y) :
    IsInjectiveFibrant ((Gc.obj (op bd)).obj Y) ∧ IsLevelKan ((Gc.obj (op bd)).obj Y) ∧
      IsOmegaSpectrum ((Gc.obj (op bd)).obj Y) := by
  have h1 := cot_isInjectiveFibrant bd hY
  refine ⟨h1, h1.isLevelKan, ?_⟩
  exact (isOmegaSpectrum_iff_of_levelW (cotBdIso Y).hom (levelW_iso _) h1.isLevelKan
    hY.isLevelKan).2 hΩ

/-! ### A pullback over a terminal object is a fibre -/

section FibrePullback

variable {Mc Me Mt Mp : SSet.{0}} {fst : Mc ⟶ Mt} {snd : Mc ⟶ Me} {f : Mt ⟶ Mp} {g : Me ⟶ Mp}

/-- The comparison into the fibre. -/
def toFibre (hpb : IsPullback fst snd f g) (hT : IsTerminal Mt) (e : Me _⦋0⦌) (τ : Mt _⦋0⦌)
    (hτ : f.app _ τ = g.app _ e) : Mc ⟶ (fibre g (g.app _ e) : SSet.{0}) :=
  liftFibre (p := g) (g.app _ e) snd (by
    rw [← hpb.w, hT.hom_ext fst (SSet.const τ), SSet.const_comp, hτ])

/-- **A pullback of `g` along a map out of a terminal object is the fibre of `g`.** -/
theorem isIso_toFibre (hpb : IsPullback fst snd f g) (hT : IsTerminal Mt) (e : Me _⦋0⦌) (τ : Mt _⦋0⦌)
    (hτ : f.app _ τ = g.app _ e) : IsIso (toFibre hpb hT e τ hτ) := by
  let ψ : (fibre g (g.app _ e) : SSet.{0}) ⟶ Mc :=
    hpb.lift (SSet.const τ) (fibre g (g.app _ e)).ι (by rw [SSet.const_comp, hτ, fibre_ι_comp])
  have hψ : ψ ≫ snd = (fibre g (g.app _ e)).ι := hpb.lift_snd _ _ _
  refine ⟨ψ, ?_, ?_⟩
  · apply hpb.hom_ext
    · exact hT.hom_ext _ _
    · rw [Category.assoc, hψ, toFibre, liftFibre_ι, Category.id_comp]
  · rw [← cancel_mono (fibre g (g.app _ e)).ι, Category.assoc, toFibre, liftFibre_ι, hψ,
      Category.id_comp]

end FibrePullback

end

end StableAdams.ConnectiveComplexKTheory.SymStab.Deloop
