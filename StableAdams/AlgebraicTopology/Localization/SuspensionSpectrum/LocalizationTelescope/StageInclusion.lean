module

public import StableAdams.AlgebraicTopology.Localization.Sphere.DegreeMap.HomotopyInvariance
public import StableAdams.CategoryTheory.Operad.ReducedFreeAlgebraSpace
public import StableAdams.AlgebraicTopology.Spectra.CWSkeleton.EmbeddingRange
public import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationTelescope.Attachment
public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.CellAttachment
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology Set
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.PLocalPicardGroup.SuspHomology StableAdams.SmashingLocalization
open StableAdams.ConnectiveComplexKTheory.CWTransport
open StableAdams.ArithmeticFractureSquare.CWCat StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.SphereDegree
open StableAdams.ArithmeticFractureSquare.StrictLocalization StableAdams.ArithmeticFractureSquare.NDR
open StableAdams.ArithmeticFractureSquare.CompactTest

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.LocalizedTwoSphere.LocalizationStages

theorem singMap_homeomorph_isIso {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) (y : Y) (h : e x = y) :
    IsIso (LocalizationDegree.singMap (⟨(e : C(X, Y)), h⟩ : PtMapSet x y)) := by
  let g : PtMapSet y x := ⟨(e.symm : C(Y, X)), by rw [← h]; exact e.symm_apply_apply x⟩
  refine ⟨⟨LocalizationDegree.singMap g, ?_, ?_⟩⟩
  · rw [← LocalizationDegree.singMap_comp, ← LocalizationDegree.singMap_id x]
    apply congrArg LocalizationDegree.singMap
    apply Subtype.ext
    exact ContinuousMap.ext e.symm_apply_apply
  · rw [← LocalizationDegree.singMap_comp, ← LocalizationDegree.singMap_id y]
    apply congrArg LocalizationDegree.singMap
    apply Subtype.ext
    exact ContinuousMap.ext e.apply_symm_apply

theorem singPtMap_eq_singMap {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (x : X) :
    singPtMap (TopCat.ofHom f) x =
      LocalizationDegree.singMap (⟨f, rfl⟩ : PtMapSet x (f x)) := rfl

variable (S : Submonoid ℤ) {X : Type} [TopologicalSpace X] (x₀ : X)

theorem tIncl_WJp (p : ℕ) [Fact p.Prime]
    (hS : S ≤ StableAdams.ArithmeticFractureSquare.LocalizationCalculus.Spos p) :
    WJp p ((freeSpectrum 0).map
      (LocalizationDegree.singMap
        (⟨tIncl.{0} S x₀, rfl⟩ : PtMapSet x₀ (tBase.{0} S x₀)))) := by
  let f : PtMapSet x₀ (tBase.{0} S x₀) := ⟨tIncl.{0} S x₀, rfl⟩
  let a := catInBase (isEmbedding_of_relCW (cellCW.{0} S x₀)) (cellAtt.{0} S x₀)
  let g : PtMapSet (tBase.{0} S x₀) (a x₀) :=
    ⟨(tHomeo.{0} S x₀ : C(_, _)), rfl⟩
  have hm : (⟨g.1.comp f.1, (congrArg g.1 f.2).trans g.2⟩ : PtMapSet x₀ (a x₀)) =
      ⟨a, rfl⟩ := by
    apply Subtype.ext
    exact ContinuousMap.ext (tHomeo_tIncl.{0} S x₀)
  have hf : LocalizationDegree.singMap f ≫ LocalizationDegree.singMap g =
      singPtMap (TopCat.ofHom a) x₀ := by
    rw [← LocalizationDegree.singMap_comp, hm, singPtMap_eq_singMap]
  letI : IsIso (LocalizationDegree.singMap g) :=
    singMap_homeomorph_isIso (tHomeo.{0} S x₀) (tBase.{0} S x₀) (a x₀) rfl
  have he : WJp p ((freeSpectrum 0).map (LocalizationDegree.singMap g)) :=
    MorphismProperty.of_isIso (WJp p) _
  apply (WJp p).of_postcomp ((freeSpectrum 0).map (LocalizationDegree.singMap f))
    ((freeSpectrum 0).map (LocalizationDegree.singMap g)) he
  rw [← Functor.map_comp, hf]
  exact generator_attachment_WJp (fun c : CellIdx.{0} S x₀ ↦ c.1)
    (cellAtt.{0} S x₀) p hS x₀

theorem stageIncl_WJp (p : ℕ) [Fact p.Prime]
    (hS : S ≤ StableAdams.ArithmeticFractureSquare.LocalizationCalculus.Spos p) (Y : PtSp.{0}) (r : ℕ) :
    WJp p ((freeSpectrum 0).map
      (LocalizationDegree.singMap ⟨stageIncl.{0} S Y r, stageIncl_base.{0} S Y r⟩)) :=
  tIncl_WJp S (stageSp.{0} S Y r).base p hS

end StableAdams.LocalizedTwoSphere.LocalizationStages
