module

public import StableAdams.AlgebraicTopology.BarConstruction.TopologicalMonoid.LoopSpace.Projection
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.DeformationRetract
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Topology
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.CBar.KB StableAdams.SectionedFibrationClassification.CBar.KCorr

universe u

namespace StableAdams.LocalizedTwoSphere.PositiveBar

variable (G : Type u) [TopologicalSpace G] [Monoid G]
  (hmul : KContinuous₂ (fun a b : G => a * b))

def dropRegularPoint : KCorrData (diagonalRegular G hmul) (pointAction G)
    (rightRegular hmul) (pointAction G) where
  φ p := p.1
  ψ _ g := g
  Q _ y := y
  continuous_φ := continuous_fst
  continuous_ψ := continuous_snd.comp continuous_kspace_val
  continuous_Q := continuous_snd.comp continuous_kspace_val
  endpoint _ _ := rfl
  label_one _ := rfl
  cocycle _ _ _ := rfl
  lastFace _ _ _ := rfl

def addRegularPoint : KCorrData (rightRegular hmul) (pointAction G)
    (diagonalRegular G hmul) (pointAction G) where
  φ g := (g,PUnit.unit)
  ψ _ g := g
  Q _ y := y
  continuous_φ := continuous_id.prodMk continuous_const
  continuous_ψ := continuous_snd.comp continuous_kspace_val
  continuous_Q := continuous_snd.comp continuous_kspace_val
  endpoint _ _ := rfl
  label_one _ := rfl
  cocycle _ _ _ := rfl
  lastFace _ _ _ := rfl

theorem drop_add_regular :
    (dropRegularPoint G hmul).functor.comp (addRegularPoint G hmul).functor =
      KArrowFunctor.id _ := by
  apply KRightAction.KArrowFunctor_ext
  · funext p
    change (((p.1.1,PUnit.unit),p.2) : (G × PUnit.{u+1}) × PUnit.{u+1}) = p
    exact Prod.ext (Prod.ext rfl (Subsingleton.elim _ _)) rfl
  · funext p
    change (((p.1.1,PUnit.unit),p.2.1,p.2.2) :
      (G × PUnit.{u+1}) × (G × PUnit.{u+1})) = p
    exact Prod.ext (Prod.ext rfl (Subsingleton.elim _ _)) rfl

theorem add_drop_regular :
    (addRegularPoint G hmul).functor.comp (dropRegularPoint G hmul).functor =
      KArrowFunctor.id _ := by
  apply KRightAction.KArrowFunctor_ext <;> rfl

def regularTotalIso : regularTotal G hmul ≅ (pointBar hmul).singNerve where
  hom := (dropRegularPoint G hmul).functor.singNerveMap
  inv := (addRegularPoint G hmul).functor.singNerveMap
  hom_inv_id := by
    rw [← KArrowFunctor.singNerveMap_comp,drop_add_regular,KArrowFunctor.singNerveMap_id]
  inv_hom_id := by
    rw [← KArrowFunctor.singNerveMap_comp,add_drop_regular,KArrowFunctor.singNerveMap_id]

def regularAugmentation : regularTotal G hmul ⟶ TopCat.toSSet.obj (TopCat.of PUnit.{u+1}) :=
  (regularTotalIso G hmul).hom ≫ ptBarAug hmul

theorem regularAugmentation_weak : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (regularAugmentation G hmul) :=
  (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso (regularTotalIso G hmul).hom).comp
    (StableAdams.SectionedFibrationClassification.singular_regular_monoid_bar_weak.2 hmul).1

def dropBasePoint : KArrowFunctor ((pointRight G hmul).twoSidedCat (pointAction G))
    (barCategory G hmul) where
  obMap _ := PUnit.unit
  morMap p := (PUnit.unit,(show PUnit.{u+1} × (G × PUnit.{u+1}) from p).2.1)
  continuous_obMap := continuous_const
  continuous_morMap := (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff
    (KSpace (PUnit.{u+1} × (G × PUnit.{u+1}))) (PUnit.{u+1} × G) _).1
      (continuous_const.prodMk (continuous_fst.comp (continuous_snd.comp continuous_kspace_val)))
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

def addBasePoint : KArrowFunctor (barCategory G hmul)
    ((pointRight G hmul).twoSidedCat (pointAction G)) where
  obMap _ := (PUnit.unit,PUnit.unit)
  morMap p := (PUnit.unit,(show PUnit.{u+1} × G from p).2,PUnit.unit)
  continuous_obMap := continuous_const
  continuous_morMap := (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff
    (KSpace (PUnit.{u+1} × G)) (PUnit.{u+1} × (G × PUnit.{u+1})) _).1
      (continuous_const.prodMk ((continuous_snd.comp continuous_kspace_val).prodMk continuous_const))
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

theorem drop_add_base :
    (dropBasePoint G hmul).comp (addBasePoint G hmul) = KArrowFunctor.id _ := by
  apply KRightAction.KArrowFunctor_ext
  · funext p
    change ((PUnit.unit,PUnit.unit) : PUnit.{u+1} × PUnit.{u+1}) = p
    exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  · funext p
    change ((PUnit.unit,p.2.1,PUnit.unit) : PUnit.{u+1} × (G × PUnit.{u+1})) = p
    exact Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (Subsingleton.elim _ _))

theorem add_drop_base :
    (addBasePoint G hmul).comp (dropBasePoint G hmul) = KArrowFunctor.id _ := by
  apply KRightAction.KArrowFunctor_ext
  · funext p
    change (PUnit.unit : PUnit.{u+1}) = p
    exact Subsingleton.elim _ _
  · funext p
    change ((PUnit.unit,p.2) : PUnit.{u+1} × G) = p
    exact Prod.ext (Subsingleton.elim _ _) rfl

def regularBaseIso : regularBase G hmul ≅ singularBar G hmul where
  hom := (dropBasePoint G hmul).singNerveMap
  inv := (addBasePoint G hmul).singNerveMap
  hom_inv_id := by
    rw [← KArrowFunctor.singNerveMap_comp,drop_add_base,KArrowFunctor.singNerveMap_id]
  inv_hom_id := by
    rw [← KArrowFunctor.singNerveMap_comp,add_drop_base,KArrowFunctor.singNerveMap_id]

theorem regular_contraction_positive_label (g : G) :
    ((ptContraction hmul).app (show (pointBar hmul).Ob from (g,PUnit.unit)) :
      G × (G × PUnit.{u+1})).2.1 = g := rfl

end StableAdams.LocalizedTwoSphere.PositiveBar
