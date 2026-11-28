module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingCone.Basic
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.TensorInvariance
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.ModelCategory
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory
open PtSSet StableAdams.SequentialMappingCone.SequentialCone

set_option backward.isDefEq.respectTransparency false

universe u
noncomputable section

namespace StableAdams.TwoEdgeCircle

attribute [local instance] PointedSimplicialSetModel.PointedModel.categoryWithWeakEquivalences
  PointedSimplicialSetModel.PointedModel.categoryWithFibrations PointedSimplicialSetModel.PointedModel.categoryWithCofibrations
  PointedSimplicialSetModel.PointedModel.modelCategory

theorem smash_mono_weak (A : PtSSet.{u}) {K L : PtSSet.{u}} (f : K ⟶ L)
    (hf : Mono (toSSet.map f)) (hw : SSetW.IsWeakEquivalence (toSSet.map f)) :
    SSetW.IsWeakEquivalence (toSSet.map (smashMap (𝟙 A) f)) := by
  have hi : Mono (toSSet.map (fromPt A)) := by
    rw [NatTrans.mono_iff_mono_app]
    intro k
    rw [CategoryTheory.mono_iff_injective]
    intro x y _
    exact Subsingleton.elim (α := PUnit) x y
  have h := (PointedSimplicialSetModel.PointedModel.smashPP_cofibration (fromPt A) f hi hf).2 (Or.inr hw)
  have : IsIso (smashMap (𝟙 pt) f) :=
    StablePushoutMayerVietoris.isIso_of_subsingleton _ (StablePushoutMayerVietoris.smash_pt_subsingleton _)
      (StablePushoutMayerVietoris.smash_pt_subsingleton _)
  rw [← PointedSimplicialSetModel.PointedModel.inl_smashPP (fromPt A) f, Functor.map_comp]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp h

theorem smash_weak (A : PtSSet.{u}) {K L : PtSSet.{u}} (f : K ⟶ L)
    (hf : SSetW.IsWeakEquivalence (toSSet.map f)) :
    SSetW.IsWeakEquivalence (toSSet.map (smashMap (𝟙 A) f)) := by
  let : IsCofibrant K := PointedSimplicialSetModel.PointedModel.isCofibrant K
  let : IsCofibrant L := PointedSimplicialSetModel.PointedModel.isCofibrant L
  let : WeakEquivalence f := (weakEquivalence_iff f).2 hf
  let h : CofibrantBrownFactorization f := Classical.arbitrary _
  let F := smashLeft A ⋙ toSSet
  have hi : SSetW.IsWeakEquivalence (F.map h.i) :=
    smash_mono_weak A h.i
      ((cofibration_iff h.i).1 inferInstance)
      ((weakEquivalence_iff h.i).1 inferInstance)
  have hs : SSetW.IsWeakEquivalence (F.map h.s) :=
    smash_mono_weak A h.s
      ((cofibration_iff h.s).1 inferInstance)
      ((weakEquivalence_iff h.s).1 inferInstance)
  have hp : SSetW.IsWeakEquivalence (F.map h.p) := by
    apply hs.of_comp_right
    rw [← F.map_comp, h.s_p, F.map_id]
    exact SSetW.isWeakEquivalence_id _
  change SSetW.IsWeakEquivalence (F.map f)
  rw [← h.fac, F.map_comp]
  exact hi.comp hp

theorem externalMap_level_weak (E : Spectrum.{u}) {K L : PtSSet.{u}} (f : K ⟶ L)
    (hf : SSetW.IsWeakEquivalence (toSSet.map f)) :
    Spectrum.IsLevelWeakEquivalence (externalMap (𝟙 E) f) :=
  fun n ↦ smash_weak (E.E n) f hf

theorem externalMap_stable_weak (E : Spectrum.{u}) {K L : PtSSet.{u}} (f : K ⟶ L)
    (hf : SSetW.IsWeakEquivalence (toSSet.map f)) :
    Spectrum.IsStableWeakEquivalence (externalMap (𝟙 E) f) :=
  RelativeCategoryHammocks.levelWeak_le_stableWeak (externalMap_level_weak E f hf)

end StableAdams.TwoEdgeCircle
