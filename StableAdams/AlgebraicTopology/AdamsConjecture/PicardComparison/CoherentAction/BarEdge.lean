module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.EdgeFamily.OffBaseInjective
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.EdgeFamily

@[expose] public section

open CategoryTheory Simplicial Opposite Topology SimplicialCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SmashingLocalization StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.HamEnrU
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.Binerve StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
attribute [local instance] symSimplicial
open private labelTop labelSing raw LabelMap from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
open private read_edge from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.EdgeFamily.OffBaseInjective
variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

omit [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)] in
private theorem edgeInterval (m q : ℕ) (s : (TopCat.toSSet.obj (labelTop X m)) _⦋q⦌)
    (α : (Δ[1] : SSet.{1}) _⦋q⦌) {i j : Fin (q+1)} (f : i ⟶ j) :
    nativeMayRankIntervalLabel X ((selfEqRankMonoidBarEdgeFamily X (m+1)).app _ (s,α)) f =
      if (SSet.stdSimplex.objEquiv α).toOrderHom i = (SSet.stdSimplex.objEquiv α).toOrderHom j
      then ContinuousMap.const _ 1 else (labelTop X m).toSSetObjEquivSet _ s := by
  apply ContinuousMap.ext
  intro z
  have h := read_edge X (m+1) s α z i j (leOfHom f)
  split <;> rename_i he
  · exact h.trans (ite_eq_left he)
  · exact h.trans (ite_eq_right he)

theorem nativeMayRawRankAction_edgeDiagonal {m q : ℕ} {label : LabelMap X m}
    (laws : NativeMayRawRankLabelLaws X m label) (s : (TopCat.toSSet.obj (labelTop X m)) _⦋q⦌)
    (α : (Δ[1] : SSet.{1}) _⦋q⦌) {i j : Fin (q+1)} (f : i ⟶ j) :
    ((nativeMayRawRankActionDiagonal laws).app _ ((selfEqRankMonoidBarEdgeFamily X (m+1)).app _ (s,α))).map f =
      if (SSet.stdSimplex.objEquiv α).toOrderHom i = (SSet.stdSimplex.objEquiv α).toOrderHom j
      then lid q (raw X m) else label.app _ s := by
  change label.app _ (labelSing X m q _) = _
  rw [edgeInterval]
  split
  · exact laws.map_one q
  · exact congrArg (label.app _) (((labelTop X m).toSSetObjEquivSet _).symm_apply_apply s)

theorem nativeMayRawRankAction_edgeRead {m q : ℕ} {label : LabelMap X m}
    (laws : NativeMayRawRankLabelLaws X m label) (s : (TopCat.toSSet.obj (labelTop X m)) _⦋q⦌)
    (α : (Δ[1] : SSet.{1}) _⦋q⦌)
    (F : ComposableArrows (Lvl (ULiftEnr NativeCofSpectrum) q) q)
    (ho : ∀ i, F.obj i = ⟨raw X m⟩)
    (hm : ∀ {i j} (f : i ⟶ j), HEq (F.map f)
      (show (⟨raw X m⟩ : Lvl (ULiftEnr NativeCofSpectrum) q) ⟶ ⟨raw X m⟩ from
        if (SSet.stdSimplex.objEquiv α).toOrderHom i = (SSet.stdSimplex.objEquiv α).toOrderHom j
        then lid q (raw X m) else label.app _ s)) :
    (nativeMayRawRankActionOfLabel laws).app _ ((selfEqRankMonoidBarEdgeFamily X (m+1)).app _ (s,α)) =
      CoherentNerveUniverseLift.lowerF (FreeChain.eta.app (op ⦋q⦌) F) := by
  rw [nativeMayRawRankActionOfLabel_app]
  congr 2
  refine Functor.hext (fun i => (ho i).symm) fun i j f => ?_
  exact (heq_of_eq (nativeMayRawRankAction_edgeDiagonal X laws s α f)).trans (hm f).symm

end StableAdams.EvenPicardSpectrum.MayRectification
