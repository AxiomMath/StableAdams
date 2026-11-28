module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.MatchingObject
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.Functor
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.BaseIso
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.RetractionFibration
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
import StableAdams.Tactic.Extensions

@[expose] public section

open Simplicial
open CategoryTheory Limits HomotopicalAlgebra StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Reedy
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.TopModel
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.RigidSubsetReedyRealization
attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable {n : ℕ} (F : Rig n ⥤ SSet.{u})

instance realizedGenerated (U : Rig n) :
    Topology.IsGeneratedBy StableAdams.ArithmeticFractureSquare.CompactTest.tests.{u} ((F ⋙ SSet.toTop).obj U) :=
  (StableAdams.ArithmeticFractureSquare.CompactTest.isGeneratedBy_iff_uCompactlyGeneratedSpace _).2
    (inferInstanceAs (UCompactlyGeneratedSpace.{u} |F.obj U|))

instance realizedT2 (U : Rig n) :
    T2Space (cgwhToTop.obj ((F ⋙ realCGWH).obj U)) :=
  inferInstanceAs (T2Space |F.obj U|)

def realizationMatchingComparison (S : Rig n) :
    realCGWH.obj (matchF rR F S) ⟶ matchF rR (F ⋙ realCGWH) S :=
  limit.post (matchDiag rR (le_refl (rR.deg S)) ⋙ StableAdams.SectionedFibrationClassification.Reedy.restr rR F _) realCGWH

instance realizationMatchingComparison_isIso (S : Rig n) :
    IsIso (realizationMatchingComparison F S) := by
  dsimp only [realizationMatchingComparison]
  infer_instance

theorem realizationMatchingComparison_map (S : Rig n) :
    realCGWH.map (matchMap rR F S) ≫ realizationMatchingComparison F S =
      matchMap rR (F ⋙ realCGWH) S := by
  apply matching_hom_ext rR _ le_rfl
  intro a
  rw [Category.assoc, show realizationMatchingComparison F S ≫
      matchπ rR (StableAdams.SectionedFibrationClassification.Reedy.restr rR (F ⋙ realCGWH) _) le_rfl a =
        realCGWH.map (matchπ rR (StableAdams.SectionedFibrationClassification.Reedy.restr rR F _) le_rfl a)
      from limit.post_π _ _ a,
    ← realCGWH.map_comp, matchMap_matchπ, matchMap_matchπ]
  rfl

def realizedMatchingIso (S : Rig n) :
    realCGWH.obj (matchF rR F S) ≅ matchingTupleC (F ⋙ realCGWH) S :=
  asIso (realizationMatchingComparison F S) ≪≫ matchingTupleIso (F ⋙ realCGWH) S

theorem realizedMatchingIso_map (S : Rig n) :
    (SSet.toTop.map (matchMap rR F S) ≫ cgwhToTop.map (realizedMatchingIso F S).hom).hom =
      mS (F ⋙ SSet.toTop) S := by
  ext x
  have hc := congrArg (fun f : realCGWH.obj (F.obj S) ⟶ matchF rR (F ⋙ realCGWH) S => cgwhToTop.map f x) (realizationMatchingComparison_map F S)
  change matchingTupleHomeo (F ⋙ realCGWH) S
    (cgwhToTop.map (realizationMatchingComparison F S)
      (SSet.toTop.map (matchMap rR F S) x)) = _
  rw [show cgwhToTop.map (realizationMatchingComparison F S)
      (SSet.toTop.map (matchMap rR F S) x) =
        cgwhToTop.map (matchMap rR (F ⋙ realCGWH) S) x from hc]
  exact matchingTupleHomeo_map (F ⋙ realCGWH) S x

theorem realized_reedy_serre
    (h : Reedy.reedyFib (r := rsReedy n) (C := SSet.{u}) (terminal.from F)) :
    IsReedyFibrant (F ⋙ SSet.toTop) := by
  intro S
  haveI : Fibration (matchMap rR F S) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 (matchMap_rlp_of_reedyFib F h S)
  have hs := FiniteMatchingRealization.serre_post_iso
    (SSet.toTop.map (matchMap rR F S))
    (cgwhToTop.mapIso (realizedMatchingIso F S))
    (FiniteMatchingRealization.realization_serre _)
  change IsSerreFibration (SSet.toTop.map (matchMap rR F S) ≫
    cgwhToTop.map (realizedMatchingIso F S).hom).hom at hs
  rw [realizedMatchingIso_map] at hs
  exact hs

theorem RF_realized_reedy_serre (A : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RigSObj.{u}) (n : ℕ)
    (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) :
    IsReedyFibrant ((RF.obj A).X.sec n I ⋙ SSet.toTop) :=
  realized_reedy_serre _ (R_isRigidReedyReplacement.reedy_fibrant A n I)

theorem realized_projection_serre (S : Rig n)
    (h : SSet.modelCategoryQuillen.J.rlp (F.map (retr0 S))) :
    IsSerreFibration (pr (F ⋙ SSet.toTop) S) := by
  letI : Fibration (F.map (retr0 S)) := (SSet.modelCategoryQuillen.fibration_iff _).2 h
  exact FiniteMatchingRealization.realization_serre _

end StableAdams.RigidSubsetReedyRealization
