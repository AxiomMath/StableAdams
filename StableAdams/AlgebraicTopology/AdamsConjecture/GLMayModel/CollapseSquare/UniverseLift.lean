module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.CollapseSquare.CollapseQuotient
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.ULift
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.RightProper.AnodynePullbackClosure
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Clause (3) commutes with the universe lift of sectioned diagrams

For a sectioned diagram `F : RS m ⥤ SSet.{0}` and collapsing data `D : C3Data d I U F`:

* `C3Data.ulift D : C3Data d I U (F ⋙ SSet.uliftFunctor.{1, 0})` (every field lifted);
* `fUnionUIso`: the collapse union of `F ⋙ uliftFunctor` is the lift of the collapse union (`mem_fUnion_ulift`);
* `isPushout_ulift_fQuot`, `quotU`: the collapse quotient of the lifted diagram is the lift of the collapse
  quotient (`SSet.uliftFunctor` preserves pushouts), compatibly with `fPd` and `fQuotProj`;
* **`C3HC_ulift_iff`**: `C3HC D.ulift ↔ C3HC D` (with `isHC_ulift_iff`).
-/

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
  StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable {m n : ℕ} {d : FinPt.of m ⟶ FinPt.of n} {I : Vec m} {U : RS m} {F : RS m ⥤ SSet.{0}}

abbrev UF : SSet.{0} ⥤ SSet.{1} := SSet.uliftFunctor.{1, 0}

/-- **The universe lift of collapsing data.** -/
def C3Data.ulift (D : C3Data d I U F) : C3Data d I U (F ⋙ UF) where
  E := UF.obj D.E
  B' := UF.obj D.B'
  L := UF.map D.L
  L0 := UF.map D.L0
  σ := UF.map D.σ
  ρ := UF.map D.ρ
  hcoll := ⟨by
      change UF.map (fzsec U F) ≫ UF.map D.L = UF.map D.L0 ≫ UF.map D.σ
      rw [← Functor.map_comp, ← Functor.map_comp, D.hcoll.1],
    fun T hT => by
      change UF.map (F.map (incl hT.1.1)) ≫ UF.map D.L =
        UF.map (F.map (retr (zeroRS_le m T))) ≫ UF.map D.L0 ≫ UF.map D.σ
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, D.hcoll.2 T hT]⟩
  hσρ := by rw [← Functor.map_comp, D.hσρ, CategoryTheory.Functor.map_id]
  hL := by
    change UF.map D.L ≫ UF.map D.ρ = UF.map (fretr U F) ≫ UF.map D.L0
    rw [← Functor.map_comp, ← Functor.map_comp, D.hL]

theorem mem_range_ulift {X Y : SSet.{0}} (g : X ⟶ Y) {k : SimplexCategoryᵒᵖ} (x : (UF.obj Y).obj k) :
    x ∈ (SSet.Subcomplex.range (UF.map g)).obj k ↔ x.down ∈ (SSet.Subcomplex.range g).obj k :=
  ⟨fun ⟨y, hy⟩ => ⟨y.down, by rw [← hy]; rfl⟩, fun ⟨y, hy⟩ => ⟨ULift.up y, by
    change ULift.up (g.app k y) = x
    exact congrArg ULift.up hy⟩⟩

variable (d I U F) in
theorem mem_fUnion_ulift {k : SimplexCategoryᵒᵖ} (x : ((F ⋙ UF).obj U).obj k) :
    x ∈ (fUnion d I U (F ⋙ UF)).obj k ↔ x.down ∈ (fUnion d I U F).obj k := by
  change x ∈ (SSet.Subcomplex.range (UF.map (fzsec U F))).obj k ∪
      (⨆ T : {T : RS m // T ∈ rCollapse d I U}, SSet.Subcomplex.range (UF.map (F.map (incl T.2.1.1)))).obj k ↔
    x.down ∈ (SSet.Subcomplex.range (fzsec U F)).obj k ∪
      (⨆ T : {T : RS m // T ∈ rCollapse d I U}, SSet.Subcomplex.range (F.map (incl T.2.1.1))).obj k
  rw [Set.mem_union, Set.mem_union, CategoryTheory.Subfunctor.iSup_obj, CategoryTheory.Subfunctor.iSup_obj,
    Set.mem_iUnion, Set.mem_iUnion, mem_range_ulift]
  exact or_congr Iff.rfl (exists_congr fun T => mem_range_ulift _ x)

variable (d I U F) in
/-- The collapse union of the lifted diagram is the lift of the collapse union. -/
def fUnionUIso : (fUnion d I U (F ⋙ UF) : SSet.{1}) ≅ UF.obj (fUnion d I U F : SSet.{0}) where
  hom := { app := fun _ => TypeCat.ofHom fun x => ULift.up ⟨x.1.down, (mem_fUnion_ulift d I U F x.1).1 x.2⟩
           naturality := fun _ _ _ => rfl }
  inv := { app := fun _ => TypeCat.ofHom fun x => ⟨ULift.up x.down.1, (mem_fUnion_ulift d I U F _).2 x.down.2⟩
           naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

variable (d I U F) in
theorem isPushout_ulift_fQuot :
    IsPushout (fUnion d I U (F ⋙ UF)).ι (fUnionRetr d I U (F ⋙ UF)) (UF.map (fQuotMap d I U F))
      (UF.map (fQuotSec d I U F)) := by
  have h := UF.map_isPushout (IsPushout.of_hasPushout (fUnion d I U F).ι (fUnionRetr d I U F))
  exact IsPushout.of_iso h (fUnionUIso d I U F).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by rw [Iso.refl_hom, Category.comp_id]; rfl) (by rw [Iso.refl_hom, Category.comp_id]; rfl)
    (by simp) (by simp)

variable (d I U F) in
/-- The comparison `fQuot (F ⋙ ulift) ⟶ ulift (fQuot F)`, an isomorphism. -/
def quotU : fQuot d I U (F ⋙ UF) ⟶ UF.obj (fQuot d I U F) := (isPushout_ulift_fQuot d I U F).isoPushout.inv

instance : IsIso (quotU d I U F) := by unfold quotU; infer_instance

theorem quotMap_quotU : fQuotMap d I U (F ⋙ UF) ≫ quotU d I U F = UF.map (fQuotMap d I U F) :=
  (isPushout_ulift_fQuot d I U F).inl_isoPushout_inv

theorem quotSec_quotU : fQuotSec d I U (F ⋙ UF) ≫ quotU d I U F = UF.map (fQuotSec d I U F) :=
  (isPushout_ulift_fQuot d I U F).inr_isoPushout_inv

theorem quotU_fPd (D : C3Data d I U F) :
    quotU d I U F ≫ UF.map (fPd d I U D.hcoll) = fPd d I U D.ulift.hcoll := by
  refine pushout.hom_ext ?_ ?_
  · rw [← Category.assoc, quotMap_quotU, ← Functor.map_comp, quotMap_fPd]
    exact (quotMap_fPd d I U D.ulift.hcoll).symm
  · rw [← Category.assoc, quotSec_quotU, ← Functor.map_comp, quotSec_fPd, Functor.map_comp]
    exact (quotSec_fPd d I U D.ulift.hcoll).symm

theorem quotU_proj :
    quotU d I U F ≫ UF.map (fQuotProj d I U F) = fQuotProj d I U (F ⋙ UF) := by
  refine pushout.hom_ext ?_ ?_
  · rw [← Category.assoc, quotMap_quotU, ← Functor.map_comp, fQuotMap_proj, fQuotMap_proj]; rfl
  · rw [← Category.assoc, quotSec_quotU, ← Functor.map_comp]
    have e : fQuotSec d I U F ≫ fQuotProj d I U F = 𝟙 _ := pushout.inr_desc _ _ _
    have e' : fQuotSec d I U (F ⋙ UF) ≫ fQuotProj d I U (F ⋙ UF) = 𝟙 _ := pushout.inr_desc _ _ _
    rw [e, e', CategoryTheory.Functor.map_id]; rfl

/-- **Clause (3) commutes with the universe lift.** -/
theorem C3HC_ulift_iff (D : C3Data d I U F) : C3HC D.ulift ↔ C3HC D := by
  refine (StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence _ _ _ _ _ _ _ _ _
    (ulift_w _ _ _ _ (fPd_proj d I U D.hcoll D.ρ D.hσρ D.hL)) (𝟙 _) (𝟙 _) (𝟙 _) (quotU d I U F)
    (Category.comp_id _) (Category.comp_id _) ((Category.comp_id _).trans (quotU_fPd D).symm)
    ((Category.comp_id _).trans (quotU_proj).symm)
    (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _) (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _)
    (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _) (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _)).trans ?_
  exact isHC_ulift_iff _ _ _ _ _

end StableAdams.SectionedFibrationClassification.FracQ
