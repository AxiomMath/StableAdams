module

import all StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ProductInclusion
public import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ProductInclusion
import Batteries.Tactic.OpenPrivate
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ProductInclusionLabel

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# Raw zero-support restriction of the positive analytic sphere insertion

The rigid retraction preserves the identity labels and the unit of the
regular comparison factor. It therefore lands at the selected vertex of
the actual zero-support nerve.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.FullDomain
open StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFull

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.PointNerve

open private analyticSphereProductIncl_obj from StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ProductInclusion

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- Forget every indicated sphere coordinate. The empty-coordinate tuple is unique. -/
def analyticSphereProductToEmpty : anSphXG fixedSN J S ⟶ anSphXG fixedSN J ∅ where
  app _s := TopCat.ofHom ⟨fun _ i => Fin.elim0 i, continuous_const⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => funext fun j => Fin.elim0 j

/-- The actual zero-support retraction in analytic nerve coordinates. -/
def analyticSphereRetrToEmptyTop : topDiag (anAct J S) ⟶ topDiag (anAct J ∅) :=
  (anRigTopIso J S).inv ≫ Functor.whiskerRight
    (retrSimpCoord fixedSN J (Finset.empty_subset S)).diagHom ptFunctor ≫ (anRigTopIso J ∅).hom

attribute [local semireducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag in
private theorem retr_objects (s : SimplexCategoryᵒᵖ) {T : Over SpecC}
    (y : T ⟶ (rigN fixedSN J S).obj s) :
    (y ≫ (retrSimpCoord fixedSN J (Finset.empty_subset S)).diagHom.app s) ≫ fst _ _ =
      y ≫ fst _ _ ≫ fixedSN.retr J s (Finset.empty_subset S) := by
  let Φ := retrCoord fixedSN J s (Finset.empty_subset S)
  have h := congrArg Prod.fst (Φ.nervePts_nerveFun y)
  change (y ≫ (retrSimpCoord fixedSN J (Finset.empty_subset S)).diagHom.app s) ≫ fst _ _ =
    (y ≫ fst _ _) ≫ fixedSN.retr J s (Finset.empty_subset S) at h
  exact h.trans (Category.assoc _ _ _)

attribute [local semireducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag in
private theorem nerve_object_point (s : SimplexCategoryᵒᵖ)
    (w : Pt ((rigN fixedSN J S).obj s).hom) :
    ptE _ (nervePtHomeo J S s w).1 = ptE _ w ≫ fst _ _ :=
  (congrArg (ptE _) (nervePtHomeo_fst J S s w)).trans (ptE_symm_apply _)

attribute [local semireducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag in
private theorem analyticSphereRetrToEmptyTop_regular_points (s : SimplexCategoryᵒᵖ)
    (w : Pt ((rigN fixedSN J S).obj s).hom) :
    (oisPtHomeo J ∅ s (nervePtHomeo J ∅ s
      (ptFunctor.map ((retrSimpCoord fixedSN J (Finset.empty_subset S)).diagHom.app s) w)).1).2 =
      (oisPtHomeo J S s (nervePtHomeo J S s w).1).2 := by
  funext k
  refine (oisPtHomeo_snd J ∅ s _ k).trans (Eq.trans ?_ (oisPtHomeo_snd J S s _ k).symm)
  refine congrArg (ptE _).symm ?_
  rw [nerve_object_point, nerve_object_point, ptE_ptFunctor_map, retr_objects]
  let x : 𝟙_ (Over SpecC) ⟶ fixedSN.OIS J s S := ptE _ w ≫ fst _ _
  let t := finπ (fun k => fixedSN.G (muI J (compEnum n k).1)) k
  let a := fixedSN.retr J s (Finset.empty_subset S)
  let b := fixedSN.cc J s (∅ : Finset (Fin n))
  change (x ≫ a) ≫ b ≫ t = x ≫ fixedSN.cc J s S ≫ t
  exact (Category.assoc x a (b ≫ t)).trans
    (congrArg (x ≫ ·) ((Category.assoc a b t).symm.trans
      (congrArg (· ≫ t) (retr_cc' fixedSN J s (Finset.empty_subset S)))))

private theorem analyticSphereRetrToEmptyTop_regular (s : SimplexCategoryᵒᵖ)
    (v : (topDiag (anAct J S)).obj s) :
    (oisPtHomeo J ∅ s (((analyticSphereRetrToEmptyTop J S).app s v).1)).2 =
      (oisPtHomeo J S s v.1).2 := by
  let w := (nervePtHomeo J S s).symm v
  have h := analyticSphereRetrToEmptyTop_regular_points J S s w
  rw [(nervePtHomeo J S s).apply_symm_apply v] at h
  exact h

private theorem analyticSphereRetrToEmptyTop_labels :
    analyticSphereRetrToEmptyTop J S ≫ (forgetCoord (anAct J ∅)).topDiagHom =
      (forgetCoord (anAct J S)).topDiagHom := by
  apply (cancel_epi (anRigTopIso J S).hom).mp
  simp only [analyticSphereRetrToEmptyTop, Category.assoc, Iso.hom_inv_id_assoc]
  exact labelTop_retr J (Finset.empty_subset S)

/-- Lowering the inserted sphere keeps exactly the empty-support unit object
and the identity labels. -/
theorem analyticSphereProductIncl_retr_top :
    analyticSphereProductIncl J S ≫ analyticSphereRetrToEmptyTop J S =
      analyticSphereProductToEmpty J S ≫ analyticSphereProductIncl J ∅ := by
  have hl := calc
    (analyticSphereProductIncl J S ≫ analyticSphereRetrToEmptyTop J S) ≫
        (forgetCoord (anAct J ∅)).topDiagHom =
      constBase (Pt (fixedSN.KI J).hom) (anSphXG fixedSN J S) := by
        rw [Category.assoc, analyticSphereRetrToEmptyTop_labels, analyticSphereProductIncl_label]
    _ = (analyticSphereProductToEmpty J S ≫ analyticSphereProductIncl J ∅) ≫
        (forgetCoord (anAct J ∅)).topDiagHom := by
        rw [Category.assoc, analyticSphereProductIncl_label]
        rfl
  apply NatTrans.ext
  funext s
  apply ConcreteCategory.hom_ext
  intro z
  let z' := (analyticSphereProductToEmpty J S).app s z
  change (analyticSphereRetrToEmptyTop J S).app s ((analyticSphereProductIncl J S).app s z) =
    (analyticSphereProductIncl J ∅).app s z'
  apply Prod.ext
  · apply (oisPtHomeo J ∅ s).injective
    apply Prod.ext
    · exact funext fun j => Fin.elim0 j
    · rw [analyticSphereRetrToEmptyTop_regular, analyticSphereProductIncl_obj,
        analyticSphereProductIncl_obj]
  · have he := ConcreteCategory.congr_hom (congrArg (fun f => f.app s) hl) z
    exact congrArg (fun p : PUnit × (Fin s.unop.len → Pt (fixedSN.KI J).hom) => p.2) he

end StableAdams.ArithmeticFractureSquare.PointNerve
