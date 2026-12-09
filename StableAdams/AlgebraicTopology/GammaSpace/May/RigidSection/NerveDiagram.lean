module

public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.Nerve
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# The forward rigid sections as a functor on the rigid subset category

In the forward model (no inversion), for
continuous fixed-smash action data `P` and a grade `I`, a morphism `f : S ⟶ T` of the rigid
subset category `𝓕(A)` (a pointed support `U ⊆ S ∩ T`) acts on the forward rigid sections by the
reset `r_U`, on objects and on total arrows:

* `rigMap f : fwdRigidK P I S ⥤ fwdRigidK P I T` (continuous internal functor); `rigMap_id`, `rigMap_comp`;
* **`rigidNerveDiagram P I : RigidSubset A a₀ ⥤ (SimplexCategoryᵒᵖ ⥤ TopCat)`**, `S ↦ N 𝓜_I^S(A)`;
* retractions (`RigidSubset.retr`) act by lowering (`rigMap_retr`).
-/

noncomputable section

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.FixedSmashData StableAdams.SectionedFibrationClassification.KBar
  StableAdams.ConnectiveComplexKTheory.ForwardMay.KSub

universe u

namespace StableAdams.ConnectiveComplexKTheory.ForwardMay

variable {P : FixedSmashData.{u}} {A : Type} [DecidableEq A] [Fintype A] {a₀ : A} {I : NatGrade A a₀}

omit [Fintype A] in
theorem resetFwd_supp_mem {S T : RigidSubset A a₀} (f : S ⟶ T) (a : FwdOb P I) :
    resetFwd (suppRS f) a ∈ fwdSet P I T := by
  change resetFwd T (resetFwd (suppRS f) a) = resetFwd (suppRS f) a
  rw [resetFwd_resetFwd, rInter_of_subset f.le_tgt]

variable (P I) in
/-- **The action of a rigid morphism** `f : S ⟶ T` (support `U`): the reset `r_U`. -/
def rigMap {S T : RigidSubset A a₀} (f : S ⟶ T) : KArrowFunctor (fwdRigidK P I S) (fwdRigidK P I T) :=
  restrictF (resetFwdK P I (suppRS f)) _ _ _ _ fun a _ => resetFwd_supp_mem f a

theorem rigMap_id (S : RigidSubset A a₀) : rigMap P I (𝟙 S) = idF _ :=
  kfext (fun a => Subtype.ext a.2) fun f => Subtype.ext (resetMor_of_fixed S f.1 f.2.1 f.2.2)

theorem rigMap_comp {S T W : RigidSubset A a₀} (f : S ⟶ T) (g : T ⟶ W) :
    rigMap P I (f ≫ g) = compK (rigMap P I f) (rigMap P I g) := by
  refine kfext (fun a => Subtype.ext ?_) fun h => Subtype.ext ?_
  · exact (congrArg (fun U => resetFwd U (show fwdSet P I S from a).1)
      (RigidSubset.ext (Finset.inter_comm _ _) : suppRS (f ≫ g) = rInter (suppRS g) (suppRS f))).trans
      (resetFwd_resetFwd _ _ _).symm
  · exact (congrArg (fun U => resetMor U (show subMorK (fwdK P I) (fwdSet P I S) from h).1)
      (RigidSubset.ext (Finset.inter_comm _ _) : suppRS (f ≫ g) = rInter (suppRS g) (suppRS f))).trans
      (resetMor_resetMor _ _ _).symm

variable (P I) in
/-- **The rigid nerve diagram** `S ↦ N 𝓜_I^S(A)` on the rigid subset category. -/
def rigidNerveDiagram : RigidSubset A a₀ ⥤ (SimplexCategoryᵒᵖ ⥤ TopCat.{u}) where
  obj S := (fwdRigidK P I S).internalNerve
  map f := (rigMap P I f).nerveMap
  map_id S := by rw [rigMap_id]; rfl
  map_comp f g := by rw [rigMap_comp]; rfl

/-- Retractions act by lowering (on the rigid section of the larger subset). -/
theorem rigMap_retr {S T : RigidSubset A a₀} (h : T.carrier ⊆ S.carrier) (a : (fwdRigidK P I S).Ob) :
    ((rigMap P I (RigidSubset.retr h)).obMap a).1 = resetFwd T a.1 := rfl

end StableAdams.ConnectiveComplexKTheory.ForwardMay
