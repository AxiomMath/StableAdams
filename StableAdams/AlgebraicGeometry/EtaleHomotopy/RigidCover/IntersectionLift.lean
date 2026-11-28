module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.Pullback
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pointed lifts into intersections of pulled-back rigid covers

Let `B` be locally noetherian with maps `f₁ : B ⟶ T₁`, `f₂ : B ⟶ T₂` and rigid covers `A₁` of
`T₁`, `A₂` of `T₂`. A pointed preconnected scheme `(W, w)` with `g : W ⟶ B` lifts into the
neighbourhood of `x = w ≫ g` of the common refinement `f₁^*A₁ ∩ f₂^*A₂` as soon as `g ≫ fᵢ`
lifts pointedly into `(Aᵢ)_{x ≫ fᵢ}`. This is the summandwise form of the rigid product of
[Fri82, Def. 4.2].
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.RigidCover

variable {Ω : Type u} [Field Ω] {B T₁ T₂ W : Scheme.{u}} [IsLocallyNoetherian B]
  [PreconnectedSpace W]

/-- A pointed lift into a pulled-back neighbourhood. -/
noncomputable def pbLift (f : B ⟶ T₁) (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω T₁) (g : W ⟶ B)
    (w : Spec (.of Ω) ⟶ W) (x : Spec (.of Ω) ⟶ B) (hx : w ≫ g = x)
    (g₁ : W ⟶ (A.nbhd (x ≫ f)).U) (hg₁ : g₁ ≫ (A.nbhd (x ≫ f)).p = g ≫ f)
    (hw₁ : w ≫ g₁ = (A.nbhd (x ≫ f)).u) : W ⟶ ((pullbackCover f A).nbhd x).U :=
  compNbhdLift (pullback.fst f (A.nbhd (x ≫ f)).p)
    (pullback.lift x (A.nbhd (x ≫ f)).u (by simp)) x (pullback.lift_fst _ _ _)
    (pullback.lift g g₁ hg₁.symm) w (by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hx]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hw₁])

section

variable (f : B ⟶ T₁) (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω T₁) (g : W ⟶ B) (w : Spec (.of Ω) ⟶ W)
  (x : Spec (.of Ω) ⟶ B) (hx : w ≫ g = x) (g₁ : W ⟶ (A.nbhd (x ≫ f)).U)
  (hg₁ : g₁ ≫ (A.nbhd (x ≫ f)).p = g ≫ f) (hw₁ : w ≫ g₁ = (A.nbhd (x ≫ f)).u)

@[reassoc]
lemma pbLift_p : pbLift f A g w x hx g₁ hg₁ hw₁ ≫ ((pullbackCover f A).nbhd x).p = g := by
  exact (compNbhdLift_fac_assoc _ _ _ _ _ _ _ _).trans (pullback.lift_fst _ _ _)

lemma pbLift_pt : w ≫ pbLift f A g w x hx g₁ hg₁ hw₁ = ((pullbackCover f A).nbhd x).u :=
  pt_compNbhdLift _ _ _ _ _ _ _

end

/-- **A pointed lift into the intersection of two pulled-back rigid covers.** -/
noncomputable def interLift (f₁ : B ⟶ T₁) (f₂ : B ⟶ T₂) (A₁ : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω T₁)
    (A₂ : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω T₂) (g : W ⟶ B) (w : Spec (.of Ω) ⟶ W)
    (x : Spec (.of Ω) ⟶ B) (hx : w ≫ g = x)
    (g₁ : W ⟶ (A₁.nbhd (x ≫ f₁)).U) (hg₁ : g₁ ≫ (A₁.nbhd (x ≫ f₁)).p = g ≫ f₁)
    (hw₁ : w ≫ g₁ = (A₁.nbhd (x ≫ f₁)).u)
    (g₂ : W ⟶ (A₂.nbhd (x ≫ f₂)).U) (hg₂ : g₂ ≫ (A₂.nbhd (x ≫ f₂)).p = g ≫ f₂)
    (hw₂ : w ≫ g₂ = (A₂.nbhd (x ≫ f₂)).u) :
    W ⟶ ((inter (pullbackCover f₁ A₁) (pullbackCover f₂ A₂)).nbhd x).U :=
  compNbhdLift
    (pullback.fst ((pullbackCover f₁ A₁).nbhd x).p ((pullbackCover f₂ A₂).nbhd x).p ≫
      ((pullbackCover f₁ A₁).nbhd x).p)
    (pullback.lift ((pullbackCover f₁ A₁).nbhd x).u ((pullbackCover f₂ A₂).nbhd x).u (by simp)) x
    (by rw [pullback.lift_fst_assoc, SepEtaleNbhd.fac])
    (pullback.lift (pbLift f₁ A₁ g w x hx g₁ hg₁ hw₁) (pbLift f₂ A₂ g w x hx g₂ hg₂ hw₂)
      (by rw [pbLift_p, pbLift_p])) w (by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, pbLift_pt]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pbLift_pt])

section

variable (f₁ : B ⟶ T₁) (f₂ : B ⟶ T₂) (A₁ : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω T₁)
  (A₂ : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω T₂) (g : W ⟶ B) (w : Spec (.of Ω) ⟶ W)
  (x : Spec (.of Ω) ⟶ B) (hx : w ≫ g = x)
  (g₁ : W ⟶ (A₁.nbhd (x ≫ f₁)).U) (hg₁ : g₁ ≫ (A₁.nbhd (x ≫ f₁)).p = g ≫ f₁)
  (hw₁ : w ≫ g₁ = (A₁.nbhd (x ≫ f₁)).u)
  (g₂ : W ⟶ (A₂.nbhd (x ≫ f₂)).U) (hg₂ : g₂ ≫ (A₂.nbhd (x ≫ f₂)).p = g ≫ f₂)
  (hw₂ : w ≫ g₂ = (A₂.nbhd (x ≫ f₂)).u)

lemma interLift_p :
    interLift f₁ f₂ A₁ A₂ g w x hx g₁ hg₁ hw₁ g₂ hg₂ hw₂ ≫
      ((inter (pullbackCover f₁ A₁) (pullbackCover f₂ A₂)).nbhd x).p = g := by
  exact (compNbhdLift_fac_assoc _ _ _ _ _ _ _ _).trans
    ((pullback.lift_fst_assoc _ _ _ _).trans (pbLift_p _ _ _ _ _ _ _ _ _))

lemma interLift_pt :
    w ≫ interLift f₁ f₂ A₁ A₂ g w x hx g₁ hg₁ hw₁ g₂ hg₂ hw₂ =
      ((inter (pullbackCover f₁ A₁) (pullbackCover f₂ A₂)).nbhd x).u :=
  pt_compNbhdLift _ _ _ _ _ _ _

end

end StableAdams.EtaleHomotopyType
