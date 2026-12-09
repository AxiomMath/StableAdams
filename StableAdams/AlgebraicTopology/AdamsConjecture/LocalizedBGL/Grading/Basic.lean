module

public import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.CircleShift
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Basic
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Presentation.Reconstruction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The grading map in the source universe

The discrete target consists of lifted actual grade vectors. The map preserves
all simplicial and Γ-operators; lifting changes only the carrier universe.
-/

open CategoryTheory Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.FinPt StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ConnectiveComplexKTheory.GammaConnectivity
open StableAdams.ArithmeticFractureSquare.RigidReedyU
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- Lifted actual grade vectors, with the literal fibre-sum Γ-action. -/
def gradingPointedFunctor : FinPt ⥤ Pointed.{u} where
  obj Y := ⟨ULift.{u} (Vec Y.n), ULift.up (MonoidGamma.ptVec ℕ Y).point⟩
  map d := ⟨fun I => ULift.up (MonoidGamma.push d I.down), by
    exact congrArg ULift.up ((MonoidGamma.pointedFunctor ℕ).map d).map_point⟩
  map_id Y := Pointed.Hom.ext (funext fun I => congrArg ULift.up (MonoidGamma.push_id I.down))
  map_comp d e := Pointed.Hom.ext
    (funext fun I => congrArg ULift.up (MonoidGamma.push_comp d e I.down))

/-- The discrete Γ-space of actual natural-number grade vectors in universe `u`. -/
def gradingGamma : GammaSpace.{u} where
  obj := gradingPointedFunctor.{u} ⋙ Functor.const SimplexCategoryᵒᵖ
  property K := ⟨fun a b => by
    apply ULift.ext
    exact Subsingleton.elim a.down b.down⟩

/-- The actual basepoint has zero grade, independently of the source universe. -/
theorem grading_point (G : GradedGamma.{u}) (n : ℕ) (K : SimplexCategoryᵒᵖ) :
    G.grade n K ((G.E.obj.obj (FinPt.of n)).obj K).point =
      (MonoidGamma.ptVec ℕ (FinPt.of n)).point := by
  rw [← G.E.act_point (FinPt.fromZero (FinPt.of n)) K, G.grade_act]
  have h0 : G.grade 0 K ((G.E.obj.obj (FinPt.of 0)).obj K).point =
      (MonoidGamma.ptVec ℕ (FinPt.of 0)).point := Subsingleton.elim _ _
  rw [h0]
  exact ((MonoidGamma.pointedFunctor ℕ).map (FinPt.fromZero (FinPt.of n))).map_point

/-- The actual grading as a Γ-map to lifted discrete grade vectors. -/
def gradingHom (G : GradedGamma.{u}) : G.E ⟶ gradingGamma.{u} where
  hom :=
    { app Y :=
        { app K := ⟨fun x => ULift.up (G.grade Y.n K x),
            congrArg ULift.up (grading_point G Y.n K)⟩
          naturality _K _L θ := Pointed.Hom.ext
            (funext fun x => congrArg ULift.up (G.grade_map Y.n θ x)) }
      naturality _Y _Z d := NatTrans.ext (funext fun K => Pointed.Hom.ext
        (funext fun x => congrArg ULift.up (G.grade_act d K x))) }

/-- Evaluation recovers the original grade vector without a change of conventions. -/
theorem gradingHom_apply (G : GradedGamma.{u}) (n : ℕ) (K : SimplexCategoryᵒᵖ)
    (x : (G.E.obj.obj (FinPt.of n)).obj K) :
    (((gradingHom G).hom.app (FinPt.of n)).app K x).down = G.grade n K x := rfl

/-- A Γ-map acts on the actual circle-shift bisimplicial object. -/
def nablaBisMap {B C : GammaSpace.{u}} (f : B ⟶ C) (n : ℕ) :
    nablaBis B n ⟶ nablaBis C n where
  app a :=
    { app K := (f.hom.app (smashObj (circle.obj a) ((sphere n).obj K))).app K
      naturality K L θ := by
        have h := congrArg (fun t => t.app K)
          (f.hom.naturality (smashHom (𝟙 (circle.obj a)) ((sphere n).map θ)))
        dsimp only [NatTrans.comp_app] at h
        change (B.obj.map (smashHom (𝟙 (circle.obj a)) ((sphere n).map θ))).app K ≫
            (B.obj.obj (smashObj (circle.obj a) ((sphere n).obj L))).map θ ≫
            (f.hom.app (smashObj (circle.obj a) ((sphere n).obj L))).app L =
          (f.hom.app (smashObj (circle.obj a) ((sphere n).obj K))).app K ≫
            (C.obj.map (smashHom (𝟙 (circle.obj a)) ((sphere n).map θ))).app K ≫
            (C.obj.obj (smashObj (circle.obj a) ((sphere n).obj L))).map θ
        rw [(f.hom.app _).naturality θ, ← Category.assoc, h, Category.assoc] }
  naturality a b θ := by
    apply NatTrans.ext
    funext K
    exact congrArg (fun t => t.app K)
      (f.hom.naturality (smashHom (circle.map θ) (𝟙 ((sphere n).obj K))))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
