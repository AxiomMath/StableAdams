module

public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.GradeSumDiagram
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Category
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The assembled graded diagrams at an arbitrary universe

Universe-polymorphic versions (those in `StableAdams.ConnectiveComplexKTheory.GammaBar` are fixed at
universe `0`) of the bridge between graded Γ-spaces and diagrams of simplicial sets over finite
pointed sets, for `G : GradedGamma.{u}`:

* `fbG : FinPt ⥤ Type u`, the grade diagram `𝐧 ↦ ULift ℕⁿ` (`GammaBar.fbG` lifted to
  universe `u` by `uliftFunctor`); its value at `𝟎` is a subsingleton (`fbG_zero_subsingleton`);
* `fbA G`, the assembled diagram, and `fbq G : fbA G ⟶ fbG ⋙ const`, the actual grading
  `x ↦ ⟨grade x⟩` (`fbq_apply`);
* graded maps from grade-preserving natural maps of assembled diagrams (`ptHom`, `gHom`).

At universe `0` the assembled diagram is `GammaBar.fbA` (`fbA_eq`).
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP.U

/-- **The grade diagram** `𝐧 ↦ ULift ℕⁿ` at universe `u`. -/
abbrev fbG : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ Type u := StableAdams.ConnectiveComplexKTheory.GammaBar.fbG ⋙ uliftFunctor.{u, 0}

instance fbG_zero_subsingleton : Subsingleton (fbG.{u}.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)) :=
  ⟨fun _ _ => ULift.ext (Subsingleton.elim (α := MonoidGamma.Vec ℕ (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)) _ _)⟩

variable (G : GradedGamma.{u})

/-- **The assembled diagram** `E(𝐧) = ⊔_I E_I(𝐧)`. -/
abbrev fbA : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ SSet.{u} := G.E.obj ⋙ PtSSet.toSSet

/-- **The grade natural map** `x ↦ ⟨grade x⟩`. -/
def fbq : fbA G ⟶ fbG ⋙ Functor.const SimplexCategoryᵒᵖ where
  app X :=
    { app := fun K => TypeCat.ofHom fun x => ULift.up (G.grade X.n K x)
      naturality := fun K L θ => by
        ext x
        exact congrArg ULift.up (G.grade_map X.n θ x) }
  naturality X Y f := NatTrans.ext (funext fun K => by
    ext x
    exact congrArg ULift.up (G.grade_act f K x))

theorem fbq_apply (n : ℕ) (K : SimplexCategoryᵒᵖ) (x : ((fbA G).obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)).obj K) :
    ((fbq G).app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)).app K x = ULift.up (G.grade n K x) := rfl

variable {G} (X : RigS G)

variable {G' : GradedGamma.{u}}

/-! ### Graded maps from grade-preserving natural maps -/

theorem ptHom_point (α : fbA G ⟶ fbA G') (X : StableAdams.GammaSpaceHomotopyTheory.FinPt) (K : SimplexCategoryᵒᵖ) :
    (α.app X).app K ((G.E.obj.obj X).obj K).point = ((G'.E.obj.obj X).obj K).point := by
  have h1 : ((G.E.obj.map (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero X)).app K).toFun
      ((G.E.obj.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)).obj K).point = ((G.E.obj.obj X).obj K).point :=
    ((G.E.obj.map (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero X)).app K).map_point
  have h2 := ConcreteCategory.congr_hom
    (congrArg (fun t => NatTrans.app t K) (α.naturality (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero X)))
    ((G.E.obj.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)).obj K).point
  have h3 : (α.app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)).app K ((G.E.obj.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)).obj K).point =
      ((G'.E.obj.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)).obj K).point := @Subsingleton.elim _ (G'.E.property K) _ _
  refine (congrArg (fun y => (α.app X).app K y) h1.symm).trans ?_
  refine h2.trans ?_
  refine (congrArg (fun y => ((G'.E.obj.map (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero X)).app K).toFun y) h3).trans ?_
  exact ((G'.E.obj.map (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero X)).app K).map_point

/-- The map of Γ-spaces of a natural map of assembled diagrams. -/
def ptHom (α : fbA G ⟶ fbA G') : G.E ⟶ G'.E where
  hom :=
    { app X :=
        { app K := ⟨fun x => (α.app X).app K x, ptHom_point α X K⟩
          naturality K L θ := Pointed.Hom.ext (funext fun x =>
            ConcreteCategory.congr_hom ((α.app X).naturality θ) x) }
      naturality X Y f := NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun x =>
        ConcreteCategory.congr_hom (congrArg (fun t => NatTrans.app t K) (α.naturality f)) x)) }

/-- **The graded map** of a grade-preserving natural map of assembled diagrams. -/
def gHom (α : fbA G ⟶ fbA G') (hα : α ≫ fbq G' = fbq G) : GradedHom G G' :=
  ⟨ptHom α, fun n K x => congrArg ULift.down (ConcreteCategory.congr_hom
      (congrArg (fun t : fbA G ⟶ fbG ⋙ Functor.const SimplexCategoryᵒᵖ =>
        (t.app (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)).app K) hα) x)⟩

/-! ### Agreement with the universe-`0` bridge -/

/-- At universe `0` the assembled diagram is `GammaBar.fbA`. -/
theorem fbA_eq (G : GradedGamma.{0}) : fbA G = StableAdams.ConnectiveComplexKTheory.GammaBar.fbA G := rfl

end StableAdams.ArithmeticFractureSquare.ModP.U
