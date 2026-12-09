module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.StructureMapFunctoriality
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.FibrantReplacement
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar
open StableAdams.SectionedFibrationClassification.InversePair StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.ForwardMay
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.BlockQuotientDescent
open StableAdams.PrincipalizationUnitCorrection StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

variable (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u}) (hA : IsSectioned X A)

private def gradeSigma {I : Type} (F : I → SSet.{u}) : SSet.{u} where
  obj K := Σ i : I, (F i).obj K
  map θ := TypeCat.ofHom fun z ↦ ⟨z.1, (F z.1).map θ z.2⟩
  map_id K := by
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨i, x⟩
    exact congrArg (fun y : (F i).obj K ↦ (Sigma.mk i y : Σ j : I, (F j).obj K))
      ((F i).map_id_apply K x)
  map_comp {K L M} f g := by
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨i, x⟩
    exact congrArg (fun y : (F i).obj M ↦ (Sigma.mk i y : Σ j : I, (F j).obj M))
      ((F i).map_comp_apply f g x)

private def gradeSigmaMap {I J : Type} (F : I → SSet.{u}) (G : J → SSet.{u})
    (push : I → J) (branch : ∀ i, F i ⟶ G (push i)) : gradeSigma F ⟶ gradeSigma G where
  app K := TypeCat.ofHom fun z ↦ ⟨push z.1, (branch z.1).app K z.2⟩
  naturality K L θ := by
    refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨i, x⟩
    exact congrArg
      (fun y : (G (push i)).obj L ↦ (Sigma.mk (push i) y : Σ j : J, (G j).obj L))
      (NatTrans.naturality_apply (branch i) θ x)

private theorem gradeSigma_cast {I : Type} (F : I → SSet.{u}) {i j : I} (e : i = j)
    (K : SimplexCategoryᵒᵖ) (x : (F i).obj K) :
    (⟨j, (eqToHom (congrArg F e)).app K x⟩ : Σ k : I, (F k).obj K) = ⟨i, x⟩ := by
  subst j
  simp

private theorem gradeSigmaMap_id {I : Type} (F : I → SSet.{u}) (push : I → I)
    (branch : ∀ i, F i ⟶ F (push i)) (grade : ∀ i, push i = i)
    (law : ∀ i, branch i ≫ eqToHom (congrArg F (grade i)) = 𝟙 (F i)) :
    gradeSigmaMap F F push branch = 𝟙 (gradeSigma F) := by
  refine NatTrans.ext (funext fun K ↦ ConcreteCategory.hom_ext _ _ ?_)
  rintro ⟨i, x⟩
  change (⟨push i, (branch i).app K x⟩ : Σ j : I, (F j).obj K) = ⟨i, x⟩
  have hx := congrArg (fun f : F i ⟶ F i ↦ f.app K x) (law i)
  change (eqToHom (congrArg F (grade i))).app K ((branch i).app K x) = x at hx
  exact (gradeSigma_cast F (grade i) K _).symm.trans
    (congrArg (fun y : (F i).obj K ↦ (Sigma.mk i y : Σ j : I, (F j).obj K)) hx)

private theorem gradeSigmaMap_comp {I J L : Type} (F : I → SSet.{u}) (G : J → SSet.{u})
    (H : L → SSet.{u}) (pushF : I → J) (pushG : J → L) (pushFG : I → L)
    (branchF : ∀ i, F i ⟶ G (pushF i)) (branchG : ∀ j, G j ⟶ H (pushG j))
    (branchFG : ∀ i, F i ⟶ H (pushFG i)) (grade : ∀ i, pushFG i = pushG (pushF i))
    (law : ∀ i, branchF i ≫ branchG (pushF i) =
      branchFG i ≫ eqToHom (congrArg H (grade i))) :
    gradeSigmaMap F H pushFG branchFG =
      gradeSigmaMap F G pushF branchF ≫ gradeSigmaMap G H pushG branchG := by
  refine NatTrans.ext (funext fun K ↦ ConcreteCategory.hom_ext _ _ ?_)
  rintro ⟨i, x⟩
  change (⟨pushFG i, (branchFG i).app K x⟩ : Σ j : L, (H j).obj K) =
    ⟨pushG (pushF i), (branchG (pushF i)).app K ((branchF i).app K x)⟩
  have hx := congrArg (fun f : F i ⟶ H (pushG (pushF i)) ↦ f.app K x) (law i)
  change (branchG (pushF i)).app K ((branchF i).app K x) =
    (eqToHom (congrArg H (grade i))).app K ((branchFG i).app K x) at hx
  exact (gradeSigma_cast H (grade i) K _).symm.trans
    (congrArg (fun y : (H (pushG (pushF i))).obj K ↦
      (Sigma.mk (pushG (pushF i)) y : Σ j : L, (H j).obj K)) hx.symm)

private def gradeSigmaDiagram (Grade : StableAdams.GammaSpaceHomotopyTheory.FinPt → Type) (F : ∀ Y, Grade Y → SSet.{u})
    (push : ∀ {Y T}, (Y ⟶ T) → Grade Y → Grade T)
    (branch : ∀ {Y T} (d : Y ⟶ T) (i : Grade Y), F Y i ⟶ F T (push d i))
    (gradeId : ∀ Y (i : Grade Y), push (𝟙 Y) i = i)
    (gradeComp : ∀ {Y T W} (d : Y ⟶ T) (e : T ⟶ W) (i : Grade Y),
      push (d ≫ e) i = push e (push d i))
    (lawId : ∀ Y (i : Grade Y),
      branch (𝟙 Y) i ≫ eqToHom (congrArg (F Y) (gradeId Y i)) = 𝟙 (F Y i))
    (lawComp : ∀ {Y T W} (d : Y ⟶ T) (e : T ⟶ W) (i : Grade Y),
      branch d i ≫ branch e (push d i) =
        branch (d ≫ e) i ≫ eqToHom (congrArg (F W) (gradeComp d e i))) :
    StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ SSet.{u} where
  obj Y := gradeSigma (F Y)
  map {Y T} d := gradeSigmaMap (F Y) (F T) (push d) (branch d)
  map_id Y := gradeSigmaMap_id (F Y) (push (𝟙 Y)) (branch (𝟙 Y)) (gradeId Y) (lawId Y)
  map_comp {Y T W} d e :=
    gradeSigmaMap_comp (F Y) (F T) (F W) (push d) (push e) (push (d ≫ e))
      (branch d) (branch e) (branch (d ≫ e)) (gradeComp d e) (lawComp d e)

private abbrev zeroRigidBarNerve (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u})
    (n : ℕ) (I : Vec n) : SSet.{u} := (rigidBar A X I (zeroRS n)).singNerve

/-- The grade coproduct of the actual zero-support corrected coefficient bars. -/
def zeroRigidBarGradeSum (n : ℕ) : SSet.{u} :=
  gradeSigma (zeroRigidBarNerve A X n)

/-- The corrected zero-section diagram before marking its basepoint. -/
def zeroRigidBarDiagram : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ SSet.{u} :=
  gradeSigmaDiagram (fun Y ↦ Vec Y.n) (fun Y ↦ zeroRigidBarNerve A X Y.n)
    (fun {Y T} d i ↦ MonoidGamma.push d i)
    (fun {Y T} d i ↦ zeroRigidBarMap A X hA (m := Y.n) (n := T.n) d i)
    (fun _ i ↦ MonoidGamma.push_id i) (fun d e i ↦ MonoidGamma.push_comp d e i)
    (fun _ i ↦ zeroRigidBarMap_id A X hA i) (fun {Y T W} d e i ↦ zeroRigidBarMap_comp A X hA
      (m := Y.n) (n := T.n) (k := W.n) d e i)

section Replacement

variable (h : IsSectioned X A)

private abbrev correctedReplacementSectioned : IsSectioned X (RF.obj A) :=
  (StableAdams.SectionedFibrationInvariance.replacement_isSectioned_iff A h.fibration X).1 h

open StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel

private def gradeBaseVertex (D : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ SSet.{u}) (v : (D.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)).obj (op ⦋0⦌))
    (Y : StableAdams.GammaSpaceHomotopyTheory.FinPt) : (D.obj Y).obj (op ⦋0⦌) :=
  (D.map (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero Y)).app (op ⦋0⦌) v

private theorem gradeBaseVertex_map (D : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ SSet.{u})
    (v : (D.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)).obj (op ⦋0⦌)) {Y T : StableAdams.GammaSpaceHomotopyTheory.FinPt} (d : Y ⟶ T) :
    (D.map d).app (op ⦋0⦌) (gradeBaseVertex D v Y) = gradeBaseVertex D v T := by
  have h : D.map (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero Y) ≫ D.map d = D.map (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero T) := by
    rw [← D.map_comp, StableAdams.GammaSpaceHomotopyTheory.FinPt.hom_zero_ext (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero Y ≫ d) (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero T)]
  exact congrArg (fun f : D.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0) ⟶ D.obj T ↦ f.app (op ⦋0⦌) v) h

private def gradePointedMap (D : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ SSet.{u}) (v : (D.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)).obj (op ⦋0⦌))
    {Y T : StableAdams.GammaSpaceHomotopyTheory.FinPt} (d : Y ⟶ T) :
    ofSSet (D.obj Y) (gradeBaseVertex D v Y) ⟶ ofSSet (D.obj T) (gradeBaseVertex D v T) :=
  liftHom (D.map d) fun K ↦ by
    change (D.map d).app K ((D.obj Y).map (toZero K) (gradeBaseVertex D v Y)) =
      (D.obj T).map (toZero K) (gradeBaseVertex D v T)
    rw [NatTrans.naturality_apply, gradeBaseVertex_map]

private def gradePointedDiagram (D : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ SSet.{u}) (v : (D.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)).obj (op ⦋0⦌)) :
    StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u} where
  obj Y := ofSSet (D.obj Y) (gradeBaseVertex D v Y)
  map d := gradePointedMap D v d
  map_id Y := by
    apply ext_of_toSSet
    rw [gradePointedMap, toSSet_map_liftHom, CategoryTheory.Functor.map_id PtSSet.toSSet]
    change D.map (𝟙 Y) = 𝟙 (D.obj Y)
    exact D.map_id Y
  map_comp d e := by
    apply ext_of_toSSet
    simpa only [CategoryTheory.Functor.map_comp, gradePointedMap, toSSet_map_liftHom] using D.map_comp d e

end Replacement

end StableAdams.SectionedFibrationClassification.CBar
