module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.ClassifyingBar.ZeroSection.GradeSum
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.Objectwise
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.BaseLevelwise
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

variable (A : RigSObj.{u})

/-- The actual zero-rigid section inside its assembled zero-section base. -/
def zeroCoefficientTargetInclusion (n : ℕ) (I : Vec n) :
    (A.X.sec n I).obj (zeroRS n) ⟶
      PtSSet.toSSet.obj (A.X.zeroGamma.obj.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) :=
  (zSecIso A n I).hom ≫ fv A.X.zeroGraded n I

private theorem zeroCoefficientTargetInclusion_val (n : ℕ) (I : Vec n) (K : SimplexCategoryᵒᵖ)
    (x : ((A.X.sec n I).obj (zeroRS n)).obj K) :
    ((zeroCoefficientTargetInclusion A n I).app K x).val =
      ((A.X.emb n I (zeroRS n)).app K x).val := by
  change A.X.zeroProjVal n K ((A.X.emb n I (zeroRS n)).app K x).val = _
  exact A.X.zeroProjVal_of_inZero n K ⟨I, x, rfl⟩

/-- The actual target embedding respects the pointed-set action on the zero section. -/
theorem zeroCoefficientTargetInclusion_natural {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)
    (I : Vec m) :
    SectionMaps.baseAct A.X d I ≫ zeroCoefficientTargetInclusion A n (MonoidGamma.push d I) =
      zeroCoefficientTargetInclusion A m I ≫ PtSSet.toSSet.map (A.X.zeroGamma.obj.map d) := by
  refine NatTrans.ext (funext fun K ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_)
  change ((zeroCoefficientTargetInclusion A n (MonoidGamma.push d I)).app K
      ((SectionMaps.baseAct A.X d I).app K x)).val =
    A.G.E.act d K ((zeroCoefficientTargetInclusion A m I).app K x).val
  rw [zeroCoefficientTargetInclusion_val, zeroCoefficientTargetInclusion_val]
  have h : SectionMaps.baseAct A.X d I ≫ A.X.emb n _ (zeroRS n) =
      A.X.emb m I (zeroRS m) ≫ A.G.fiberAct d I := by
    rw [SectionMaps.baseAct, Category.assoc]
    exact A.X.lift_zero_emb d I
  exact congrArg Subtype.val (RigS.appEq h K x)

variable (X : SmashPow.PtSSet.{u}) (hA : IsSectioned X A)

private abbrev zeroGammaSingReal : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ SSet.{u} :=
  A.X.zeroGamma.obj ⋙ PtSSet.toSSet ⋙ SSet.toTop ⋙ TopCat.toSSet

/-- Forward evaluation of one corrected grade into the singular realization of the actual base. -/
def zeroRigidBarEvalPiece (n : ℕ) (I : Vec n) :
    (rigidBar A X I (zeroRS n)).singNerve ⟶ (zeroGammaSingReal A).obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) :=
  rigidEvalAug A X I (zeroRS n) ≫
    (SSet.toTop ⋙ TopCat.toSSet).map (zeroCoefficientTargetInclusion A n I)

private theorem zeroRigidBarEvalPiece_natural {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)
    (I : Vec m) :
    zeroRigidBarMap A X hA d I ≫ zeroRigidBarEvalPiece A X n (MonoidGamma.push d I) =
      zeroRigidBarEvalPiece A X m I ≫ (zeroGammaSingReal A).map d := by
  let F := SSet.toTop ⋙ TopCat.toSSet
  have he :
      zeroRigidBarMap A X hA d I ≫ rigidEvalAug A X (MonoidGamma.push d I) (zeroRS n) =
        rigidEvalAug A X I (zeroRS m) ≫ F.map (SectionMaps.baseAct A.X d I) :=
    zeroRigidBarMap_eval A X hA d I
  change zeroRigidBarMap A X hA d I ≫
      rigidEvalAug A X (MonoidGamma.push d I) (zeroRS n) ≫
        F.map (zeroCoefficientTargetInclusion A n (MonoidGamma.push d I)) =
    (rigidEvalAug A X I (zeroRS m) ≫ F.map (zeroCoefficientTargetInclusion A m I)) ≫
      F.map (PtSSet.toSSet.map (A.X.zeroGamma.obj.map d))
  rw [← Category.assoc, he, Category.assoc, ← F.map_comp, zeroCoefficientTargetInclusion_natural,
    F.map_comp, Category.assoc]

private def gradeDesc {I : Type} {S T : SSet.{u}} (F : I → SSet.{u})
    (split : ∀ K, S.obj K → Σ i : I, (F i).obj K)
    (splitMap : ∀ {K L} (θ : K ⟶ L) (x : S.obj K),
      split L (S.map θ x) = ⟨(split K x).1, (F (split K x).1).map θ (split K x).2⟩)
    (piece : ∀ i, F i ⟶ T) : S ⟶ T where
  app K := TypeCat.ofHom fun x ↦ (piece (split K x).1).app K (split K x).2
  naturality K L θ := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    change (piece (split L (S.map θ x)).1).app L (split L (S.map θ x)).2 =
      T.map θ ((piece (split K x).1).app K (split K x).2)
    rw [splitMap θ x]
    exact NatTrans.naturality_apply (piece (split K x).1) θ (split K x).2

private def gradeDiagramDesc {S T : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ SSet.{u}}
    (I : StableAdams.GammaSpaceHomotopyTheory.FinPt → Type) (F : ∀ Y, I Y → SSet.{u})
    (split : ∀ Y K, (S.obj Y).obj K → Σ i : I Y, (F Y i).obj K)
    (splitMap : ∀ Y {K L} (θ : K ⟶ L) (x : (S.obj Y).obj K),
      split Y L ((S.obj Y).map θ x) = ⟨(split Y K x).1, (F Y (split Y K x).1).map θ (split Y K x).2⟩)
    (push : ∀ {Y Z}, (Y ⟶ Z) → I Y → I Z)
    (step : ∀ {Y Z} (d : Y ⟶ Z) (i : I Y), F Y i ⟶ F Z (push d i))
    (splitAction : ∀ {Y Z} (d : Y ⟶ Z) K (x : (S.obj Y).obj K),
      split Z K ((S.map d).app K x) =
        ⟨push d (split Y K x).1, (step d (split Y K x).1).app K (split Y K x).2⟩)
    (piece : ∀ Y i, F Y i ⟶ T.obj Y)
    (pieceNaturality : ∀ {Y Z} (d : Y ⟶ Z) (i : I Y),
      step d i ≫ piece Z (push d i) = piece Y i ≫ T.map d) : S ⟶ T where
  app Y := gradeDesc (F Y) (split Y) (splitMap Y) (piece Y)
  naturality Y Z d := by
    refine NatTrans.ext (funext fun K ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    change (piece Z (split Z K ((S.map d).app K x)).1).app K
        (split Z K ((S.map d).app K x)).2 =
      (T.map d).app K ((piece Y (split Y K x).1).app K (split Y K x).2)
    rw [splitAction d K x]
    exact RigS.appEq (pieceNaturality d (split Y K x).1) K (split Y K x).2

private abbrev zeroRigidBarSummand (Y : StableAdams.GammaSpaceHomotopyTheory.FinPt) (I : Vec Y.n) : SSet.{u} :=
  (rigidBar A X I (zeroRS Y.n)).singNerve

private def splitZeroRigidBar (Y : StableAdams.GammaSpaceHomotopyTheory.FinPt) (K : SimplexCategoryᵒᵖ) :
    ((zeroRigidBarDiagram A X hA).obj Y).obj K → Σ I : Vec Y.n, (zeroRigidBarSummand A X Y I).obj K :=
  fun x ↦ x

/-- Assemble the literal corrected evaluations as a natural map of the underlying diagrams. -/
def zeroRigidBarEvaluation :
    zeroRigidBarDiagram A X hA ⟶ zeroGammaSingReal A :=
  gradeDiagramDesc (fun Y ↦ Vec Y.n) (zeroRigidBarSummand A X) (splitZeroRigidBar A X hA)
    (fun _ {_K _L} _ _ ↦ rfl)
    (fun d I ↦ MonoidGamma.push d I)
    (fun {Y Z} d I ↦ zeroRigidBarMap A X hA (m := Y.n) (n := Z.n) d I)
    (fun _ _ _ ↦ rfl)
    (fun Y I ↦ zeroRigidBarEvalPiece A X Y.n I)
    (fun {Y Z} d I ↦
      zeroRigidBarEvalPiece_natural A X hA (m := Y.n) (n := Z.n) d I)

theorem zeroRigidBarEvaluation_app_grade (Y : StableAdams.GammaSpaceHomotopyTheory.FinPt) (K : SimplexCategoryᵒᵖ)
    (I : Vec Y.n) (x : ((rigidBar A X I (zeroRS Y.n)).singNerve.obj K)) :
    ((zeroRigidBarEvaluation A X hA).app Y).app K
        (⟨I, x⟩ : ((zeroRigidBarDiagram A X hA).obj Y).obj K) =
      (zeroRigidBarEvalPiece A X Y.n I).app K x :=
  rfl

end StableAdams.SectionedFibrationClassification.CBar
