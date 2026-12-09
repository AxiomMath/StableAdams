module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.ThreeRows
public import StableAdams.AlgebraicTopology.Completion.UniverseLift.Subsingleton
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.GammaLiftChain

@[expose] public section

/-!
# The rows are degreewise subsingleton at the zero grade

`glDiskRigidSections_dsub_zero`: for every row `glDiskRigidSections E e`, the rigid sections at the
zero grade are degreewise subsingleton.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.Totalization

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

variable (p : ℕ) [Fact p.Prime] {A B C : RigSObj.{u}} (h : A ⟶ B) (k : B ⟶ C) {m n : ℕ}
  (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) (U : RS m)

variable (bm : C.X.sec m I ⟶ B.X.sec m I ⋙ completionFunctor p)
  (bn : C.X.sec n (MonoidGamma.push d I) ⟶ B.X.sec n (MonoidGamma.push d I) ⋙ completionFunctor p)
  (hm : 𝟙 _ ≫ completionArrow p (secNat h m I) = (secNat h m I ≫ secNat k m I) ≫ bm)
  (hn : 𝟙 _ ≫ completionArrow p (secNat h n (MonoidGamma.push d I)) =
    (secNat h n (MonoidGamma.push d I) ≫ secNat k n (MonoidGamma.push d I)) ≫ bn)

open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison in
/-- Every row is degreewise subsingleton at the zero grade. -/
theorem glDiskRigidSections_dsub_zero {E : LFTSimp ⥤ SSet.{1}} (e : Vtx E) {n : ℕ}
    {J : Vec n} (hJ : J = StableAdams.AlgebraicPermutativeCategories.GradedPermCat.zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) (V : RS n) :
    DSub (((glDiskRigidSections E e).X.sec n J).obj V) :=
  dsub_collapse hJ _

end StableAdams.ArithmeticFractureSquare.ModP.Et
