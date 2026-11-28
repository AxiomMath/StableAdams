module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.BlockMap
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.NaturalTransformationSpace
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.FiberConstancy
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SectionedSmashFibration StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section
universe u
namespace StableAdams.BlockQuotientDescent

def rawComponentFun {G : GradedGamma.{u}} (A : RigS G)
    (X : SmashPow.PtSSet.{u}) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    (I : Vec m) (S : RS n) (p : NE (factors X I) (sections A m I))
    (y : Fobj (factors X (MonoidGamma.push d I)) S) :
    (sections A n (MonoidGamma.push d I)).obj S :=
  structural A d I (sourceSupport d S) S (image_sourceSupport_le d I S)
    ((nat p).val (sourceSupport d S) ((isQuotientMap_blockMap X d I S).surjective y).choose)

theorem rawComponentFun_blockMap {G : GradedGamma.{u}} (A : RigS G)
    (X : SmashPow.PtSSet.{u}) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    (I : Vec m) (S : RS n) (p : NE (factors X I) (sections A m I))
    (x : Fobj (factors X I) (sourceSupport d S)) :
    rawComponentFun A X d I S p (blockMap X d I S x) =
      structural A d I (sourceSupport d S) S (image_sourceSupport_le d I S)
        ((nat p).val (sourceSupport d S) x) :=
  structural_blockMap_constancy A X d I S p _ x
    ((isQuotientMap_blockMap X d I S).surjective (blockMap X d I S x)).choose_spec

def rawComponentFamily {G : GradedGamma.{u}} (A : RigS G)
    (X : SmashPow.PtSSet.{u}) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    (I : Vec m) (S : RS n) :
    C(kProd.{u} (Fobj (factors X (MonoidGamma.push d I)) S)
        (NE (factors X I) (sections A m I)),
      (sections A n (MonoidGamma.push d I)).obj S) where
  toFun z := rawComponentFun A X d I S
    (WithGeneratedByTopology.equiv z).2 (WithGeneratedByTopology.equiv z).1
  continuous_toFun := by
    have hq := isQuotientMap_kProdMap_id.{u}
      (T := NE (factors X I) (sections A m I)) (isQuotientMap_blockMap X d I S)
    apply hq.continuous_iff.mpr
    have heq :
        (fun z => rawComponentFun A X d I S
          (WithGeneratedByTopology.equiv (kProdMap.{u} (blockMap X d I S)
            (ContinuousMap.id (NE (factors X I) (sections A m I))) z)).2
          (WithGeneratedByTopology.equiv (kProdMap.{u} (blockMap X d I S)
            (ContinuousMap.id (NE (factors X I) (sections A m I))) z)).1) =
        fun z => structural A d I (sourceSupport d S) S (image_sourceSupport_le d I S)
          (evE (factors X I) (sections A m I) (sourceSupport d S) z) := by
      funext z
      exact rawComponentFun_blockMap A X d I S
        (WithGeneratedByTopology.equiv z).2 (WithGeneratedByTopology.equiv z).1
    simp only [Function.comp_def]
    rw [heq]
    exact (structural A d I (sourceSupport d S) S (image_sourceSupport_le d I S)).continuous.comp
      (evE (factors X I) (sections A m I) (sourceSupport d S)).continuous

def rawComponent {G : GradedGamma.{u}} (A : RigS G)
    (X : SmashPow.PtSSet.{u}) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    (I : Vec m) (S : RS n) :
    C(NE (factors X I) (sections A m I),
      kHom.{u} (Fobj (factors X (MonoidGamma.push d I)) S)
        ((sections A n (MonoidGamma.push d I)).obj S)) :=
  expEquiv (rawComponentFamily A X d I S)

theorem rawComponent_apply {G : GradedGamma.{u}} (A : RigS G)
    (X : SmashPow.PtSSet.{u}) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    (I : Vec m) (S : RS n) (p : NE (factors X I) (sections A m I))
    (y : Fobj (factors X (MonoidGamma.push d I)) S) :
    WithGeneratedByTopology.equiv (rawComponent A X d I S p) y =
      rawComponentFun A X d I S p y := rfl

theorem rawComponent_blockMap {G : GradedGamma.{u}} (A : RigS G)
    (X : SmashPow.PtSSet.{u}) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    (I : Vec m) (S : RS n) (p : NE (factors X I) (sections A m I))
    (x : Fobj (factors X I) (sourceSupport d S)) :
    WithGeneratedByTopology.equiv (rawComponent A X d I S p) (blockMap X d I S x) =
      structural A d I (sourceSupport d S) S (image_sourceSupport_le d I S)
        ((nat p).val (sourceSupport d S) x) :=
  rawComponentFun_blockMap A X d I S p x

end StableAdams.BlockQuotientDescent
