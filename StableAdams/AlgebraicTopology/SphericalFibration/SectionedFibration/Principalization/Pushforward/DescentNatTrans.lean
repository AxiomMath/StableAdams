module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.Descent
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.SupportNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SectionedSmashFibration StableAdams.ArithmeticFractureSquare.CompactTest
noncomputable section
universe u
namespace StableAdams.BlockQuotientDescent

def rawNatSet {G : GradedGamma.{u}} (A : RigS G) (X : SmashPow.PtSSet.{u})
    {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)
    (p : NE (factors X I) (sections A m I)) :
    NatSet (factors X (MonoidGamma.push d I)) (sections A n (MonoidGamma.push d I)) :=
  ⟨fun S ↦ WithGeneratedByTopology.equiv (rawComponent A X d I S p), by
    intro S T f y
    obtain ⟨x, rfl⟩ := (isQuotientMap_blockMap X d I S).surjective y
    rw [rawComponent_blockMap, ← blockMap_natural X d I f x, rawComponent_blockMap,
      ← nat_natural p (sourceSupportMap d f) x]
    exact (structural_sourceSupportMap A d I f ((nat p).val (sourceSupport d S) x)).symm⟩

def rawNatural {G : GradedGamma.{u}} (A : RigS G) (X : SmashPow.PtSSet.{u})
    {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) :
    C(NE (factors X I) (sections A m I),
      NE (factors X (MonoidGamma.push d I)) (sections A n (MonoidGamma.push d I))) :=
  ⟨fun p ↦ WithGeneratedByTopology.equiv.symm (rawNatSet A X d I p),
    StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp
      (Continuous.subtype_mk (continuous_pi fun S ↦
        WithGeneratedByTopology.continuous_equiv.comp (rawComponent A X d I S).continuous) _)⟩

theorem rawNatural_nat {G : GradedGamma.{u}} (A : RigS G) (X : SmashPow.PtSSet.{u})
    {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)
    (p : NE (factors X I) (sections A m I)) :
    nat (rawNatural A X d I p) = rawNatSet A X d I p := rfl

theorem rawNatural_apply {G : GradedGamma.{u}} (A : RigS G) (X : SmashPow.PtSSet.{u})
    {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)
    (p : NE (factors X I) (sections A m I)) (S : RS n)
    (y : Fobj (factors X (MonoidGamma.push d I)) S) :
    (nat (rawNatural A X d I p)).val S y =
      WithGeneratedByTopology.equiv (rawComponent A X d I S p) y := rfl

theorem rawNatural_blockMap {G : GradedGamma.{u}} (A : RigS G) (X : SmashPow.PtSSet.{u})
    {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)
    (p : NE (factors X I) (sections A m I)) (S : RS n)
    (x : Fobj (factors X I) (sourceSupport d S)) :
    (nat (rawNatural A X d I p)).val S (blockMap X d I S x) =
      structural A d I (sourceSupport d S) S (image_sourceSupport_le d I S)
        ((nat p).val (sourceSupport d S) x) := rawComponent_blockMap A X d I S p x

def rawFromPE {G : GradedGamma.{u}} (A : RigS G) (X : SmashPow.PtSSet.{u})
    {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) :
    C(PE (factors X I) (sections A m I),
      NE (factors X (MonoidGamma.push d I)) (sections A n (MonoidGamma.push d I))) :=
  (rawNatural A X d I).comp (PtoNE (factors X I) (sections A m I))

theorem rawFromPE_apply {G : GradedGamma.{u}} (A : RigS G) (X : SmashPow.PtSSet.{u})
    {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)
    (p : PE (factors X I) (sections A m I)) :
    rawFromPE A X d I p = rawNatural A X d I (PtoNE (factors X I) (sections A m I) p) := rfl

end StableAdams.BlockQuotientDescent
