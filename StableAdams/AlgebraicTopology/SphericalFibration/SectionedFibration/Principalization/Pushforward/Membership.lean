module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.DescentNatTrans
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Basic
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.ZeroGradeComponent
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.PositiveGradeComponent
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.BlockQuotientDescent
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
namespace StableAdams.PrincipalizationPushforward

theorem rawFromPE_singleton_pointedHE (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u})
    (h : IsSectioned X A) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)
    (p : PE (factors X I) (sections A.X m I)) (i : Fin n) :
    IsPtdHE (compF (nat (rawFromPE A.X X d I p)) (sing i))
      (ptF (factors X (MonoidGamma.push d I)) (sing i))
      (secF (sections A.X n (MonoidGamma.push d I)) (sing i)
        (bF (nat (rawFromPE A.X X d I p)))) := by
  by_cases hp : 0 < ∑ a ∈ Finset.univ.filter (fun a => d.toFun a = i.succ), I.val a
  · exact weak_to_pointed A X h (MonoidGamma.push d I) (sing i) _
      (compF (nat (rawFromPE A.X X d I p)) (sing i)) (compF_ptF _ _)
      (raw_positive_singleton_weak A X d I i hp p h)
  · have hz : (MonoidGamma.push d I).val i.succ = 0 := by
      rw [MonoidGamma.push_apply_ne d I (Fin.succ_ne_zero i)]
      exact Nat.eq_zero_of_not_pos hp
    exact rawNatural_zero_component A X h d I (PtoNE _ _ p) (sing i)
      (fun j => by
        have he : j.val = i := crd_sing_eq j
        rw [he]
        exact hz)

theorem rawFromPE_mem_PSet (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u})
    (h : IsSectioned X A) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)
    (p : PE (factors X I) (sections A.X m I)) :
    nat (rawFromPE A.X X d I p) ∈
      PSet (factors X (MonoidGamma.push d I)) (sections A.X n (MonoidGamma.push d I)) :=
  mem_PSet_of_singletons A X h (MonoidGamma.push d I) _
    (rawFromPE_singleton_pointedHE A X h d I p)

def rawPE (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u})
    (h : IsSectioned X A) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) :
    C(PE (factors X I) (sections A.X m I),
      PE (factors X (MonoidGamma.push d I)) (sections A.X n (MonoidGamma.push d I))) :=
  ⟨fun p => WithGeneratedByTopology.equiv.symm
      ⟨nat (rawFromPE A.X X d I p), rawFromPE_mem_PSet A X h d I p⟩,
    continuous_symm_comp
      ((WithGeneratedByTopology.continuous_equiv.comp
        (rawFromPE A.X X d I).continuous).subtype_mk _)⟩

theorem rawPE_inclusion (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u})
    (h : IsSectioned X A) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)
    (p : PE (factors X I) (sections A.X m I)) :
    PtoNE (factors X (MonoidGamma.push d I)) (sections A.X n (MonoidGamma.push d I))
      (rawPE A X h d I p) = rawFromPE A.X X d I p := rfl

theorem rawPE_blockMap (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u})
    (h : IsSectioned X A) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)
    (p : PE (factors X I) (sections A.X m I)) (S : RS n)
    (x : Fobj (factors X I) (sourceSupport d S)) :
    (nat (PtoNE _ _ (rawPE A X h d I p))).val S (blockMap X d I S x) =
      structural A.X d I (sourceSupport d S) S (image_sourceSupport_le d I S)
        ((nat (PtoNE _ _ p)).val (sourceSupport d S) x) :=
  rawNatural_blockMap A.X X d I (PtoNE _ _ p) S x

end StableAdams.PrincipalizationPushforward
