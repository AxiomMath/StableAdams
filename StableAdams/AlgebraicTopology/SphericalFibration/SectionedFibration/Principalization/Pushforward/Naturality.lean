module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.Membership
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Category
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.TargetCompatibility
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.SingletonCriterion
import StableAdams.Topology.Homotopy.SerreFibration.PathInvariance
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

theorem PtoNE_injective {n : ℕ} (Y : CWFactors.{u} n) (E : Rig n ⥤ TopCat.{u}) :
    Function.Injective (PtoNE Y E) := by
  intro p q hpq
  apply WithGeneratedByTopology.equiv.injective
  apply Subtype.ext
  exact congrArg WithGeneratedByTopology.equiv hpq

variable {X : SmashPow.PtSSet.{u}} {A B : Sectioned X} (f : A ⟶ B) (n : ℕ) (I : Vec n)

theorem post_mem_PSet
    {q : NatSet (factors X I) (sections A.underlying.X n I)}
    (hq : q ∈ PSet (factors X I) (sections A.underlying.X n I)) :
    postSet (targetSections f.val n I) q ∈
      PSet (factors X I) (sections B.underlying.X n I) := by
  intro S
  refine weak_to_pointed B.underlying X B.property I S _ _ (compF_ptF _ _) ?_
  rw [compF_postSet]
  exact cweak_comp (hq S).isCubicalWeakEquivalence (f.property n I S (bF q) _ rfl)

def postPE :
    C(PE (factors X I) (sections A.underlying.X n I),
      PE (factors X I) (sections B.underlying.X n I)) :=
  kifyMap.{u} ⟨fun p => ⟨postSet (targetSections f.val n I) p.val, post_mem_PSet f n I p.property⟩,
    ((continuous_postSet (targetSections f.val n I)).comp continuous_subtype_val).subtype_mk _⟩

theorem postPE_inclusion (p : PE (factors X I) (sections A.underlying.X n I)) :
    PtoNE _ _ (postPE f n I p) = postNE (targetSections f.val n I) (PtoNE _ _ p) := rfl

theorem postPE_base (p : PE (factors X I) (sections A.underlying.X n I)) :
    bP _ _ (postPE f n I p) =
      (targetSections f.val n I).app (zero n) (bP _ _ p) := rfl

theorem rawPE_target {m k : ℕ} (d : FinPt.of m ⟶ FinPt.of k) (J : Vec m)
    (p : PE (factors X J) (sections A.underlying.X m J)) :
    rawPE B.underlying X B.property d J (postPE f m J p) =
      postPE f k (MonoidGamma.push d J) (rawPE A.underlying X A.property d J p) := by
  apply PtoNE_injective
  change rawNatural B.underlying.X X d J
      (postNE (targetSections f.val m J) (PtoNE _ _ p)) =
    postNE (targetSections f.val k (MonoidGamma.push d J))
      (rawNatural A.underlying.X X d J (PtoNE _ _ p))
  exact rawNatural_target f.val X d J (PtoNE _ _ p)

end StableAdams.PrincipalizationPushforward
