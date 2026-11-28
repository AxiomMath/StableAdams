module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.DescentNatTrans
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Basic
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.FiberType
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
noncomputable section
universe u
namespace StableAdams.BlockQuotientDescent

theorem zero_grade_component_pointedHE (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u})
    (h : IsSectioned X A) {n : ℕ} (I : Vec n)
    (q : NatSet (factors X I) (sections A.X n I)) (S : RS n)
    (hz : ∀ j : Crd S, I.val j.val.succ = 0) :
    IsPtdHE (compF q S) (ptF (factors X I) S) (secF (sections A.X n I) S (bF q)) := by
  haveI : ∀ j : Crd S, Subsingleton ((factors X I).Y j.val) :=
    fun j ↦ realizedFactors_zero X (fun i ↦ I.val i.succ) j.val (hz j)
  haveI : Subsingleton (Fobj (factors X I) S) :=
    ⟨fun x y ↦ funext fun j ↦ Subsingleton.elim _ _⟩
  obtain ⟨v, hv⟩ := StableAdams.RigidSubsetReedyRealization.sectioned_fibre_type A X h n I S (bF q)
  obtain ⟨hv₀, w, hw₀, hvw, hwv⟩ := hv
  have he : w = compF q S := by
    apply ContinuousMap.ext
    intro x
    have hx : x = ptF (factors X I) S := Subsingleton.elim _ _
    rw [hx]
    exact hw₀.trans (compF_ptF q S).symm
  rw [he] at hvw hwv
  exact ⟨compF_ptF q S, v, hv₀, hwv, hvw⟩

theorem rawNatural_zero_component (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u})
    (h : IsSectioned X A) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)
    (p : NE (factors X I) (sections A.X m I)) (S : RS n)
    (hz : ∀ j : Crd S, (MonoidGamma.push d I).val j.val.succ = 0) :
    IsPtdHE (compF (nat (rawNatural A.X X d I p)) S)
      (ptF (factors X (MonoidGamma.push d I)) S)
      (secF (sections A.X n (MonoidGamma.push d I)) S
        (bF (nat (rawNatural A.X X d I p)))) :=
  zero_grade_component_pointedHE A X h (MonoidGamma.push d I) _ S hz

end StableAdams.BlockQuotientDescent
