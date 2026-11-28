module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpace
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphericalClass.PowerDetection
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphericalClass.RationalEvenHomotopy
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.PiEvenPower
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.RankOneFiberDegree StableAdams.ConnectiveComplexKTheory.GammaBar TauCeti

namespace StableAdams.PLocalStableAdamsConjecture

/-- A single nonzero rational spherical class on the analytic leg detects the
marked Adams operation in the stable range on the replaced arithmetic section. -/
theorem placMarkedUnaryZeroAdams_piEven_of_one_spherical_class (p q : ℕ)
    [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) (J : Vec 1) (k : ℕ) (hm : k+1 ≤ Iv J 0)
    (witness : let Z := rationalSourceRealization.obj (((hatAn p (wittComplexEmbedding q)
      (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)).X.sec 1 J).obj (zeroRS 1))
      ∃ (b : Z) (g : Additive (HomotopyGroup (Fin (2*k+2)) Z b)),
        HomotopyGroup.cubicalHurewiczHom (ULift.{1} ℚ) (2*k+1) g ≠ 0) :
    let f := (SSet.toTop.map (placMarkedUnaryZeroAdams p q J)).hom
    ∀ x (δ : Path (f x) x) (v : HomotopyGroup (Fin (2*k+2)) _ x),
      Serre.basepointChange δ (2*k+2) (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl v) = v ^ (q^(k+1)) := by
  have hc : J ≠ GradedPermCat.zv (FinPt.of 1) := by
    intro h
    subst J
    exact Nat.not_succ_le_zero k hm
  obtain ⟨b, g, hg⟩ := witness
  obtain ⟨e⟩ := markedHatAn_piEven_rationalCoordinate p q hpq J hc k hm b
  exact placMarkedUnaryZeroAdams_piEven_of_rational p q hpq J k hm
    (markedHatAn_piEven_power_of_one_spherical_class p q hpq J hc k b
      e.toAddMonoidHom e.injective g hg)

end StableAdams.PLocalStableAdamsConjecture
