module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Generator.FractureModel
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.HomotopyCategoryMap
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.Conjugation
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.DegreeZero
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.StableHomotopyGroup.PositiveEvenDegree
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture

theorem placConjAdams_nonnegativeEven (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (s : _) (n : ℕ) (x : (kuLocalRankPullback p : Spectrum.{1}).stableHomotopyGroup (2*(n : ℤ))) :
    stableHomotopyGroupHoMap (2*(n : ℤ)) (hoConjugate (fractureAdamsOperation p q) s) x = q^n • x := by
  cases n with
  | zero =>
    simpa using placConjAdams_piZero_allSource p q hpq s x
  | succ k =>
    have hd : 2*((k+1 : ℕ) : ℤ) = ((2*k : ℕ) : ℤ)+2 := by push_cast; ring
    revert x
    rw [hd]
    intro y
    have h := hoConjugate_stableGroup_zsmul (fractureAdamsOperation p q) s (((2*k : ℕ) : ℤ)+2)
      ((q^(k+1) : ℕ) : ℤ) (fun z => by
        rw [stableHomotopyGroupHoMap_ofSpectrumMap, natCast_zsmul]
        exact placMarkedAdams_stablePiEven p q hpq k z) y
    simpa only [natCast_zsmul] using h

end StableAdams.PLocalStableAdamsConjecture
