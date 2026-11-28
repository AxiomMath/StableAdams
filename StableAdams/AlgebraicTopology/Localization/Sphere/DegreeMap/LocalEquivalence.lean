module

public import StableAdams.AlgebraicTopology.Localization.StableHomotopyCategory.HomotopyLowerBound
public import StableAdams.AlgebraicTopology.Localization.Sphere.DegreeMap.SmashHomology
import StableAdams.AlgebraicTopology.Localization.Sphere.DegreeMap.Additivity
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceIffSmash
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.Flat
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FibrantScalarInvertible
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Topology
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry
open StableAdams.IntervalObjectMappingCone StableAdams.MonoidalStableHomotopyCategory StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.ConnectiveComplexKTheory.CWTransport StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.SectionedFibrationClassification.CWedge StableAdams.SmashingLocalization StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SphereDegree

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.LocalizedTwoSphere.LocalizationDegree

def localFreeEquiv (p : ℕ) (q : ℤ) (K : PointedSSet.{0}) :
    (lpi p q ((freeSpectrum 0).obj K) : Type) ≃+ smashGroup (RpC p) q K :=
  (AddEquiv.ofBijective
    ((trueGroups q).map (Rp p ◁ cofRepπ.app ((freeSpectrum 0).obj K))).hom
    (Hom.trueGroups_bij _ (whiskerLeft_WOmega_of_cof' (Rp_cof p) _ (q_WOmega _)) q)).trans
      (Φ0 q (RpC p ⊗ fzC.obj K)).symm

set_option maxHeartbeats 400000 in
theorem localFreeEquiv_natural (p : ℕ) (q : ℤ) {K L : PointedSSet.{0}} (f : K ⟶ L)
    (x : lpi p q ((freeSpectrum 0).obj K)) :
    localFreeEquiv p q L (lpiMap p q ((freeSpectrum 0).map f) x) =
      smashMap (RpC p) q f (localFreeEquiv p q K x) := by
  apply (Φ0 q (RpC p ⊗ fzC.obj L)).injective
  simp only [localFreeEquiv, AddEquiv.trans_apply]
  erw [(Φ0 q (RpC p ⊗ fzC.obj L)).apply_symm_apply]
  change (trueGroups q).map (Rp p ◁ cofRepπ.app ((freeSpectrum 0).obj L))
      ((trueGroups q).map (Rp p ◁ cofRep.map ((freeSpectrum 0).map f)) x) =
    Φ0 q (RpC p ⊗ fzC.obj L)
      (pmap q (cofibrantToMonoidalHo.map (RpC p ◁ fzC.map f))
        ((Φ0 q (RpC p ⊗ fzC.obj K)).symm
          ((trueGroups q).map (Rp p ◁ cofRepπ.app ((freeSpectrum 0).obj K)) x)))
  rw [Φ0_natural, AddEquiv.apply_symm_apply]
  change (trueGroups q).map (Rp p ◁ cofRepπ.app ((freeSpectrum 0).obj L))
      ((trueGroups q).map (Rp p ◁ cofRep.map ((freeSpectrum 0).map f)) x) =
    (trueGroups q).map (Rp p ◁ (freeSpectrum 0).map f)
      ((trueGroups q).map (Rp p ◁ cofRepπ.app ((freeSpectrum 0).obj K)) x)
  have he := congrArg (fun g => (trueGroups q).map (Rp p ◁ g))
    (cofRepπ.naturality ((freeSpectrum 0).map f))
  simp only [MonoidalCategory.whiskerLeft_comp, Functor.map_comp] at he
  exact ConcreteCategory.congr_hom he x

theorem pinch_lpi_nat_smul (p : ℕ) (n : ℕ) [NeZero n] (q : ℤ) (s : ℕ)
    (x : lpi p q ((freeSpectrum 0).obj (sT (TopCat.of (CubeSphere n)) (sphereBase n)))) :
    lpiMap p q ((freeSpectrum 0).map (singMap (pinchFold n (s : ℤ)))) x = s • x := by
  apply (localFreeEquiv p q _).injective
  rw [localFreeEquiv_natural, map_nsmul, pinch_nat_smul]

theorem lpi_nsmul_bijective (p : ℕ) (E : SymmetricSpectrum) (q : ℤ)
    (s : {s : ℕ // 0 < s ∧ Nat.Coprime s p}) :
    Function.Bijective (fun x : lpi p q E => s.1 • x) := by
  exact ((rlp_genJp_terminal_iff_smul p _).1 (smash_omega_local p (cofRep_cofibrant E))).2 s q

theorem pinch_WJp_of_coprime (p : ℕ) (n : ℕ) [NeZero n] (s : ℕ)
    (hs : 0 < s) (hp : Nat.Coprime s p) :
    WJp p ((freeSpectrum 0).map (singMap (pinchFold n (s : ℤ)))) := by
  refine (WJp_iff_smash_WOmega p _).2 ((WOmega_iff_piSeq_omegaRep _).2 fun q => ?_)
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (lpiMap p q ((freeSpectrum 0).map (singMap (pinchFold n (s : ℤ)))))
  have he : (lpiMap p q ((freeSpectrum 0).map (singMap (pinchFold n (s : ℤ)))) : _ → _) =
      fun x => s • x := funext (pinch_lpi_nat_smul p n q s)
  rw [he]
  exact lpi_nsmul_bijective p _ q ⟨s, hs, hp⟩

def degreeSingMap (s : ℤ) (n : ℕ) [NeZero n] :
    sT (TopCat.of (CubeSphere n)) (sphereBase n) ⟶
      sT (TopCat.of (CubeSphere n)) (sphereBase n) :=
  singMap ⟨degreeMap s n, degreeMap_base s n⟩

theorem degreeSingMap_eq (s : ℤ) (n : ℕ) [NeZero n] :
    degreeSingMap s n = singMap (pinchFold n s) := rfl

theorem degree_WJp (p : ℕ) [Fact p.Prime] (s : ℤ)
    (hs : s ∈ StableAdams.ArithmeticFractureSquare.LocalizationCalculus.Spos p) (n : ℕ) [NeZero n] :
    WJp p ((freeSpectrum 0).map (degreeSingMap s n)) := by
  obtain ⟨hs0, hsp⟩ := (StableAdams.ArithmeticFractureSquare.LocalizationCalculus.mem_Spos p s).1 hs
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hs0.le
  have hm : 0 < m := by exact_mod_cast hs0
  have hmp : Nat.Coprime m p := Nat.coprime_comm.2
    ((Fact.out : p.Prime).coprime_iff_not_dvd.2 (by exact_mod_cast hsp))
  rw [degreeSingMap_eq]
  exact pinch_WJp_of_coprime p n m hm hmp

end StableAdams.LocalizedTwoSphere.LocalizationDegree
