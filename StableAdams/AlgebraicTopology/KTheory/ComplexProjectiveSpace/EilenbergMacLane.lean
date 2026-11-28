module

public import StableAdams.Topology.Grassmannian.CWType
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.NormalizerBar.LineBarHigherHomotopy
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.HomotopicRelOfTwoSkeletonEq
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpace
public import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.TensorPower
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.HomotopicRelOfTwoSkeletonEq
public import StableAdams.Topology.CWComplex.HomotopyExtension.Point
public import StableAdams.AlgebraicTopology.Localization.Acyclicity.HomologyEquivalenceTensor
public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
public import StableAdams.AlgebraicTopology.KTheory.BU.SecondHomology
public import StableAdams.AlgebraicTopology.KTheory.BU.GrassmannianSimplyConnected
public import StableAdams.AlgebraicTopology.KTheory.Connective.OrthogonalProjectionPi0
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.PiTwoPower
public import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.TensorPowerPi2
public import StableAdams.Topology.Homotopy.BasepointChange.RectifyAlongPath
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.SimplyConnected
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.HomotopicOfPi2Eq

@[expose] public section

open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.HigherEM
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable StableAdams.SequentialMappingCone.GeometricGrassmannianCW
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture
open private lineGrassmannian_piHigher from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.NormalizerBar.LineBarHigherHomotopy

abbrev nativeProjectiveBase := stgG 1 1 (standardPlane 1)

def nativeProjectiveEM : BasedHomotopyEquiv (KA ℤ 0) (Ginf 1) (kPt _ _) nativeProjectiveBase := by
  apply Classical.choice
  let a := (nonempty_pi2_Ginf_mulEquiv_int (n := 1) (by decide) nativeProjectiveBase).some.toAdditive.symm
  obtain ⟨F,hF,_,hW⟩ := (higher_eilenberg_maclane_construction ℤ 0).2.2.2.2.2.2
    (Ginf 1) nativeProjectiveBase (fun j hj => by
      obtain ⟨k,rfl⟩ : ∃ k, j = k+3 := ⟨j-3,by omega⟩
      exact lineGrassmannian_piHigher _ _) a.toAddMonoidHom
  exact ⟨((hW (fun j hj => by
    match j with
    | 0 => exact HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
    | 1 => exact SphereDegreeGen.subsingleton_pi1_of_simplyConnected _
    | k+2 => omega) a.bijective).2 (ginf_hasPointedCWType _ _)).choose⟩

open CategoryTheory StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.ArithmeticFractureSquare.Serre
open private line from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.HomotopicRelOfTwoSkeletonEq

theorem fractureAdamsOperation_stableProjectiveTensorPower_square (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (J : Vec 1) (hJ : Iv J 0 = 1) (e : C(Ginf 1,line p q J)) :
    ((SSet.toTop.map (placMarkedUnaryZeroAdams p q J)).hom.comp e).Homotopic
      (e.comp (stableProjectiveTensorPower q)) := by
  let u := nativeProjectiveEM
  let m := (SSet.toTop.map (placMarkedUnaryZeroAdams p q J)).hom
  let t := stableProjectiveTensorPower q
  let x := kPt ℤ 0
  let z := u.toFun x
  let _ := placMarkedRFUnary_simplyConnected p q hpq J
  let δ := PathConnectedSpace.somePath (m (e z)) (e z)
  let η := PathConnectedSpace.somePath (t z) z
  let _ := kCW ℤ 0
  have hep : NDR.IsClosedHEP.{1} ({x} : Set (KA ℤ 0)) := by
    apply CWHEP.isClosedHEP_of_homeomorph (Homeomorph.Set.univ _)
      (T := {⟨x,trivial⟩})
    · ext y
      simp
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    exact CWHEP.isClosedHEP_singleton_cw.{0,1} (C := Set.univ) ⟨x,trivial⟩
  obtain ⟨f,hf,Hf,Af⟩ := rectifyBasepoint_alongPath x hep ((m.comp e).comp u.toFun) δ
  obtain ⟨g,hg,Hg,Ag⟩ := rectifyBasepoint_alongPath x hep ((e.comp t).comp u.toFun) (η.map e.continuous)
  have H := placMarkedRFLine_homotopic_of_EMSource_piTwo_eq p q hpq J hJ
    (ContinuousMap.HomotopyEquiv.refl (KA ℤ 0)) x rfl (e z) f g hf hg (by
      funext c
      let v := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map u.toFun rfl c
      have ht := stableProjectiveTensorPower_piTwo q z η v
      rw [SimplyConnectedRComparison.map_eq_sffc01] at ht
      rw [← Af 2 c,← Ag 2 c]
      erw [← StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply (m.comp e) rfl u.toFun rfl,
        ← StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply m rfl e rfl,
        ← StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply (e.comp t) rfl u.toFun rfl,
        ← StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply e rfl t rfl]
      rw [placMarkedUnaryZeroAdams_piTwo_power p q hpq J (by omega) (e z) δ,basepointChange_map]
      change _ = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map e rfl (basepointChange η 2 (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map t rfl v))
      rw [ht]
      exact ((StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom e rfl).map_pow v q).symm)
  have K := (Hf.trans (H.trans Hg.symm)).comp (ContinuousMap.Homotopic.refl u.invFun)
  have R : (u.toFun.comp u.invFun).Homotopic (ContinuousMap.id _) := ⟨u.right.toHomotopy⟩
  exact ((ContinuousMap.Homotopic.refl (m.comp e)).comp R.symm).trans
    (K.trans ((ContinuousMap.Homotopic.refl (e.comp t)).comp R))

end StableAdams.PLocalStableAdamsConjecture
