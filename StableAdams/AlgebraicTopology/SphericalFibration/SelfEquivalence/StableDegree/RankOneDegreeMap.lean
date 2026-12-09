module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.StableDegree.SubdivisionLoop
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.Degree.UnitDegree
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitCoordinate.DegreeMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitCoordinate.SecondHomology
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitCoordinate.SelfMapDescent
import StableAdams.AlgebraicTopology.Hurewicz.Comparison.Coefficients
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Topology
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.StableDegree.BottomHomotopyAction
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitCoordinate.UnitLoopCoordinate
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Topology TensorProduct AlgebraicTopology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree StableAdams.ArithmeticFractureSquare.SimpleRAcyclic
open StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing TauCeti
open StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero
open StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.SphereDegreeGen StableAdams.ArithmeticFractureSquare.AbelianPresentation
open StableAdams.LocalizationTelescopeStages.UnitTransport StableAdams.ArithmeticFractureSquare.StrictLocalizationUniversality
open StableAdams.ArithmeticFractureSquare.LocalizationCalculus StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open scoped TensorProduct Topology.Homotopy

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

private theorem H2_of_pi2 {A : PtCGWH.{0}} (f : A ⟶ A) (R : Type) [CommRing R] (s : ℤ)
    (hc : ∀ k < 0+2, Subsingleton (HomotopyGroup (Fin k) A A.pt))
    (hπ : ∀ x : Additive (HomotopyGroup (Fin 2) A A.pt),
      (HomotopyGroup.mapHom (N := Fin 2) f.toFun f.map_pt).toAdditive x = s • x) :
    rankOneH2Map R f = s • 𝟙 _ := by
  let e := singularCubicalHomologyIso R (TopCat.of A) 2
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  obtain ⟨t, ht⟩ := hurewiczR_surjective R hc (e.hom x)
  have H := congrArg (fun φ => φ x) (singularCubicalHomologyIso_hom_naturality (k := R) (TopCat.ofHom f.toFun) 2)
  change e.hom (rankOneH2Map R f x) =
    HomologicalComplex.homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom f.toFun)) 2 (e.hom x) at H
  change e.hom (rankOneH2Map R f x) = e.hom (s • x)
  rw [H, map_zsmul, ← ht, hurewiczR_naturality R f.toFun f.map_pt]
  rw [← map_zsmul]
  apply congrArg (hurewiczR R A.pt 0)
  clear ht
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul r a =>
    rw [LinearMap.lTensor_tmul]
    change r ⊗ₜ[ℤ] ((HomotopyGroup.mapHom f.toFun f.map_pt).toAdditive a) = _
    rw [hπ, TensorProduct.tmul_smul]
  | add x y hx hy => rw [map_add, hx, hy, smul_add]

variable (p : ℕ) [Fact p.Prime]
private abbrev X := singularLocalTwoSphere p
private abbrev V := nativeUnaryRealCGWH p
private abbrev f (g : SM (X p) 1) : V p ⟶ V p :=
  ⟨(nativeConstantLabelAtPoint (X p) g).f, (nativeConstantLabelAtPoint (X p) g).map_pt⟩

private theorem native_rank_one_conn (k : ℕ) (hk : k < 0+2) :
    Subsingleton (HomotopyGroup (Fin k) (V p) (V p).pt) := by
  let Y : PtSp.{0} := StableAdams.LocalizationTelescopeStages.UnitTransport.forget.obj originalSphere
  let : SimplyConnectedSpace Y.carrier := simplyConnectedSpace_cubeSphere (n := 2) (by decide)
  let : SimplyConnectedSpace (localizedSphere p) := StrictLocalization.simplyConnectedSpace_LS (Spos p) Y
  let e := nativeUnarySpecifiedModel p 0
  let h : ContinuousMap.HomotopyEquiv _ _ :=
    ⟨e.toFun, e.invFun, ⟨e.left.toHomotopy⟩, ⟨e.right.toHomotopy⟩⟩
  let y := e.toFun (V p).pt
  have : Subsingleton (HomotopyGroup (Fin k) (localizedSphere p) y) := by
    interval_cases k
    · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero y).mp inferInstance
    · exact (homotopyGroupEquivFundamentalGroupOfUnique (x := y) (Fin 1)).injective.subsingleton
  exact (homotopyEquivHomotopyGroupEquiv h (V p).pt k).injective.subsingleton

theorem nativeRankOneLabel_H2_of_degree (g : SM (X p) 1) (s : ℤ)
    (hs : (originalMayPositiveLabelDegree p 0 g : PLocal.R p) = s) :
    rankOneH2Map (PLocal.R p) (f p g) = s • 𝟙 _ := by
  apply H2_of_pi2 _ _ _ (native_rank_one_conn p)
  intro x
  apply (originalMayNativeBottomCoord p 0).injective
  have H := nativeConstantLabelAtPoint_bottomAction p 0 g x
  refine H.trans (Eq.trans ?_ (map_zsmul (originalMayNativeBottomCoord p 0) s x).symm)
  rw [hs, zsmul_eq_mul, mul_comm]
  rfl

theorem nativeRankOneSuspendedLabel_degreeSquare (g : SM (X p) 1) (s : ℤ)
    (hs : (originalMayPositiveLabelDegree p 0 g : PLocal.R p) = s) :
    (obPF p).map (nativePositiveSuspendedLabel (X p) g) ≫
      (specifiedComparison p (nativeUnarySpecifiedModel p 0)).hom =
    (specifiedComparison p (nativeUnarySpecifiedModel p 0)).hom ≫
      (theta2 p).inv ≫ (sigmaP p).map (nativeDegreeMap s) ≫ (theta2 p).hom :=
  specifiedComparison_degree_square_of_pLocalH2 p _ (f p g) s (nativeRankOneLabel_H2_of_degree p g s hs)

end StableAdams.EvenPicardSpectrum.MayRectification
