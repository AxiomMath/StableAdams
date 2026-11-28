module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitCoordinate.SecondHomology
public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.HomotopyCategoryComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitCoordinate.DegreeMap
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.EilenbergMacLane.MooreSpace.WedgeHomotopyGroup
import StableAdams.AlgebraicTopology.Hurewicz.Comparison.Coefficients
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Existence
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularChain.DegreeMapHomology
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Topology
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitCoordinate.UnitAction
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Topology
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.PicardFundamentalGroup StableAdams.PicardCoreUnitCoordinate
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.LocalSphereUnitEndomorphism StableAdams.PicardGammaSpace StableAdams.SectionedFibrationClassification.QCat
open scoped Topology.Homotopy TensorProduct
open StableAdams.SectionedFibrationClassification
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.Telescope
open StableAdams.ArithmeticFractureSquare.AbelianPresentation StableAdams.ArithmeticFractureSquare.LocalizationCalculus
open StableAdams.ArithmeticFractureSquare.StrictLocalizationUniversality StableAdams.LocalizationTelescopeStages.UnitTransport
open StableAdams.ArithmeticFractureSquare.SphereDegreeGen StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing
open StableAdams.ArithmeticFractureSquare.SimpleRAcyclic TauCeti
open StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.SymSp

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

private abbrev markedPi2 (A : PtCGWH.{0}) := Additive (HomotopyGroup (Fin 2) A A.pt)

private def originalSphere_pi2_int : markedPi2 originalSphere ≃ₗ[ℤ] ℤ :=
  (((HomotopyGroup.homeomorphMulEquivOfEq (N := Fin 2) (sphereWedgeHomeo 2)
        (sphereWedgeHomeo_base 2)).toAdditive.trans
    (freeWedgeEquiv 0 PUnit).symm).trans (FreeAddCommGroup.uniqueEquiv PUnit)).toIntLinearEquiv

private def localizedSphere_pi2_R (p : ℕ) [Fact p.Prime] :
    markedPi2 (localizedSphere p) ≃ₗ[ℤ] StableAdams.ArithmeticFractureSquare.PLocal.R p := by
  let X : PtSp.{0} := StableAdams.LocalizationTelescopeStages.UnitTransport.forget.obj originalSphere
  let : SimplyConnectedSpace X.carrier := simplyConnectedSpace_cubeSphere (n := 2) (by decide)
  exact ((StableAdams.ArithmeticFractureSquare.NilpotentLocalization.piTensorEquiv (Spos p) (equivPLocal p).toRingEquiv X
    (isClosedHEP_sphereBase.{0} 2) originalSphere_hasPointedCWType 0).symm.trans
      (TensorProduct.congr originalSphere_pi2_int (LinearEquiv.refl ℤ _))).trans
    (TensorProduct.lid ℤ _)

private theorem localizedSphere_pi2_plocal_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (fun a : markedPi2 (localizedSphere p) => (1 : (StableAdams.ArithmeticFractureSquare.PLocal.R p)) ⊗ₜ[ℤ] a) := by
  let e := localizedSphere_pi2_R p
  let t := (LinearMap.mul' ℤ (StableAdams.ArithmeticFractureSquare.PLocal.R p)).comp
    (TensorProduct.map (LinearMap.id : StableAdams.ArithmeticFractureSquare.PLocal.R p →ₗ[ℤ] _) e.toLinearMap)
  intro a b hab
  apply e.injective
  have ht := congrArg t hab
  simp only [t, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.mul'_apply, one_mul] at ht
  exact ht

private theorem map_cubical_hurewicz2_plocal (p : ℕ) [Fact p.Prime] {A B : PtCGWH.{0}} (f : A ⟶ B)
    (a : markedPi2 A) :
    (singularCubicalHomologyIso (StableAdams.ArithmeticFractureSquare.PLocal.R p) (TopCat.of B) 2).hom
        (rankOneH2Map (StableAdams.ArithmeticFractureSquare.PLocal.R p) f ((singularCubicalHomologyIso (StableAdams.ArithmeticFractureSquare.PLocal.R p) (TopCat.of A) 2).inv
          (hurewiczR (StableAdams.ArithmeticFractureSquare.PLocal.R p) A.pt 0 (1 ⊗ₜ[ℤ] a)))) =
      hurewiczR (StableAdams.ArithmeticFractureSquare.PLocal.R p) B.pt 0
        (1 ⊗ₜ[ℤ] Additive.ofMul (HomotopyGroup.map f.toFun f.map_pt a.toMul)) := by
  have naturality := singularCubicalHomologyIso_hom_naturality (k := (StableAdams.ArithmeticFractureSquare.PLocal.R p))
    (TopCat.ofHom f.toFun) 2
  have val := congrArg (fun H => H ((singularCubicalHomologyIso (StableAdams.ArithmeticFractureSquare.PLocal.R p) (TopCat.of A) 2).inv
    (hurewiczR (StableAdams.ArithmeticFractureSquare.PLocal.R p) A.pt 0 (1 ⊗ₜ[ℤ] a)))) naturality
  have hn := hurewiczR_naturality (n := 0) (StableAdams.ArithmeticFractureSquare.PLocal.R p) f.toFun f.map_pt ((1 : (StableAdams.ArithmeticFractureSquare.PLocal.R p)) ⊗ₜ[ℤ] a)
  let e := singularCubicalHomologyIso (StableAdams.ArithmeticFractureSquare.PLocal.R p) (TopCat.of A) 2
  let v := hurewiczR (StableAdams.ArithmeticFractureSquare.PLocal.R p) A.pt 0 ((1 : (StableAdams.ArithmeticFractureSquare.PLocal.R p)) ⊗ₜ[ℤ] a)
  have e_inv : e.hom (e.inv v) = v := by
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id]
    rfl
  change _ =
    HomologicalComplex.homologyMap ((normalizedCubicalChainComplex (StableAdams.ArithmeticFractureSquare.PLocal.R p)).map
      (TopCat.ofHom f.toFun)) 2 (e.hom (e.inv v)) at val
  rw [e_inv] at val
  rw [LinearMap.lTensor_tmul] at hn
  exact val.trans hn

theorem originalSphere_basedHomotopic_of_localizedPLocalH2 (p : ℕ) [Fact p.Prime]
    (f g : originalSphere ⟶ localizedSphere p) (h : rankOneH2Map (StableAdams.ArithmeticFractureSquare.PLocal.R p) f = rankOneH2Map (StableAdams.ArithmeticFractureSquare.PLocal.R p) g) :
    f.toFun.HomotopicRel g.toFun {originalSphere.pt} := by
  apply originalSphere_basedHomotopic_of_pi2
  let X : PtSp.{0} := StableAdams.LocalizationTelescopeStages.UnitTransport.forget.obj originalSphere
  let : SimplyConnectedSpace X.carrier := simplyConnectedSpace_cubeSphere (n := 2) (by decide)
  let : SimplyConnectedSpace (localizedSphere p) :=
    StableAdams.ArithmeticFractureSquare.StrictLocalization.simplyConnectedSpace_LS (Spos p) X
  have hconn : ∀ k < 0 + 2, Subsingleton
      (HomotopyGroup (Fin k) (localizedSphere p) (localizedSphere p).pt) := by
    intro k hk
    interval_cases k
    · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (localizedSphere p).pt).mp inferInstance
    · exact (homotopyGroupEquivFundamentalGroupOfUnique (x := (localizedSphere p).pt)
        (Fin 1)).injective.subsingleton
  let a : markedPi2 originalSphere := Additive.ofMul ⟦tautLoop 2⟧
  have hf := map_cubical_hurewicz2_plocal p f a
  have hg := map_cubical_hurewicz2_plocal p g a
  rw [h] at hf
  exact congrArg Additive.toMul (localizedSphere_pi2_plocal_injective p
    ((hurewiczR_injective (n := 0) (StableAdams.ArithmeticFractureSquare.PLocal.R p) hconn) (hf.symm.trans hg)))

theorem localizedSphere_degree_homotopic_of_pLocalH2 (p : ℕ) [Fact p.Prime]
    (f : localizedSphere p ⟶ localizedSphere p) (s : ℤ)
    (h : rankOneH2Map (StableAdams.ArithmeticFractureSquare.PLocal.R p) f = s • 𝟙 _) :
    f.toFun.HomotopicRel (localizedDegreeMap p s).toFun {(localizedSphere p).pt} := by
  have hh : rankOneH2Map (StableAdams.ArithmeticFractureSquare.PLocal.R p) (etaCGWH (Spos p) originalSphere ≫ f) =
      rankOneH2Map (StableAdams.ArithmeticFractureSquare.PLocal.R p) (etaCGWH (Spos p) originalSphere ≫ localizedDegreeMap p s) := by
    rw [show etaCGWH (Spos p) originalSphere ≫ localizedDegreeMap p s =
        nativeDegreeMap s ≫ etaCGWH (Spos p) originalSphere from
      etaCGWH_natural (Spos p) (nativeDegreeMap s)]
    rw [rankOneH2Map_comp, rankOneH2Map_comp, h]
    have hs : rankOneH2Map (StableAdams.ArithmeticFractureSquare.PLocal.R p) (nativeDegreeMap s) = s • 𝟙 _ :=
      homologyMap_degreeMap' 2 (by decide) (StableAdams.ArithmeticFractureSquare.PLocal.R p) s
    rw [hs, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
  let X : PtSp.{0} := StableAdams.LocalizationTelescopeStages.UnitTransport.forget.obj originalSphere
  exact homotopicRel_of_comp_eta (Spos p) (localizedSphere p).pt X
    (StableAdams.ArithmeticFractureSquare.StrictLocalization.isSLocalHigh_LS (Spos p) X) f.map_pt
    (originalSphere_basedHomotopic_of_localizedPLocalH2 p _ _ hh)

theorem specifiedComparison_degree_square_of_pLocalH2 (p : ℕ) [Fact p.Prime]
    {X : PtCGWH.{0}}
    (model : BasedHomotopyEquiv X (localizedSphere p) X.pt (localizedSphere p).pt)
    (f : X ⟶ X) (s : ℤ) (h : rankOneH2Map (StableAdams.ArithmeticFractureSquare.PLocal.R p) f = s • 𝟙 _) :
    (sigmaP p).map f ≫ (specifiedComparison p model).hom =
      (specifiedComparison p model).hom ≫
        ((theta2 p).inv ≫ (sigmaP p).map (nativeDegreeMap s) ≫ (theta2 p).hom) := by
  have hOpp : rankOneH2Map (StableAdams.ArithmeticFractureSquare.PLocal.R p) (basedInverse model ≫ basedForward model) = 𝟙 _ := by
    have hHom := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := TopCat.ofHom (basedInverse model ≫ basedForward model).toFun)
      (g := 𝟙 (TopCat.of (localizedSphere p))) model.right.toHomotopy
      (ModuleCat.of (StableAdams.ArithmeticFractureSquare.PLocal.R p) (StableAdams.ArithmeticFractureSquare.PLocal.R p)) 2
    change rankOneH2Map (StableAdams.ArithmeticFractureSquare.PLocal.R p) (basedInverse model ≫ basedForward model) =
      SSet.homologyMap (TopCat.toSSet.map (𝟙 (TopCat.of (localizedSphere p))))
        (ModuleCat.of (StableAdams.ArithmeticFractureSquare.PLocal.R p) (StableAdams.ArithmeticFractureSquare.PLocal.R p)) 2 at hHom
    let L := TopCat.of (localizedSphere p)
    have mid : SSet.homologyMap (TopCat.toSSet.map (𝟙 L)) (ModuleCat.of (StableAdams.ArithmeticFractureSquare.PLocal.R p) (StableAdams.ArithmeticFractureSquare.PLocal.R p)) 2 =
        SSet.homologyMap (𝟙 (TopCat.toSSet.obj L)) (ModuleCat.of (StableAdams.ArithmeticFractureSquare.PLocal.R p) (StableAdams.ArithmeticFractureSquare.PLocal.R p)) 2 :=
      congrArg (fun k => SSet.homologyMap k (ModuleCat.of (StableAdams.ArithmeticFractureSquare.PLocal.R p) (StableAdams.ArithmeticFractureSquare.PLocal.R p)) 2) (TopCat.toSSet.map_id L)
    have last : SSet.homologyMap (𝟙 (TopCat.toSSet.obj L)) (ModuleCat.of (StableAdams.ArithmeticFractureSquare.PLocal.R p) (StableAdams.ArithmeticFractureSquare.PLocal.R p)) 2 =
        𝟙 (rankOneH2 (StableAdams.ArithmeticFractureSquare.PLocal.R p) (localizedSphere p)) := SSet.homologyMap_id (TopCat.toSSet.obj L) (ModuleCat.of (StableAdams.ArithmeticFractureSquare.PLocal.R p) (StableAdams.ArithmeticFractureSquare.PLocal.R p)) 2
    exact hHom.trans (mid.trans last)
  have hConj : rankOneH2Map (StableAdams.ArithmeticFractureSquare.PLocal.R p) (basedInverse model ≫ f ≫ basedForward model) = s • 𝟙 _ := by
    rw [rankOneH2Map_comp, rankOneH2Map_comp, h, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul, ← rankOneH2Map_comp, hOpp]
  obtain ⟨H⟩ := localizedSphere_degree_homotopic_of_pLocalH2 p
    (basedInverse model ≫ f ≫ basedForward model) s hConj
  have firstTrack : (f ≫ basedForward model).toFun.HomotopyRel
      (((basedForward model ≫ basedInverse model) ≫ f ≫ basedForward model).toFun) {X.pt} :=
    (ContinuousMap.HomotopyRel.compContinuousMap model.left (f ≫ basedForward model).toFun).symm
  have secondTrack :
      (((basedForward model ≫ basedInverse model) ≫ f ≫ basedForward model).toFun).HomotopyRel
      (basedForward model ≫ localizedDegreeMap p s).toFun {X.pt} := by
    rw [Category.assoc]
    exact StableAdams.ArithmeticFractureSquare.StrictLocalizationUniversality.HomotopyRel.precomp
      (X := StableAdams.LocalizationTelescopeStages.UnitTransport.forget.obj X) H
      (basedForward model).toFun (basedForward model).map_pt
  exact specifiedComparison_degree_square p model f s (firstTrack.trans secondTrack)

set_option backward.isDefEq.respectTransparency false in
theorem origUnitLoopCoord_of_pLocalH2 (p s : ℕ) [Fact p.Prime]
    {X : PtCGWH.{0}}
    (model : BasedHomotopyEquiv X (localizedSphere p) X.pt (localizedSphere p).pt)
    (f : X ⟶ X)
    (hH₂ : rankOneH2Map (StableAdams.ArithmeticFractureSquare.PLocal.R p) f = (s : ℤ) • 𝟙 _)
    {uU : InvertibleComponents.vertex (qP (Pp p) (hmP p)) 1}
    (hU : InvertibleComponents.Unit (qP (Pp p) (hmP p)) uU)
    (σ : (Core.LMap (coreVertex (Pp p) (hmP p) uU)
      (coreVertex (Pp p) (hmP p) uU)) _⦋0⦌)
    {Y : HP p}
    (evaluation : obP p (SA (SA (𝟙_ CofSp))) ⊗ Y ≅ 𝟙_ (HP p))
    (edge : (unitImageIso p hU).inv ≫
        (Φ p).map (cls (loopEdgeX (coreIncl (S := InvertibleFiberCore.invertibleFull
          (Pp p) (hmP p))) _ σ)) ≫ (unitImageIso p hU).hom =
      evaluation.inv ≫
        ((specifiedComparison p model).inv ≫ (sigmaP p).map f ≫
          (specifiedComparison p model).hom) ▷ Y ≫ evaluation.hom) :
    (origUnitLoopCoord p hU (SSet.π₀.mk σ) : StableAdams.ArithmeticFractureSquare.PLocal.R p) = s := by
  have h := specifiedComparison_degree_square_of_pLocalH2 p model f (s : ℤ) hH₂
  have he : (specifiedComparison p model).inv ≫ (sigmaP p).map f ≫
        (specifiedComparison p model).hom =
      (theta2 p).inv ≫ (sigmaP p).map (nativeDegreeMap (s : ℤ)) ≫ (theta2 p).hom :=
    (congrArg ((specifiedComparison p model).inv ≫ ·) h).trans
      ((specifiedComparison p model).inv_hom_id_assoc _)
  rw [origUnitLoopCoord_mk, edge, he, shiftedDegreeMap_coordinate]

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
