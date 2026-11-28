module

public import StableAdams.AlgebraicTopology.Localization.Sphere.TwoSphere.LocalSuspensionSpectrum
public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.GeneratorRelativeCW
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitLoopTransport.FiberHomotopyFunctor
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitCoordinate.UnitLoopCoordinateULift
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitLoopTransport.FoldSwap
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Topology
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.PicardFundamentalGroup StableAdams.PicardCoreUnitCoordinate
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.LocalSphereUnitEndomorphism StableAdams.PicardGammaSpace StableAdams.SectionedFibrationClassification.QCat
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.SectionedFibrationClassification
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.Telescope
open StableAdams.LocalizationTelescopeStages.UnitTransport
open StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.ArithmeticFractureSquare.AbelianPresentation StableAdams.ArithmeticFractureSquare.LocalizationCalculus
open StableAdams.ArithmeticFractureSquare.SphereDegreeGen StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing
open TauCeti
open StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

private abbrev foldCore (p : ℕ) := K (Pp p) (hmP p)

private abbrev foldCoreIncl (p : ℕ) :=
  coreIncl (S := InvertibleFiberCore.invertibleFull (Pp p) (hmP p))

local notation "Y" => SA (SA (𝟙_ CofSp))

set_option backward.isDefEq.respectTransparency false in
theorem originalUnitFoldLoopCoord_of_class_ulift_pLocalH2 (p s : ℕ) [Fact p.Prime]
    {X₀ : PtCGWH.{0}}
    (model : BasedHomotopyEquiv X₀ (localizedSphere p) X₀.pt (localizedSphere p).pt)
    (f : X₀ ⟶ X₀)
    (hH₂ : SSet.homologyMap
      (TopCat.toSSet.map (TopCat.ofHom (StableAdams.ArithmeticFractureSquare.StrictLocalization.uliftC.{1} f.toFun)))
      (ModuleCat.of (ULift.{1} (StableAdams.ArithmeticFractureSquare.PLocal.R p))
        (ULift.{1} (StableAdams.ArithmeticFractureSquare.PLocal.R p))) 2 = (s : ℤ) • 𝟙 _)
    (D V : CofSp) (g : V ⟶ V)
    (j : obP p V ≅ obP p Y)
    (hg : (obPF p).map g ≫ j.hom = j.hom ≫
      (specifiedComparison p model).inv ≫ (sigmaP p).map f ≫ (specifiedComparison p model).hom)
    (z : (foldCore p) _⦋0⦌)
    (ell : (Core.LMap z z) _⦋0⦌)
    (i : (foldPhi p).obj (vF (Pp p) (hmP p) z) ≅ obP p D ⊗ obP p V)
    (hclass : (foldPhi p).map (cls (loopEdgeX (foldCoreIncl p) z ell)) =
      i.hom ≫ (obP p D ◁ (obPF p).map g) ≫ i.inv)
    {uU : InvertibleComponents.vertex (qP (Pp p) (hmP p)) 1}
    (hU : InvertibleComponents.Unit (qP (Pp p) (hmP p)) uU)
    (e : (foldCore p) _⦋1⦌) (he₀ : (foldCore p).δ 1 e = z)
    (he₁ : (foldCore p).δ 0 e = coreVertex (Pp p) (hmP p) uU)
    (σ : (Core.LMap (coreVertex (Pp p) (hmP p) uU)
      (coreVertex (Pp p) (hmP p) uU)) _⦋0⦌)
    (hσ : picardLoopEdgeEquiv (Pp p) (hmP p) _ (SSet.π₀.mk σ) =
      congPath (Pp p) (hmP p) e he₀ he₁
        (picardLoopEdgeEquiv (Pp p) (hmP p) z (SSet.π₀.mk ell))) :
    (origUnitLoopCoord p hU (SSet.π₀.mk σ) : StableAdams.ArithmeticFractureSquare.PLocal.R p) = s := by
  let E := edgeIsoF (Pp p) (hmP p) e he₀ he₁
  let F := foldPhi p
  let U := unitImageIso p hU
  let jSwap := foldSwap p D V
  have h : unitLoopCoordinate (Pp p) (hmP p) _ (SSet.π₀.mk σ) =
      E.conjAut (unitLoopCoordinate (Pp p) (hmP p) z (SSet.π₀.mk ell)) := by
    rw [← zeroLoopAut_picard (Pp p) (hmP p) _ (SSet.π₀.mk σ), hσ,
      zeroLoopAut_conj, zeroLoopAut_picard]
  have hconj := congrArg (fun a => a.asIso.hom) h
  rw [Iso.conjAut_hom, Iso.conj_apply, unitLoopCoordinate_mk_hom] at hconj
  change _ = E.inv ≫ (unitLoopCoordinate (Pp p) (hmP p) z (SSet.π₀.mk ell)).asIso.hom ≫ E.hom
    at hconj
  rw [unitLoopCoordinate_mk_hom] at hconj
  let evaluation := jSwap ≪≫ i.symm ≪≫ F.mapIso E ≪≫ U
  have hedge : U.inv ≫ F.map (cls (loopEdgeX (foldCoreIncl p) _ σ)) ≫ U.hom =
      evaluation.inv ≫ ((obPF p).map g ▷ obP p D) ≫ evaluation.hom := by
    rw [hconj, F.map_comp, F.map_comp, hclass]
    simp only [evaluation, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc]
    have swap (k : obP p D ⊗ obP p V ⟶ 𝟙_ (HP p)) :
        jSwap.inv ≫ ((obPF p).map g ▷ obP p D) ≫ jSwap.hom ≫ k =
          (obP p D ◁ (obPF p).map g) ≫ k := by
      rw [← reassoc_of% (foldSwap_natural p D V g), Iso.inv_hom_id_assoc]
    simp only [swap]
  let k := whiskerRightIso j (obP p D)
  let comparison := (specifiedComparison p model).inv ≫ (sigmaP p).map f ≫
    (specifiedComparison p model).hom
  have hg' : (obPF p).map g ≫ j.hom = j.hom ≫ comparison := hg
  have hk : ((obPF p).map g ▷ obP p D) ≫ k.hom = k.hom ≫ (comparison ▷ obP p D) := by
    change ((obPF p).map g ▷ obP p D) ≫ (j.hom ▷ obP p D) =
      (j.hom ▷ obP p D) ≫ (comparison ▷ obP p D)
    rw [← comp_whiskerRight, ← comp_whiskerRight, hg']
  have hk' : k.hom ≫ (comparison ▷ obP p D) ≫ k.inv ≫ evaluation.hom =
      ((obPF p).map g ▷ obP p D) ≫ evaluation.hom := by
    rw [← reassoc_of% hk, Iso.hom_inv_id_assoc]
  apply origUnitLoopCoord_of_ulift_pLocalH2 p s model f hH₂ hU σ (k.symm ≪≫ evaluation)
  change U.inv ≫ F.map (cls (loopEdgeX (foldCoreIncl p) _ σ)) ≫ U.hom =
    (k.symm ≪≫ evaluation).inv ≫ (comparison ▷ obP p D) ≫ (k.symm ≪≫ evaluation).hom
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Category.assoc, hk']
  exact hedge

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
