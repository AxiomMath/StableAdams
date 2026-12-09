module

public import StableAdams.AlgebraicTopology.Picard.Even.RankMap
public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Simplices
import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Counit
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma
open StableAdams.SectionedFibrationClassification StableAdams.PicardGammaSpace

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev d₀ : SimplexCategoryᵒᵖ := op ⦋0⦌
private abbrev one := FinPt.of 1
private abbrev picProjection (p : ℕ) [Fact p.Prime] :=
  PicardSpectrum.coreProjection (presentation p) (monoidalPresentation p)

def picardRankValue (p : ℕ) [Fact p.Prime] (x : (picardGamma p).level 1 _⦋0⦌) : RankGroup :=
  GrouplikeOmegaSpectrum.hmEval RankGroup (π₀.mk (((rankGamma p).hom.app one).app d₀ x))

private theorem picardRankValue_unit (p : ℕ) [Fact p.Prime] (x : (picardGamma p).level 1 _⦋0⦌) :
    picardRankValue p x = componentDegree p
      (mapπ₀ (PtSSet.toSSet.map ((PicardSpectrum.parametrizedUnit (presentation p)
        (monoidalPresentation p)).hom.app one)) (π₀.mk x)) := by
  let U := PtSSet.toSSet.map ((PicardSpectrum.parametrizedUnit (presentation p)
    (monoidalPresentation p)).hom.app one)
  let R := PtSSet.toSSet.map ((parametrizedRank p).hom.app one)
  have e := (congrArg (mapπ₀ R) (mapπ₀_mk U x)).trans (mapπ₀_mk R (U.app d₀ x))
  exact (congrArg (GrouplikeOmegaSpectrum.hmEval RankGroup) e).symm.trans
    (parametrizedRank_coordinate p (mapπ₀ U (π₀.mk x)))

theorem commaFibreVertex_base {B : Type 1} [SmallCategory B] {Z : SSet.{1}}
    (P : Z ⟶ nerve B) (b : B) (z : (CommaRect.Eb P b : SSet.{1}) _⦋0⦌) :
    (P.app d₀ z.val).obj (Fin.last 0) = b :=
  congrArg (fun u : ComposableArrows B 0 ↦ u.obj (Fin.last 0))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (ContrFiber.fib_ι_q P (CommaRect.bv b)) d₀) z)

private theorem fibreIncl_ofPair_zero {B : Type 1} [SmallCategory B] {Z : SSet.{1}}
    (P : Z ⟶ nerve B) (b : B) (z : (CommaRect.Eb P b : SSet.{1}) _⦋0⦌) :
    (CommaRect.incl P b).app d₀ z =
      CommaRect.ofPair P z.val (eqToHom (commaFibreVertex_base P b z)) := by
  apply CommaRect.ext_simplex P
  · rw [CommaRect.fst_ofPair]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (CommaRect.incl_fst P b) d₀) z
  · rw [CommaRect.snd_ofPair]
    let y : ComposableArrows (Over b) 0 := (Functor.const (Fin 1)).obj (Over.mk (𝟙 b))
    let x : ComposableArrows B 0 := y ⋙ Over.forget b
    have hbase : P.app d₀ z.val = x := ConcreteCategory.congr_hom
      (NatTrans.congr_app (ContrFiber.fib_ι_q P (CommaRect.bv b)) d₀) z
    have hconst : CommaRect.overChain x (𝟙 b) = y := (CommaRect.eq_overChain y).symm
    have ho : CommaRect.overChain (P.app d₀ z.val)
        (eqToHom (commaFibreVertex_base P b z)) = CommaRect.overChain x (𝟙 b) := by
      rw [CommaRect.overChain_congr hbase, eqToHom_trans]
      rfl
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (CommaRect.incl_snd P b) d₀) z).trans
      (hconst.symm.trans ho.symm)

theorem picardRankValue_focused (p : ℕ) [Fact p.Prime] {n : ℕ}
    (z : InvertibleComponents.vertex (picProjection p) n)
    (f : FinPt.of n ⟶ FinPt.of 1) :
    picardRankValue p (((GammaNormalize.quotientMap (PicardGamma.diagram (picProjection p))).app one).app d₀
      (CommaRect.ofPair (picProjection p) z.val
        (eqToHom (commaFibreVertex_base (picProjection p) (CoCart.pt n) z) ≫
          InvertibleComponents.baseMap.{1} f))) =
      componentDegree p (PicardSpectrum.parametrizedComponents (presentation p) (monoidalPresentation p)
        (InvertibleComponents.act (picProjection p)
          (InvertiblePresentation.properties (presentation p) (monoidalPresentation p)).1 f (π₀.mk z))) := by
  let P := picProjection p
  let hl := (InvertiblePresentation.properties (presentation p) (monoidalPresentation p)).1
  let hm := (InvertiblePresentation.properties (presentation p) (monoidalPresentation p)).2
  let D := PicardGamma.diagram P
  let g := InvertibleComponents.baseMap.{1} f
  let c := (CommaRect.incl P (CoCart.pt n)).app d₀ z
  let Q := GammaNormalize.quotientMap D
  let x := (Q.app (FinPt.of n)).app d₀ c
  let y := (Q.app one).app d₀
    (CommaRect.ofPair P z.val (eqToHom (commaFibreVertex_base P (CoCart.pt n) z) ≫ g))
  let U := PtSSet.toSSet.map ((PicardSpectrum.parametrizedUnit (presentation p)
    (monoidalPresentation p)).hom.app one)
  have hc : (D.map f).app d₀ c =
      CommaRect.ofPair P z.val (eqToHom (commaFibreVertex_base P (CoCart.pt n) z) ≫ g) :=
    (congrArg ((D.map f).app d₀) (fibreIncl_ofPair_zero P (CoCart.pt n) z)).trans
      (CommaRect.LBmap_ofPair P g z.val _)
  have hQ : (picardGamma p).act f d₀ x = y :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Q.naturality f) d₀) c).symm.trans
      (congrArg ((Q.app one).app d₀) hc)
  let a := InvertibleComponents.act P hl f (π₀.mk z)
  have ha : PicardGammaComponents.components P hl hm one a = π₀.mk y :=
    (PicardGammaComponents.components_natural P hl hm f (π₀.mk z)).trans (congrArg π₀.mk hQ)
  have hp : PicardSpectrum.parametrizedComponents (presentation p) (monoidalPresentation p) a =
      mapπ₀ U (PicardGammaComponents.components P hl hm one a) := rfl
  exact (picardRankValue_unit p y).trans (congrArg (componentDegree p)
    (((congrArg (mapπ₀ U) ha).symm).trans hp.symm))

end StableAdams.EvenPicardSpectrum.MayRectification
