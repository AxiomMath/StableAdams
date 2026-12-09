module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.IterateDiagram
public import StableAdams.AlgebraicTopology.HomotopyLimit.Cofinality.ParallelPair.ULift
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.PointedLevel
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.Cells
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA
open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv.Bar

noncomputable section
universe u
namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
set_option backward.isDefEq.respectTransparency false

variable {I A : Type u} [SmallCategory I] [SmallCategory A] (F : I ⥤ Spectrum.{u})

private abbrev lev (k : ℕ) := F ⋙ Spectrum.level k
private abbrev B (k : ℕ) := pointedLevelBar (lev F k)

private def cellSigma (k : ℕ) (n : SimplexCategoryᵒᵖ) (s : ptCircle.obj n)
    (σ : ComposableArrows I n.unop.len) : ((lev F k).obj (σ.obj 0)).obj n ⟶ (B F (k+1)).obj n where
  toFun x := (pointedBarCell (lev F (k+1)) n σ).toFun
    (((F.obj (σ.obj 0)).σ k).app n |>.toFun (PointedSmash.mk s x))
  map_point := by
    erw [PointedSmash.mk_point_right, Pointed.Hom.map_point, Pointed.Hom.map_point]

private def barSigmaApp (k : ℕ) (n : SimplexCategoryᵒᵖ) :
    PointedSmash.obj (ptCircle.obj n) ((B F k).obj n) ⟶ (B F (k+1)).obj n :=
  PointedSmash.lift (fun s x => (pointedBarCellDesc (lev F k) n (cellSigma F k n s)).toFun x)
    (fun x => by
      induction x using pointedBarCell_induction (lev F k) n with
      | hp => exact Pointed.Hom.map_point _
      | hc σ x =>
        rw [pointedBarCellDesc_apply]
        dsimp only [cellSigma]
        erw [PointedSmash.mk_point_left, Pointed.Hom.map_point, Pointed.Hom.map_point])
    (fun _ => Pointed.Hom.map_point _)

private theorem sigma_cell (k : ℕ) (n : SimplexCategoryᵒᵖ) (s : ptCircle.obj n)
    (σ : ComposableArrows I n.unop.len) (x : ((lev F k).obj (σ.obj 0)).obj n) :
    (barSigmaApp F k n).toFun (PointedSmash.mk s ((pointedBarCell (lev F k) n σ).toFun x)) =
      (pointedBarCell (lev F (k+1)) n σ).toFun
        (((F.obj (σ.obj 0)).σ k).app n |>.toFun (PointedSmash.mk s x)) := by
  exact pointedBarCellDesc_apply (lev F k) n (cellSigma F k n s) σ x

private def barSigma (k : ℕ) : smash ptCircle (B F k) ⟶ B F (k+1) where
  app := barSigmaApp F k
  naturality n m θ := PointedSmash.hom_ext fun s y => by
    change (barSigmaApp F k m).toFun (PointedSmash.mk ((ptCircle.map θ).toFun s) (((B F k).map θ).toFun y)) =
      ((B F (k+1)).map θ).toFun ((barSigmaApp F k n).toFun (PointedSmash.mk s y))
    induction y using pointedBarCell_induction (lev F k) n with
    | hp => repeat first | erw [Pointed.Hom.map_point] | erw [PointedSmash.mk_point_right]
    | hc σ x =>
      rw [pointedBarCell_map, sigma_cell, sigma_cell, pointedBarCell_map]
      apply congrArg
      let f := F.map (head σ θ.unop)
      have hf := congrFun (congrArg Pointed.Hom.toFun (NatTrans.congr_app (f.comm k) n)) (PointedSmash.mk s x)
      have ht := congrFun (congrArg Pointed.Hom.toFun (((F.obj _).σ k).naturality θ))
        (PointedSmash.mk s ((f.f k).app n |>.toFun x))
      exact ht.trans (congrArg (((F.obj _).E (k+1)).map θ).toFun hf.symm)

def barSpectrum : Spectrum.{u} where
  E := B F
  σ := barSigma F

def barSpectrumReindex (v : A ⥤ I) : barSpectrum (v ⋙ F) ⟶ barSpectrum F where
  f k := pointedLevelBarReindex v (lev F k)
  comm k := NatTrans.ext <| funext fun n => PointedSmash.hom_ext fun s y => by
    change ((pointedLevelBarReindex v (lev F (k+1))).app n).toFun
        ((barSigmaApp (v ⋙ F) k n).toFun (PointedSmash.mk s y)) =
      (barSigmaApp F k n).toFun (PointedSmash.mk s (((pointedLevelBarReindex v (lev F k)).app n).toFun y))
    induction y using pointedBarCell_induction (lev (v ⋙ F) k) n with
    | hp => repeat first | erw [Pointed.Hom.map_point] | erw [PointedSmash.mk_point_right]
    | hc σ x =>
      erw [sigma_cell, pointedBarCell_reindex, pointedBarCell_reindex, sigma_cell]
      rfl

theorem barSpectrumReindex_stableWeak (v : A ⥤ I) (h : ∀ i, WContr (nerve (StructuredArrow i v))) :
    Spectrum.IsStableWeakEquivalence (barSpectrumReindex F v) :=
  RelativeCategoryHammocks.levelWeak_le_stableWeak (fun k => reducedLevelBarReindex_weak v (lev F k) h)

theorem markedBarSpectrumReindex_stableWeak (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    Spectrum.IsStableWeakEquivalence (barSpectrumReindex
      (AsSmall.down ⋙ iterateDiagram (fractureAdamsOperation p q : Spectrum.Hom _ _)) largePair) :=
  barSpectrumReindex_stableWeak _ _ largePairComma_contractible

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
