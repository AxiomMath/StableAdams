module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.Spectrum
import all StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.Spectrum
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.Cells
import Batteries.Tactic.OpenPrivate

@[expose] public section

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv.Bar

noncomputable section
universe u
namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
set_option backward.isDefEq.respectTransparency false
open private lev B barSigmaApp sigma_cell from StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.Spectrum

variable {I A : Type u} [SmallCategory I] [SmallCategory A] {F : I ⥤ Spectrum.{u}}

private def descApp (c : Cocone F) (k : ℕ) (n : SimplexCategoryᵒᵖ) :
    (B F k).obj n ⟶ (c.pt.E k).obj n :=
  pointedBarCellDesc (lev F k) n (fun σ => ((c.ι.app (σ.obj 0)).f k).app n)

private theorem desc_cell (c : Cocone F) (k : ℕ) (n : SimplexCategoryᵒᵖ)
    (σ : ComposableArrows I n.unop.len) (x : ((F.obj (σ.obj 0)).E k).obj n) :
    (descApp c k n).toFun ((pointedBarCell (lev F k) n σ).toFun x) =
      (((c.ι.app (σ.obj 0)).f k).app n).toFun x :=
  pointedBarCellDesc_apply _ _ _ _ _

private def descLevel (c : Cocone F) (k : ℕ) : B F k ⟶ c.pt.E k where
  app := descApp c k
  naturality n m θ := by
    apply pointedBarCell_hom_ext
    intro σ x
    change (descApp c k m).toFun (((B F k).map θ).toFun _) =
      ((c.pt.E k).map θ).toFun ((descApp c k n).toFun _)
    erw [pointedBarCell_map, desc_cell, desc_cell]
    let t := head σ θ.unop
    let j := σ.obj (θ.unop.toOrderHom 0)
    have w := congrFun (congrArg Pointed.Hom.toFun (NatTrans.congr_app
      (congrArg (fun f => Spectrum.Hom.f f k) (c.w t)) n)) x
    have nat := congrFun (congrArg Pointed.Hom.toFun (((c.ι.app j).f k).naturality θ))
      (((F.map t).f k).app n |>.toFun x)
    exact nat.trans (congrArg ((c.pt.E k).map θ).toFun w)

def barSpectrumDesc (c : Cocone F) : barSpectrum F ⟶ c.pt where
  f := descLevel c
  comm k := NatTrans.ext <| funext fun n => PointedSmash.hom_ext fun s y => by
    change (descApp c (k+1) n).toFun ((barSigmaApp F k n).toFun (PointedSmash.mk s y)) =
      ((c.pt.σ k).app n).toFun (PointedSmash.mk s ((descApp c k n).toFun y))
    induction y using pointedBarCell_induction (lev F k) n with
    | hp => repeat first | erw [Pointed.Hom.map_point] | erw [PointedSmash.mk_point_right]
    | hc σ x =>
      erw [sigma_cell, desc_cell, desc_cell]
      exact congrFun (congrArg Pointed.Hom.toFun (NatTrans.congr_app ((c.ι.app (σ.obj 0)).comm k) n))
        (PointedSmash.mk s x)

theorem barSpectrumDesc_cell (c : Cocone F) (k : ℕ) (n : SimplexCategoryᵒᵖ)
    (σ : ComposableArrows I n.unop.len) (x : ((F.obj (σ.obj 0)).E k).obj n) :
    (((barSpectrumDesc c).f k).app n).toFun ((pointedBarCell (F ⋙ Spectrum.level k) n σ).toFun x) =
      (((c.ι.app (σ.obj 0)).f k).app n).toFun x :=
  desc_cell c k n σ x

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
