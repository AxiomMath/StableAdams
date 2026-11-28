module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.PointedLevel
import all StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.PointedLevel
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.BaseChange
import Batteries.Tactic.OpenPrivate

@[expose] public section

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA
open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv.Bar

noncomputable section
universe u
namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
set_option backward.isDefEq.respectTransparency false
open private simplexPoint from StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.PointedLevel

variable {I : Type u} [SmallCategory I] (F : I ⥤ PtSSet.{u}) (n : SimplexCategoryᵒᵖ)
private abbrev cellMap := pushout.inl (barBaseSection F) (toPt _)
private abbrev evalPush :=
  ((evaluation _ _).obj n).map_isPushout (IsPushout.of_hasPushout (barBaseSection F) (toPt _))

def pointedBarCell (σ : ComposableArrows I n.unop.len) :
    (F.obj (σ.obj 0)).obj n ⟶ (pointedLevelBar F).obj n where
  toFun x := (cellMap F).app n ⟨σ, x⟩
  map_point := by
    have h := ConcreteCategory.congr_hom (evalPush F n).w ⟨σ, simplexPoint n⟩
    exact h.trans (congrArg ((barPoint F).app n) (Subsingleton.elim _ _))

variable {Z : Pointed.{u}} (k : ∀ σ : ComposableArrows I n.unop.len, (F.obj (σ.obj 0)).obj n ⟶ Z)

private def onCells : (real (F ⋙ PtSSet.toSSet)).obj n ⟶ (Z : Type u) :=
  TypeCat.ofHom fun x => (k x.1).toFun x.2

private def onPoint : (Δ[0] : SSet.{u}).obj n ⟶ (Z : Type u) := TypeCat.ofHom fun _ => Z.point

private theorem onCells_base : (barBaseSection F).app n ≫ onCells F n k =
    (toPt _).app n ≫ onPoint (Z := Z) n := by
  ext x
  exact (k x.1).map_point

def pointedBarCellDesc : (pointedLevelBar F).obj n ⟶ Z where
  toFun := (evalPush F n).desc _ _ (onCells_base F n k)
  map_point := ConcreteCategory.congr_hom ((evalPush F n).inr_desc _ _ (onCells_base F n k)) (simplexPoint n)

theorem pointedBarCellDesc_apply (σ : ComposableArrows I n.unop.len) (x : (F.obj (σ.obj 0)).obj n) :
    (pointedBarCellDesc F n k).toFun ((pointedBarCell F n σ).toFun x) = (k σ).toFun x :=
  ConcreteCategory.congr_hom ((evalPush F n).inl_desc _ _ (onCells_base F n k)) ⟨σ, x⟩

theorem pointedBarCell_hom_ext {f g : (pointedLevelBar F).obj n ⟶ Z}
    (h : ∀ σ x, f.toFun ((pointedBarCell F n σ).toFun x) = g.toFun ((pointedBarCell F n σ).toFun x)) :
    f = g := by
  have eq : (TypeCat.ofHom f.toFun : (reducedLevelBar F).obj n ⟶ Z.X) = TypeCat.ofHom g.toFun := by
    apply (evalPush F n).hom_ext
    · ext x
      exact h x.1 x.2
    · ext x
      obtain rfl : x = simplexPoint n := Subsingleton.elim (α := (Δ[0] : SSet.{u}).obj n) _ _
      exact f.map_point.trans g.map_point.symm
  exact Pointed.Hom.ext (funext (ConcreteCategory.congr_hom eq))

theorem pointedBarCell_induction {P : (pointedLevelBar F).obj n → Prop}
    (hp : P ((pointedLevelBar F).obj n).point)
    (hc : ∀ σ x, P ((pointedBarCell F n σ).toFun x)) (y : (pointedLevelBar F).obj n) : P y := by
  rcases Types.eq_or_eq_of_isPushout (evalPush F n) y with ⟨x, hx⟩ | ⟨x, hx⟩
  · exact hx ▸ hc x.1 x.2
  · have eq : x = simplexPoint n := Subsingleton.elim (α := (Δ[0] : SSet.{u}).obj n) _ _
    subst x
    exact hx ▸ hp

theorem pointedBarCell_map {m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (σ : ComposableArrows I n.unop.len) (x : (F.obj (σ.obj 0)).obj n) :
    ((pointedLevelBar F).map θ).toFun ((pointedBarCell F n σ).toFun x) =
      (pointedBarCell F m ((SimplexCategory.toCat.map θ.unop).toFunctor ⋙ σ)).toFun
        (((F.obj (σ.obj (θ.unop.toOrderHom 0))).map θ).toFun
          (((F.map (head σ θ.unop)).app n).toFun x)) :=
  (NatTrans.naturality_apply (cellMap F) θ ⟨σ, x⟩).symm

theorem pointedBarCell_reindex {A : Type u} [SmallCategory A] (v : A ⥤ I)
    (σ : ComposableArrows A n.unop.len) (x : (F.obj (v.obj (σ.obj 0))).obj n) :
    ((pointedLevelBarReindex v F).app n).toFun ((pointedBarCell (v ⋙ F) n σ).toFun x) =
      (pointedBarCell F n (σ ⋙ v)).toFun x := by
  have h : cellMap (v ⋙ F) ≫ reducedLevelBarReindex v F =
      Bisimplicial.diag.map (SignedWordHammockDiagram.BarCof.barReindex v (F ⋙ PtSSet.toSSet)) ≫ cellMap F := by
    simp [cellMap, reducedLevelBarReindex, pushout.map]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h n) ⟨σ, x⟩

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
