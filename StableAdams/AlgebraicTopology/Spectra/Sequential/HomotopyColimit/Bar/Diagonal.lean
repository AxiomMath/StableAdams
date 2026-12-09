module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.Cells
import all StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.ReducedLevel
import Batteries.Tactic.OpenPrivate
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.RightMappingSpace
import Std.Internal.Order.Automation

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Bisimplicial
open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv.Bar StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.BarCof StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray

open private points sectionMap from StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.ReducedLevel

local instance : Bisimplicial.diag.{u}.IsLeftAdjoint := Bisimplicial.adjunction.isLeftAdjoint

variable {I : Type u} [SmallCategory I] {F : I ⥤ PtSSet.{u}}

def barCoconeBis (c : Cocone F) :
    bar (F ⋙ PtSSet.toSSet) ⟶ cIn (PtSSet.toSSet.obj c.pt) where
  app n := {
    app m := TypeCat.ofHom (fun x => ((c.ι.app (x.1.obj 0)).app m).toFun x.2)
    naturality _ _ θ := ConcreteCategory.hom_ext _ _ (fun x =>
      NatTrans.naturality_apply (PtSSet.toSSet.map (c.ι.app (x.1.obj 0))) θ x.2) }
  naturality n n' θ := by
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
    have w := congrFun (congrArg Pointed.Hom.toFun
      (NatTrans.congr_app (c.w (head x.1 θ.unop)) m)) x.2
    exact w

private def bisToPoint (B : BisSet.{u}) : B ⟶ cIn (Δ[0] : SSet.{u}) where
  app n := toPt (B.obj n)
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

abbrev bisBaseSection (F : I ⥤ PtSSet.{u}) := barMap (sectionMap F)
abbrev bisBasePoint (_F : I ⥤ PtSSet.{u}) := bisToPoint (bar (points I))
abbrev reducedBarBis (F : I ⥤ PtSSet.{u}) :=
  pushout (bisBaseSection F) (bisBasePoint F)

private def constBisMap {A B : SSet.{u}} (f : A ⟶ B) : cIn A ⟶ cIn B :=
  (Functor.const SimplexCategoryᵒᵖ).map f

def reducedBarCoconeBis (c : Cocone F) :
    reducedBarBis F ⟶ cIn (PtSSet.toSSet.obj c.pt) :=
  pushout.desc (barCoconeBis c) (constBisMap (PtSSet.basepoint c.pt)) (by
    refine NatTrans.ext (funext fun n => NatTrans.ext (funext fun m =>
      ConcreteCategory.hom_ext _ _ fun x => ?_))
    exact ((c.ι.app (x.1.obj 0)).app m).map_point)

private def outPushIso {C : Type*} [Category C] [HasPushouts C]
    {A B D E : C} (f : A ⟶ B) (g : A ⟶ D) (g' : A ⟶ E) (e : D ≅ E)
    (hg : g ≫ e.hom = g') : pushout f g ≅ pushout f g' where
  hom := pushout.map f g f g' (𝟙 B) e.hom (𝟙 A)
    (by simp) (by simpa using hg)
  inv := pushout.map f g' f g (𝟙 B) e.inv (𝟙 A)
    (by simp) (by simp [← hg])
  hom_inv_id := by
    apply pushout.hom_ext <;> simp [pushout.map]
  inv_hom_id := by
    apply pushout.hom_ext <;> simp [pushout.map]

private theorem diagBisBasePoint (F : I ⥤ PtSSet.{u}) :
    Bisimplicial.diag.map (bisBasePoint F) =
      toPt (real (points I)) ≫ (diagCIn (Δ[0] : SSet.{u})).inv := by
  apply (cancel_mono (diagCIn (Δ[0] : SSet.{u})).hom).mp
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The pointed realization used by the spectrum bar is the diagonal
of the bisimplicial quotient. -/
def diagReducedBarIso (F : I ⥤ PtSSet.{u}) :
    reducedLevelBar F ≅ Bisimplicial.diag.obj (reducedBarBis F) :=
  outPushIso (barBaseSection F) (toPt _) (Bisimplicial.diag.map (bisBasePoint F))
    (diagCIn (Δ[0] : SSet.{u})).symm (diagBisBasePoint F).symm ≪≫
  PreservesPushout.iso Bisimplicial.diag (bisBaseSection F) (bisBasePoint F)

theorem diagReducedBarIso_inl (F : I ⥤ PtSSet.{u}) :
    pushout.inl (barBaseSection F) (toPt _) ≫ (diagReducedBarIso F).hom =
      Bisimplicial.diag.map (pushout.inl (bisBaseSection F) (bisBasePoint F)) := by
  unfold diagReducedBarIso
  simp only [Iso.trans_hom, outPushIso, pushout.map, pushout.inl_desc_assoc,
    Category.id_comp]
  exact PreservesPushout.inl_iso_hom _ _ _

theorem diagReducedBarIso_inr (F : I ⥤ PtSSet.{u}) :
    pushout.inr (barBaseSection F) (toPt _) ≫ (diagReducedBarIso F).hom =
      (diagCIn (Δ[0] : SSet.{u})).inv ≫
        Bisimplicial.diag.map (pushout.inr (bisBaseSection F) (bisBasePoint F)) := by
  unfold diagReducedBarIso
  simp only [Iso.trans_hom, Category.assoc, outPushIso, pushout.map, pushout.inr_desc_assoc]
  exact congrArg ((diagCIn (Δ[0] : SSet.{u})).inv ≫ ·)
    (PreservesPushout.inr_iso_hom Bisimplicial.diag (bisBaseSection F) (bisBasePoint F))

abbrev reducedBarCoconeDiag (c : Cocone F) : reducedLevelBar F ⟶ PtSSet.toSSet.obj c.pt :=
  (diagReducedBarIso F).hom ≫ Bisimplicial.diag.map (reducedBarCoconeBis c) ≫
    (diagCIn _).hom

theorem reducedBarCoconeDiag_inl (c : Cocone F) :
    pushout.inl (barBaseSection F) (toPt _) ≫ reducedBarCoconeDiag c =
      Bisimplicial.diag.map (barCoconeBis c) ≫ (diagCIn _).hom := by
  unfold reducedBarCoconeDiag
  rw [← Category.assoc, ← Category.assoc, diagReducedBarIso_inl, ← Functor.map_comp]
  rw [reducedBarCoconeBis, pushout.inl_desc]

theorem reducedBarCoconeDiag_inr (c : Cocone F) :
    pushout.inr (barBaseSection F) (toPt _) ≫ reducedBarCoconeDiag c =
      PtSSet.basepoint c.pt := by
  unfold reducedBarCoconeDiag
  rw [← Category.assoc, ← Category.assoc, diagReducedBarIso_inr]
  simp only [Category.assoc, ← Functor.map_comp, reducedBarCoconeBis, pushout.inr_desc]
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
  rfl

theorem reducedBarCoconeDiag_eq (c : Cocone F) (d : pointedLevelBar F ⟶ c.pt)
    (hd : ∀ (m : SimplexCategoryᵒᵖ) (σ : ComposableArrows I m.unop.len)
        (x : (F.obj (σ.obj 0)).obj m),
      (d.app m).toFun ((pointedBarCell F m σ).toFun x) = ((c.ι.app (σ.obj 0)).app m).toFun x) :
    reducedBarCoconeDiag c = PtSSet.toSSet.map d := by
  apply pushout.hom_ext
  · rw [reducedBarCoconeDiag_inl]
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact (hd m x.1 x.2).symm
  · rw [reducedBarCoconeDiag_inr]
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
    have he : x = (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0) :
        (Δ[0] : SSet.{u}).obj m) := Subsingleton.elim _ _
    subst x
    exact (d.app m).map_point.symm

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
