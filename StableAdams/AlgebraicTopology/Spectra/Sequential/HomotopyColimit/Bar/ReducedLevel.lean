module

public import StableAdams.AlgebraicTopology.BarConstruction.Simplicial.WeakInvariance
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.RealizedStructureMap
public import StableAdams.AlgebraicTopology.BarConstruction.Simplicial.Cofinality
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.BaseChange
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Coproduct
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.PushoutGluing
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.BarCof
open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv.Bar

noncomputable section
universe u
namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
set_option backward.isDefEq.respectTransparency false

variable {I A : Type u} [SmallCategory I] [SmallCategory A]

private abbrev points (I : Type u) [SmallCategory I] := (Functor.const I).obj (Δ[0] : SSet.{u})

private def sectionMap (F : I ⥤ PtSSet.{u}) : points I ⟶ F ⋙ PtSSet.toSSet where
  app i := PtSSet.basepoint (F.obj i)
  naturality i j f := by
    ext n x
    exact ((F.map f).app n).map_point.symm

def barBaseSection (F : I ⥤ PtSSet.{u}) :
    real (points I) ⟶ real (F ⋙ PtSSet.toSSet) :=
  Bisimplicial.diag.map (barMap (sectionMap F))

private def forgetLabel (F : I ⥤ PtSSet.{u}) : F ⋙ PtSSet.toSSet ⟶ points I where
  app _ := ThmA.toPt _
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem barBaseSection_retract (F : I ⥤ PtSSet.{u}) :
    barBaseSection F ≫ Bisimplicial.diag.map (barMap (forgetLabel F)) = 𝟙 _ := by
  ext n x
  exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim (α := (Δ[0] : SSet.{u}).obj n) _ _))

instance (F : I ⥤ PtSSet.{u}) : Mono (barBaseSection F) :=
  mono_of_mono_fac (barBaseSection_retract F)

def reducedLevelBar (F : I ⥤ PtSSet.{u}) : SSet.{u} :=
  pushout (barBaseSection F) (ThmA.toPt _)

variable (uF : A ⥤ I) (F : I ⥤ PtSSet.{u})

private theorem baseSection_natural :
    barBaseSection (uF ⋙ F) ≫ Bisimplicial.diag.map (barReindex uF (F ⋙ PtSSet.toSSet)) =
      Bisimplicial.diag.map (barReindex uF (points I)) ≫ barBaseSection F := by
  ext n x
  rfl

def reducedLevelBarReindex : reducedLevelBar (uF ⋙ F) ⟶ reducedLevelBar F :=
  pushout.map _ _ _ _ (Bisimplicial.diag.map (barReindex uF (F ⋙ PtSSet.toSSet)))
    (𝟙 _) (Bisimplicial.diag.map (barReindex uF (points I))) (baseSection_natural uF F)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

theorem reducedLevelBarReindex_weak (h : ∀ i, ThmA.WContr (nerve (StructuredArrow i uF))) :
    SSetW.IsWeakEquivalence (reducedLevelBarReindex uF F) :=
  SimplicialModelFunctionComplex.isWeakEquivalence_pushoutMap _ _ _ _ _ _ _ (baseSection_natural uF F)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (bar_cofinal _ _ h)
    (bar_cofinal _ _ h) (SSetW.isWeakEquivalence_id _)

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
