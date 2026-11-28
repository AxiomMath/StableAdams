module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
public import Mathlib.Algebra.Homology.QuasiIso
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.FoldAction.Basic
public import StableAdams.Algebra.Homology.EilenbergZilber.AlexanderWhitneyShuffle
public import StableAdams.AlgebraicTopology.SingularHomology.HomologyEquiv.SequentialUnion
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
public import StableAdams.Algebra.Homology.EilenbergZilber.DiagonalQuasiIso
public import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Opposite
open scoped Simplicial

namespace StableAdams.McDuffSegalGroupCompletion.IntegralBar

open StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.EilenbergZilber
open StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.EilenbergZilber.BisimplicialObject

abbrev linZ (X : StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.BisSet.{1}) :
    BisimplicialObject (ModuleCat.{1} (ULift.{1} ℤ)) :=
  X ⋙ (SimplicialObject.whiskering _ _).obj (sigmaConst.obj liftedIntegerCoefficient)

abbrev linZMap {X Y : StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.BisSet.{1}} (f : X ⟶ Y) :
    linZ X ⟶ linZ Y := Functor.whiskerRight f _

def diagLinIsoZ (X : StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.BisSet.{1}) :
    diag.obj (linZ X) ≅ StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj X ⋙
      sigmaConst.obj liftedIntegerCoefficient :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {Δ Δ'} θ => by
    erw [Category.comp_id, Category.id_comp]
    change (sigmaConst.obj liftedIntegerCoefficient).map ((X.map θ).app Δ) ≫
        (sigmaConst.obj liftedIntegerCoefficient).map ((X.obj Δ').map θ) =
      (sigmaConst.obj liftedIntegerCoefficient).map ((X.map θ).app Δ ≫ (X.obj Δ').map θ)
    rw [Functor.map_comp])

def chainLinArrowIsoZ {X Y : StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.BisSet.{1}} (f : X ⟶ Y) :
    Arrow.mk (F₂.map (linZMap f)) ≅
      Arrow.mk (SSet.chainComplexMap (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map f) liftedIntegerCoefficient) :=
  Arrow.isoMk ((alternatingFaceMapComplex _).mapIso (diagLinIsoZ X))
    ((alternatingFaceMapComplex _).mapIso (diagLinIsoZ Y)) (by
      ext n : 1
      simp only [Arrow.mk_hom, HomologicalComplex.comp_f, Functor.mapIso_hom,
        alternatingFaceMapComplex_map_f, diagLinIsoZ]
      erw [Category.comp_id, Category.id_comp]
      rfl)

theorem quasiIso_diagMap_cols {X Y : StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.BisSet.{1}} (f : X ⟶ Y)
    (h : ∀ p : ℕ, QuasiIso (SSet.chainComplexMap (f.app (op ⦋p⦌)) liftedIntegerCoefficient)) :
    QuasiIso (SSet.chainComplexMap (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map f) liftedIntegerCoefficient) :=
  (quasiIso_iff_of_arrow_mk_iso _ _ (chainLinArrowIsoZ f)).mp
    (StableAdams.ConnectiveComplexKTheory.quasiIso_diag_of_columns _ fun p => h p)

def Acyclic (X : SSet.{1}) : Prop :=
  QuasiIso (SSet.chainComplexMap (StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA.toPt X) liftedIntegerCoefficient)

theorem acyclic_of_wcontr {X : SSet.{1}} (h : StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA.WContr X) :
    Acyclic X :=
  StableAdams.ArithmeticFractureSquare.SimplicialModel.quasiIso_chainComplexMap_of_weakEquivalence _ h (ULift.{1} ℤ)

def homology_isColimit {K : ℕ ⥤ ChainComplex (ModuleCat.{1} (ULift.{1} ℤ)) ℕ}
    {c : Cocone K} (hc : IsColimit c) (q : ℕ) :
    IsColimit ((HomologicalComplex.homologyFunctor _ (.down ℕ) q).mapCocone c) :=
  isColimitOfPreserves _ hc

end StableAdams.McDuffSegalGroupCompletion.IntegralBar
