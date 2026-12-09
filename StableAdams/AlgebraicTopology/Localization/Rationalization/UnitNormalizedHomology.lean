module

public import StableAdams.AlgebraicTopology.Localization.Rationalization.FiberSequence
public import StableAdams.AlgebraicTopology.Localization.Rationalization.UnitHomology
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKRational
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.RigidReedyU.AbsFib StableAdams.ArithmeticFractureSquare.Serre

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

theorem isRatHomologyEquiv_singRealizationMap {K L : SSet.{u}}
    (f : K ⟶ L) (hf : IsRatHomologyEquiv f) :
    IsRatHomologyEquiv (TopCat.toSSet.map (SSet.toTop.map f)) := by
  intro n
  have := hf n
  have := isRatHomologyEquiv_of_isWeakEquivalence _
    (KanQuillen.isWeakEquivalence_unit K) n
  have := isRatHomologyEquiv_of_isWeakEquivalence _
    (KanQuillen.isWeakEquivalence_unit L) n
  have hsq : f ≫ sSetTopAdj.unit.app L =
      sSetTopAdj.unit.app K ≫ TopCat.toSSet.map (SSet.toTop.map f) :=
    sSetTopAdj.unit.naturality f
  have : IsIso (SSet.homologyMap (sSetTopAdj.unit.app K) QMod.{u} n ≫
      SSet.homologyMap (TopCat.toSSet.map (SSet.toTop.map f)) QMod.{u} n) := by
    rw [← SSet.homologyMap_comp, ← hsq, SSet.homologyMap_comp]
    infer_instance
  exact IsIso.of_isIso_comp_left (SSet.homologyMap (sSetTopAdj.unit.app K) QMod.{u} n) _

def rationalUnitNormalizedHomologyIso (K : SSet.{u}) [SSet.KanComplex K]
    (x : K _⦋0⦌) (h0 : Subsingleton K.π₀)
    (h1 : ∀ y, Subsingleton (KanCx.π K 1 y)) (k : ℕ) :
    NH Qu.{u} k (TopCat.toSSet.obj (SSet.toTop.obj K)) ≅
      NH Qu.{u} k (TopCat.toSSet.obj (rationalRealization.obj K)) := by
  have : IsIso (nH Qu.{u} k (TopCat.toSSet.map (TopCat.ofHom (aU K)))) :=
    isIso_nH_of_isIso_homologyMap _ _ _
      (isRatHomologyEquiv_singRealizationMap (ratCompletionUnit K)
        (isRatHomologyEquiv_ratCompletionUnit K x h0 h1))
  exact asIso (nH Qu.{u} k (TopCat.toSSet.map (TopCat.ofHom (aU K))))

@[simp] theorem rationalUnitNormalizedHomologyIso_hom (K : SSet.{u}) [SSet.KanComplex K]
    (x : K _⦋0⦌) (h0 : Subsingleton K.π₀)
    (h1 : ∀ y, Subsingleton (KanCx.π K 1 y)) (k : ℕ) :
    (rationalUnitNormalizedHomologyIso K x h0 h1 k).hom =
      nH Qu.{u} k (TopCat.toSSet.map (TopCat.ofHom (aU K))) := rfl

end StableAdams.RankOneFiberDegree
