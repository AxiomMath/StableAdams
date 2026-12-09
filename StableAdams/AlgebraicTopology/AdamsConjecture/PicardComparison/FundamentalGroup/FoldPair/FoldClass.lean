module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.Basic
public import StableAdams.AlgebraicTopology.Picard.PLocal.FamilyEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitLoopTransport.FiberHomotopyFunctor
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.PicardCoreUnitCoordinate
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

private abbrev foldFam (D U : CofSp) := (pushA fold2).obj (pairFam D U)

def foldFibreImageMap (p : ℕ) (D U : CofSp) :
    (foldPhi p).obj (SSet.Truncated.HomotopyCategory₂.mk (vtx p (foldFam D U))) ≅
      obP p D ⊗ obP p U :=
  ΦvtxIso p (foldFam D U) ≪≫ (obPF p).mapIso (foldFibreIsoMap D U) ≪≫
    (Functor.Monoidal.μIso (obPF p) D U).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem Φ_map_fold_pairRightMap (p : ℕ) (D U V : CofSp) (f : U ⟶ V) :
    (foldPhi p).map (cls (StableAdams.ConnectiveComplexKTheory.EvenSphere.famEdge p ((pushA fold2).map (pairRightMap D U V f)))) =
      (foldFibreImageMap p D U).hom ≫ (obP p D ◁ (obPF p).map f) ≫
        (foldFibreImageMap p D V).inv := by
  rw [StableAdams.ConnectiveComplexKTheory.EvenSphere.Φ_map_famEdge]
  let F := obPF p
  let T := (fib1 (C := CofSp)).obj (foldFam D U)
  let T' := (fib1 (C := CofSp)).obj (foldFam D V)
  let j : T ≅ D ⊗ U := foldFibreIsoMap D U
  let k : T' ≅ D ⊗ V := foldFibreIsoMap D V
  let f' : D ⊗ U ⟶ D ⊗ V := D ◁ f
  let raw : T ⟶ T' := (fib1 (C := CofSp)).map ((pushA fold2).map (pairRightMap D U V f))
  have h₁ : raw ≫ k.hom = j.hom ≫ f' := foldFibreIso_natural_map D U V f
  have h : raw = (j.hom ≫ f') ≫ k.inv := (k.eq_comp_inv).2 h₁
  change _ ≫ F.map raw ≫ _ = _
  rw [h, F.map_comp, F.map_comp, show f' = D ◁ f from rfl, Functor.Monoidal.map_whiskerLeft]
  simp only [foldFibreImageMap, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Functor.Monoidal.μIso_hom,
    Functor.Monoidal.μIso_inv, Category.assoc]
  rfl

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
