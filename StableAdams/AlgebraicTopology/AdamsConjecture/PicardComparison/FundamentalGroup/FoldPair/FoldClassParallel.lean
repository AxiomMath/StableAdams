module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.FoldClass
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.PicardCoreUnitCoordinate
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

private theorem inverse_composite_iso {C : Type*} [Category C] {A B P Q : C}
    (i : A ≅ P) (j : B ≅ Q) (f g : P ⟶ Q) [IsIso f]
    (a b : A ⟶ B) [IsIso a]
    (ha : a = i.hom ≫ f ≫ j.inv) (hb : b = i.hom ≫ g ≫ j.inv) :
    inv a ≫ b = j.hom ≫ (inv f ≫ g) ≫ j.inv := by
  rw [← cancel_epi a, IsIso.hom_inv_id_assoc, hb]
  conv_rhs => rw [ha]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc]

def foldedRightMapClass (p : ℕ) (D : CofSp) {U V : CofSp} (f : U ⟶ V) :=
  (foldPhi p).map (cls (StableAdams.ConnectiveComplexKTheory.EvenSphere.famEdge p ((pushA fold2).map (pairRightMap D U V f))))

theorem foldedRightMapClass_isIso (p : ℕ) (D : CofSp) {U V : CofSp} (f : U ⟶ V)
    [IsIso ((obPF p).map f)] : IsIso (foldedRightMapClass p D f) := by
  change IsIso ((foldPhi p).map (cls (StableAdams.ConnectiveComplexKTheory.EvenSphere.famEdge p
    ((pushA fold2).map (pairRightMap D U V f)))))
  rw [Φ_map_fold_pairRightMap]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem foldedRightMapClass_cut (p : ℕ) (D : CofSp) {U V : CofSp} (a b : U ⟶ V)
    [IsIso ((obPF p).map a)] [IsIso (foldedRightMapClass p D a)] :
    inv (foldedRightMapClass p D a) ≫ foldedRightMapClass p D b =
      (foldFibreImageMap p D V).hom ≫
        (inv (obP p D ◁ (obPF p).map a) ≫ (obP p D ◁ (obPF p).map b)) ≫
        (foldFibreImageMap p D V).inv :=
  inverse_composite_iso (foldFibreImageMap p D U) (foldFibreImageMap p D V)
    (obP p D ◁ (obPF p).map a) (obP p D ◁ (obPF p).map b)
    (foldedRightMapClass p D a) (foldedRightMapClass p D b)
    (Φ_map_fold_pairRightMap p D U V a) (Φ_map_fold_pairRightMap p D U V b)

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
