module

public import StableAdams.AlgebraicTopology.Localization.Sphere.DegreeMap.Additivity
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitCoordinate.DegreeMap
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.ConnectiveComplexKTheory.CWTransport StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ConnectiveComplexKTheory.SingularSmash
open scoped Topology.Homotopy

noncomputable section
namespace StableAdams.LocalizedTwoSphere.LocalizationDegree
variable (n : ℕ) [NeZero n] (X : CofSp) (q : ℤ)

private theorem pinchFold_add_rel (a b : ℤ) :
    (pinchFold n (a+b)).1.HomotopicRel
      (concatSphere n (pinchSplit 0) (pinchFold n a) (pinchFold n b)).1 {sphereBase n} := by
  apply sphere_homotopic_of_hcls
  change hcls (pinchZ 0 (a+b) (tautLoop n)) =
    hcls (catAt 0 (pinchSplit 0) (pinchZ 0 a (tautLoop n)) (pinchZ 0 b (tautLoop n)))
  rw [hcls_catAt, hcls_pinchZ, hcls_pinchZ, hcls_pinchZ, ← zpow_add, add_comm a b]

theorem pinch_int_smul (s : ℤ) (x : sphereGroup n X q) :
    smashMap X q (singMap (pinchFold n s)) x = s • x := by
  let φ : ℤ →+ sphereGroup n X q :=
    { toFun := fun t => smashMap X q (singMap (pinchFold n t)) x
      map_zero' := (pinch_nat_smul n X q 0 x).trans (zero_smul _ x)
      map_add' := fun a b => (congrArg (fun f => f x)
        (smashMap_homotopic X q _ _ (pinchFold_add_rel n a b))).trans
          (concat_add n X q (pinchSplit 0) _ _ x) }
  have h : φ 1 = x := (pinch_nat_smul n X q 1 x).trans (one_smul _ x)
  have H := map_zsmul φ s (1 : ℤ)
  have hz : s • (1 : ℤ) = s := by simp
  rw [hz, h] at H
  exact H

end StableAdams.LocalizedTwoSphere.LocalizationDegree

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
open StableAdams.LocalizedTwoSphere.LocalizationDegree StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.MonoidalStableHomotopyCategory

private abbrev sphereCof : CofSp := fzC.obj (singFunctor.obj originalSphere)
abbrev nativeStableIntMap (s : ℤ) : ob sphereCof ⟶ ob sphereCof :=
  (singFunctor ⋙ freeH).map (nativeDegreeMap s)

theorem nativeStableIntMap_pmap (s : ℤ) (i : ℤ) (x : piH i (ob sphereCof)) :
    pmap i (nativeStableIntMap s) x = s • x := by
  let e := cofibrantToMonoidalHo.mapIso (λ_ sphereCof)
  let f := singFunctor.map (nativeDegreeMap s)
  have he : e.hom ≫ nativeStableIntMap s = (smashH (𝟙_ CofSp)).map f ≫ e.hom := by
    change cofibrantToMonoidalHo.map (λ_ sphereCof).hom ≫ cofibrantToMonoidalHo.map (fzC.map f) =
      cofibrantToMonoidalHo.map ((𝟙_ CofSp) ◁ fzC.map f) ≫ cofibrantToMonoidalHo.map (λ_ sphereCof).hom
    rw [← Functor.map_comp, ← Functor.map_comp, leftUnitor_naturality]
  let z := pmap i e.inv x
  have hz : pmap i e.hom z = x := by rw [show z = pmap i e.inv x from rfl, ← pmap_comp, e.inv_hom_id, pmap_id]
  have hs : pmap i ((smashH (𝟙_ CofSp)).map f) z = s • z := pinch_int_smul 2 (𝟙_ CofSp) i s z
  calc
    _ = pmap i (e.hom ≫ nativeStableIntMap s) z := by rw [pmap_comp, hz]
    _ = pmap i e.hom (s • z) := by rw [he, pmap_comp, hs]
    _ = s • x := (map_zsmul (pmap i e.hom) s z).trans (congrArg (s • ·) hz)

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
