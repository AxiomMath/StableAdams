module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphericalClass.Basic
import StableAdams.AlgebraicTopology.Hurewicz.Comparison.Coefficients
import Std.Internal.Order.Automation
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory AlgebraicTopology StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.SimpleRAcyclic
open TauCeti TensorProduct
universe u
namespace StableAdams.RankOneFiberDegree

/-- A nonzero homology map out of a sufficiently connected source exhibits
a nonzero rational spherical class on the target. -/
theorem hasRationalSphericalClass_of_nonzero_homologyMap {Y X : TopCat.{u}}
    (f : Y ⟶ X) (k : ℕ) (y : Y)
    (hy : ∀ j < k+2, Subsingleton (HomotopyGroup (Fin j) Y y))
    (hn : SSet.homologyMap (TopCat.toSSet.map f)
      (ModuleCat.of (ULift.{u} ℚ) (ULift.{u} ℚ)) (k+2) ≠ 0) :
    HasRationalSphericalClass X k := by
  let R := ULift.{u} ℚ
  by_contra hw
  have hz (v : Additive (HomotopyGroup (Fin (k+2)) X (f y))) :
      HomotopyGroup.cubicalHurewiczHom R (k+1) v = 0 := by
    by_contra h
    exact hw ⟨f y, v, h⟩
  have hR (t : R ⊗[ℤ] Additive (HomotopyGroup (Fin (k+2)) X (f y))) :
      hurewiczR R (f y) k t = 0 := by
    induction t using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul r v => rw [hurewiczR_tmul, hz, smul_zero]
    | add a b ha hb => rw [map_add, ha, hb, add_zero]
  have hc : HomologicalComplex.homologyMap ((normalizedCubicalChainComplex R).map f) (k+2) = 0 := by
    ext z
    obtain ⟨t, rfl⟩ := (Killing.hurewiczR_bijective R hy).surjective z
    exact (Killing.hurewiczR_naturality R (n := k) f.hom (x := y) rfl t).trans (hR _)
  apply hn
  change HomologicalComplex.homologyMap ((singularChains R).map f) (k+2) = 0
  apply (cancel_mono (singularCubicalHomologyIso R X (k+2)).hom).1
  rw [singularCubicalHomologyIso_hom_naturality, hc]
  simp

end StableAdams.RankOneFiberDegree
