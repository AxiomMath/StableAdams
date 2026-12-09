module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.RigidNerveGalois
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.Galois.FullSubcategoryConjugation
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.TeichmullerFrobeniusSquare
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# The points bridge intertwines the field automorphisms with the semilinear source action

* `galPt_eq_gPts`: the semilinear action `galPt` is, definitionally, `gPts` for the Galois structure
  `gDN (galSN ·)` of the `ℂ`-form `(S, N)` rigid nerves;
* `ptsBaseChangeIso_gPts`: hence (morphism level) `preNat ρ⁻¹ ≫ ptsBaseChangeIso = ptsBaseChangeIso ≫ gPts ρ`;
* **`ptsBaseChangeIso_srcN`**: for every coefficient functor `C` (in particular `C_p`), after `C` and `ULift` the points
  bridge carries the action of `ρ⁻¹` on the integral complex points to the semilinear source action
  `srcN (galSN ·) C ρ` on `ptsE C` of the `ℂ`-form rigid nerves.
-/

open CategoryTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.AlgebraicPermutativeCategories.GradedPermCat

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) (ρ : Gal ℂ) (h : lftC (fixedSN.rigN J S))

/-- `galPt` is `gPts` for `gDN (galSN ·)`. -/
theorem galPt_eq_gPts (k : SimplexCategoryᵒᵖ) (y : Pt ((rigN fixedSN J S).obj k).hom) :
    galPt J S k ρ y =
      (gPts (strOf (rX J S h)) ρ (gDN (fun ρ => galSN ρ) ρ J S h).hom (gDN_str _ ρ J S h)).app k y := rfl

set_option maxHeartbeats 8000000 in
/-- **The points bridge intertwines `ρ⁻¹` with `gPts ρ`** (morphism level). -/
theorem ptsBaseChangeIso_gPts :
    (preNat (ρ⁻¹).toRingHom).app (rigC PZ CT hRT J S) ≫ (ptsBaseChangeIso J S).hom =
      (ptsBaseChangeIso J S).hom ≫ gPts (strOf (rX J S h)) ρ (gDN (fun ρ => galSN ρ) ρ J S h).hom (gDN_str _ ρ J S h) :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ptsBaseChangeIso_gal J S k ρ x)

set_option maxHeartbeats 8000000 in
/-- **The completed points bridge intertwines `ρ⁻¹` with the semilinear source action `srcN`.** -/
theorem ptsBaseChangeIso_srcN (C : SSet.{0} ⥤ SSet.{0}) :
    SSet.uliftFunctor.{1, 0}.map (C.map ((preNat (ρ⁻¹).toRingHom).app (rigC PZ CT hRT J S))) ≫
        SSet.uliftFunctor.{1, 0}.map (C.map (ptsBaseChangeIso J S).hom) =
      SSet.uliftFunctor.{1, 0}.map (C.map (ptsBaseChangeIso J S).hom) ≫ srcN (fun ρ => galSN ρ) C ρ J S h := by
  rw [← Functor.map_comp, ← Functor.map_comp, ptsBaseChangeIso_gPts J S ρ h]
  exact (congrArg SSet.uliftFunctor.{1, 0}.map (C.map_comp _ _)).trans (SSet.uliftFunctor.{1, 0}.map_comp _ _)

end StableAdams.ArithmeticFractureSquare.PointNerve
