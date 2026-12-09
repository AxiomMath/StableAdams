module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteAnalyticSquare
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.FrobeniusGaloisAction
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# The literal square of the analytic and the points rows

* **`teich_top`**: `ι̂ ≫ top = ι^{top}` in `RigSObj.{1}` (`ι̂` the completed discrete Teichmüller arrow, `top` the
  completed discrete-to-analytic comparison);
* **`finToReal_factor`**: `finToReal = ι^{top} ≫ anBridge ≫ cNat = ι̂ ≫ ptsBaseChangeIso ≫ (point ≫ real)`, from `top_anBridge`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.GammaSpaceHomotopyTheory
  StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve


variable (p : ℕ) [Fact p.Prime]
  (eP : StableAdams.ArithmeticFractureSquare.ModP.Et.Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eL : StableAdams.ArithmeticFractureSquare.ModP.Et.Vtx (diagF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eR : StableAdams.ArithmeticFractureSquare.ModP.Et.Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)

omit [Fact p.Prime] in
/-- `ι̂ ≫ top = ι^{top}` on the unnormalized Γ-diagrams. -/
theorem teich_top_preGamma :
    structPreGammaMap ((teichST E).whiskerRightU (compU p)) ≫
        structPreGammaMap ((ofNT topNat).whiskerRightU (compU p)) =
      structPreGammaMap ((iotaTopST E).whiskerRightU (compU p)) :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun s => ConcreteCategory.hom_ext _ _ fun r => by
    obtain ⟨a, x⟩ := r
    exact congrArg (Sigma.mk a) (congrFun (congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ s) : _ → _))
      ((compU p).map_comp ((teichST E).appF (vecI a)) ((ofNT topNat).appF (vecI a))).symm) x)))

/-- **`ι̂ ≫ top = ι^{top}`** in `RigSObj.{1}`. -/
theorem teich_top : teichRigSCU p E ≫ topRigSCU p = iotaTopRigSCU p E :=
  RigSHom.ext (GradedHom.ext (ObjectProperty.hom_ext _
    ((EtGamma.normMap_comp _ _ _ _ _).symm.trans (congrArg (EtGamma.normMap _ _) (teich_top_preGamma p E)))))

/-- **The literal square of the analytic and the points rows**: `finToReal = ι̂ ≫ ptsBaseChangeIso ≫ (point ≫ real)`. -/
theorem finToReal_factor :
    finToReal p eL eR E =
      teichRigSCU p E ≫ ptsBaseChangeRigS p eP ≫
        StableAdams.ArithmeticFractureSquare.ModP.Et.tS (pointD p ≫ cNat (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eP eR :=
  calc finToReal p eL eR E = (teichRigSCU p E ≫ topRigSCU p) ≫ anBridgeRigS p eL ≫ anRealRigS p eL eR :=
        congrArg (· ≫ anBridgeRigS p eL ≫ anRealRigS p eL eR) (teich_top p E).symm
    _ = teichRigSCU p E ≫ (topRigSCU p ≫ anBridgeRigS p eL) ≫ anRealRigS p eL eR :=
        (Category.assoc _ _ _).trans (congrArg (teichRigSCU p E ≫ ·) (Category.assoc _ _ _).symm)
    _ = teichRigSCU p E ≫ (ptsBaseChangeRigS p eP ≫ StableAdams.ArithmeticFractureSquare.ModP.Et.tS (pointD p) eP eL) ≫
          anRealRigS p eL eR :=
        congrArg (fun x => teichRigSCU p E ≫ x ≫ anRealRigS p eL eR) (top_anBridge p eP eL)
    _ = teichRigSCU p E ≫ ptsBaseChangeRigS p eP ≫
          (StableAdams.ArithmeticFractureSquare.ModP.Et.tS (pointD p) eP eL ≫ anRealRigS p eL eR) :=
        congrArg (teichRigSCU p E ≫ ·) (Category.assoc _ _ _)
    _ = _ := congrArg (fun x => teichRigSCU p E ≫ ptsBaseChangeRigS p eP ≫ x)
        (StableAdams.ArithmeticFractureSquare.ModP.Et.etRigHom_comp _ _ _ eP eL eR _ _).symm

end StableAdams.ArithmeticFractureSquare.PointNerve
