module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.Teichmuller.DiscreteFactorization
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.ThreeRows
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.BaseChangeRigidSection
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# The literal analytic square: discrete-to-analytic comparison versus the point leg

* `csS` (`constSingular`, typed in `SSet`), **`topNat_anBridgeF`**: on every integral full nerve,
  the discrete-to-analytic comparison followed by the analytic bridge is the points bridge followed
  by the constant singular simplices: `topNat ≫ anBridgeF = ptsBaseChangeFull ≫ constSingular`;
* `lit_preGamma`, **`top_anBridge`**: hence, in `RigSObj.{1}`, `top ≫ anBridge = ptsBaseChangeIso ≫ point`, with `point`
  the point leg `ulift C_p(constSingular)`;
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.GammaSpaceHomotopyTheory
  StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

/-- The constant singular simplices, typed in `SSet`. -/
abbrev csS : ptDiscFunctor ⟶ anH := constSingular

section square

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

attribute [local semireducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag in
/-- **The literal square at an integral full nerve.** -/
theorem topNat_anBridgeF :
    topNat.app (fullC PZ CT hDT J) ≫ anBridgeF J =
      ptsBaseChangeFull J ≫ csS.app (IsLFT.ι.obj (fullC fixedSN lftC (lft_hD fixedSN goodFactors_SN) J)) := by
  ext s x
  rfl

end square

variable (p : ℕ) [Fact p.Prime]

/-- The point leg `ulift C_p(constSingular) : pts ⟶ L`, with target written as the analytic model `diagF`. -/
abbrev pointD : ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⟶
    diagF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) :=
  pointN (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)

omit [Fact p.Prime] in
/-- **The literal square on the unnormalized Γ-diagrams.** -/
theorem lit_preGamma :
    structPreGammaMap ((ofNT topNat).whiskerRightU (compU p)) ≫ structPreGammaMapX (anBridgeST p) =
      structPreGammaMapX (ptsBaseChangeStruct p) ≫
        preGammaMap fixedSN lftC (lft_hD fixedSN goodFactors_SN) (pointD p) :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun s => ConcreteCategory.hom_ext _ _ fun r => by
    obtain ⟨a, x⟩ := r
    exact congrArg (Sigma.mk a) (congrFun (congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ s) : _ → _))
      (((compU p).map_comp _ _).symm.trans ((congrArg (compU p).map (topNat_anBridgeF (vecI a))).trans
        ((compU p).map_comp _ _)))) x)))

variable (eP : StableAdams.ArithmeticFractureSquare.ModP.Et.Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eL : StableAdams.ArithmeticFractureSquare.ModP.Et.Vtx (diagF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eR : StableAdams.ArithmeticFractureSquare.ModP.Et.Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))

/-- **`top ≫ anBridge = ptsBaseChangeIso ≫ point`** in `RigSObj.{1}`. -/
theorem top_anBridge :
    topRigSCU p ≫ anBridgeRigS p eL =
      ptsBaseChangeRigS p eP ≫ StableAdams.ArithmeticFractureSquare.ModP.Et.tS (pointD p) eP eL :=
  RigSHom.ext (GradedHom.ext (ObjectProperty.hom_ext _
    ((EtGamma.normMap_comp _ _ _ _ _).symm.trans ((congrArg (EtGamma.normMap _ _) (lit_preGamma p)).trans
      (EtGamma.normMap_comp _ _ _ _ _)))))

end StableAdams.ArithmeticFractureSquare.PointNerve
