module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.RigidNerve
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.RowLegs
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.CompletedEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# The points sections of the integral and the `ℂ`-form `(S, N)` systems

* `ptsBaseChangeIso_rigid`: the points bridge is natural in the rigid category (morphism level);
* `ptsIntSec`, `ptsCSec`: the diagrams, on the rigid category, of complex points of the integral
  rigid nerves and of discrete points of the `ℂ`-form rigid nerves;
* `rigSObjFC_sec`: the rigid sections of the completed Γ-space with rigid sections of the integral
  complex points (`rigSObjFC p ℂ`) are `ptsIntSec`, completed and collapsed;
* `ptS_sec`: the rigid sections of the points Γ-space of the `ℂ`-form `(S, N)` system
  (`etRigObj … (ptsF C_p) e`) are `ptsCSec`, completed, lifted to `SSet.{1}` and collapsed, for
  every vertex `e` and every grade `I`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob
  StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

/-- **The points bridge is natural in the rigid category.** -/
theorem ptsBaseChangeIso_rigid (n : ℕ) (I : Vec n) {S T : RS n} (g : S ⟶ T) :
    (E0F ℂ).map ((rigidNerveC CT hRT (basepointFixed_SN ZB) (vecI I)).map g) ≫ (ptsBaseChangeIso (vecI I) (nz T.carrier)).hom =
      (ptsBaseChangeIso (vecI I) (nz S.carrier)).hom ≫
        ptDiscFunctor.map (rigCoord fixedSN (basepointFixed_SN specC) (vecI I) (nz_mono g.le_src)
          (nz_mono g.le_tgt)).diagHom :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ptsBaseChangeIso_rigid_apply n I g k x)

/-! ### The section diagrams -/

variable (p : ℕ) [Fact p.Prime]

/-- The diagram of complex points of the integral rigid nerves. -/
abbrev ptsIntSec (n : ℕ) (I : Vec n) : RS n ⥤ SSet.{0} := secC CT (E0F ℂ) hRT (basepointFixed_SN ZB) n I

/-- The diagram of discrete points of the `ℂ`-form rigid nerves. -/
abbrev ptsCSec (n : ℕ) (I : Vec n) : RS n ⥤ SSet.{0} :=
  secC lftC (IsLFT.ι ⋙ ptDiscFunctor) (lft_hR fixedSN goodFactors_SN)
    (basepointFixed_SN specC) n I

/-- The sections of the completed integral points Γ-space are the completed collapsed points diagram. -/
theorem rigSObjFC_sec (n : ℕ) (I : Vec n) :
    (rigSObjFC p ℂ).X.sec n I =
      ptsIntSec n I ⋙ StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p ⋙ collapseF (I = zv (FinPt.of n)) := rfl

omit [Fact p.Prime] in
/-- The sections of the points Γ-space of the `ℂ`-form system. -/
theorem ptS_sec (e : StableAdams.ArithmeticFractureSquare.ModP.Et.Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p))) (n : ℕ)
    (I : Vec n) :
    (StableAdams.ArithmeticFractureSquare.ModP.Et.etRigObj fixedSN goodFactors_SN (basepointFixed_SN specC) (constSymm_SN specC)
      (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) e).X.sec n I =
      ptsCSec n I ⋙ StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p ⋙ SSet.uliftFunctor.{1, 0} ⋙
        collapseF (I = zv (FinPt.of n)) := rfl

end StableAdams.ArithmeticFractureSquare.PointNerve
