module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.PowerMap.ZeroSectionNormalizer
import all StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.PowerMap.ZeroSectionNormalizer
public import Batteries.Tactic.OpenPrivate
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Torus.CharacterScalar

@[expose] public section

/-!
# Rational Adams action of the actual analytic unary zero section

The scalar on the uncompleted analytic section of Kitchloo,
Remark 24, before passage to the straightened and fractured source.
-/

open CategoryTheory HomologicalComplex StableAdams.ConnectiveComplexKTheory StableAdams.GammaSpaceHomotopyTheory
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.ArithmeticFractureSquare.SimplicialModel

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.PointNerve

open private analyticZeroPiece unaryRanks from StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.PowerMap.ZeroSectionNormalizer

/-- The power on the actual uncompleted positive unary zero-support piece. -/
abbrev analyticUnaryZeroPower (m q : ℕ) (hq : 0 < q) :
    analyticZeroPiece m ⟶ analyticZeroPiece m :=
  E0an.map (homRCC CT hRT hRT (psiSNHom q hq) (unaryRanks m) ∅)

/-- In rational degree $2k$, the analytic unary operation acts by $q^k$. -/
theorem HoMap_psiAnZero_even (m q k : ℕ) (hq : 0 < q)
    (z : HoQ (analyticZeroPiece m) (2 * k)) :
    HoMap (analyticUnaryZeroPower m q hq) (2 * k) z = (q : ℚ) ^ k • z := by
  let i := analyticZeroToNormalizer m
  let f := analyticUnaryZeroPower m q hq
  let g := analyticNormalizerBarPower (m + 1) q
  let d := 2 * k
  have hi : IsIso (HoMap i d) :=
    (quasiIsoAt_iff_isIso_homologyMap _ d).1 ((quasiIso_iff _).1
      (SimplicialModel.quasiIso_chainComplexMap_of_weakEquivalence i
        (analyticZeroToNormalizer_weak m) ℚ) d)
  have hg (w : HoQ _ d) : HoMap g d w = (q : ℚ) ^ k • w := by
    have h (x : HQ _ d) : HQmap g d x = (q : ℚ) ^ k • HQmap (𝟙 _) d x := by
      rw [HQmap_id]
      exact HQmap_analyticNormalizerBarPower_even (m + 1) q k x
    simpa only [HoMap_id, ConcreteCategory.id_apply] using
      (HQmap_scalar_iff_HoMap_scalar g (𝟙 _) d ((q : ℚ) ^ k)).mp h w
  apply (ConcreteCategory.bijective_of_isIso (HoMap i d)).injective
  change HoMap i d (HoMap f d z) = HoMap i d ((q : ℚ) ^ k • z)
  have square : f ≫ i = i ≫ g := psiAnZeroToNormalizer m q hq
  rw [← ConcreteCategory.comp_apply, ← HoMap_comp, square, HoMap_comp,
    ConcreteCategory.comp_apply, hg, map_smul]

/-- The ordinary homology identity in the morphism form used for universe transport. -/
theorem homologyMap_psiAnZero_even (m q k : ℕ) (hq : 0 < q) :
    SSet.homologyMap (analyticUnaryZeroPower m q hq) (ModuleCat.of ℚ ℚ) (2 * k) =
      q ^ k • 𝟙 _ := by
  apply ConcreteCategory.hom_ext
  intro z
  change HoMap (analyticUnaryZeroPower m q hq) (2 * k) z = q ^ k • z
  rw [HoMap_psiAnZero_even, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

end StableAdams.ArithmeticFractureSquare.PointNerve
