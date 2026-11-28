module

public import StableAdams.AlgebraicTopology.GammaSpace.Graded.ComponentRank
public import StableAdams.AlgebraicTopology.GammaSpace.Graded.IntegerRank
public import StableAdams.AlgebraicTopology.GammaSpace.Graded.StableComponentHom
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Components
import StableAdams.AlgebraicTopology.GammaSpace.Graded.StableComponentGeneration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Integral stable rank from the actual component monoid

A bijective natural-number component rank makes every actual stable component
class a multiple of the rank-one class. The group-completion universal property
then detects every stable class by the literal integral grading rank.
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition StableAdams.SuspensionSpectrumHomEquiv
open StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open SegalIntegerRank

/-- Integral stable grading evaluates an actual component class at its natural-number rank. -/
theorem gradingRank_component (G : GradedGamma.{u}) (hG : G.E.IsSpecial)
    (a : (lev (srcSp G.E hG) 1).π₀) :
    gradingRank G (segalStableComponentHom G.E hG (Additive.ofMul a)) =
      (componentRank G a : ℤ) := by
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  rw [segalStableComponentHom_apply]
  exact gradingRank_fibre G (G.grade 1 (op ⦋0⦌) x) ⟨x, rfl⟩

/-- The actual stable component class with literal rank one. -/
def componentGenerator (G : GradedGamma.{u}) (hG : G.E.IsSpecial)
    (hr : Function.Bijective (componentRank G)) : G.E.nabla.stableHomotopyGroup 0 :=
  segalStableComponentHom G.E hG ((componentRankAddEquiv G hG hr).symm 1)

/-- Every actual component class is its natural-number rank times the rank-one class. -/
theorem componentHom_eq_nsmul (G : GradedGamma.{u}) (hG : G.E.IsSpecial)
    (hr : Function.Bijective (componentRank G)) (a : (lev (srcSp G.E hG) 1).π₀) :
    segalStableComponentHom G.E hG (Additive.ofMul a) =
      componentRank G a • componentGenerator G hG hr := by
  let e := componentRankAddEquiv G hG hr
  have ha : Additive.ofMul a = e.symm (componentRank G a) := by
    apply e.injective
    exact (e.apply_symm_apply _).symm
  have hn (n : ℕ) : e.symm n = n • e.symm 1 := by
    simpa only [nsmul_eq_mul, mul_one, Nat.cast_id, AddEquiv.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_coe] using e.symm.toAddMonoidHom.map_nsmul n (1 : ℕ)
  exact (congrArg (segalStableComponentHom G.E hG) (ha.trans (hn _))).trans
    ((segalStableComponentHom G.E hG).map_nsmul _ _)

/-- The actual rank-one stable component generator has integral grading rank one. -/
theorem gradingRank_generator (G : GradedGamma.{u}) (hG : G.E.IsSpecial)
    (hr : Function.Bijective (componentRank G)) :
    gradingRank G (componentGenerator G hG hr) = 1 := by
  let e := componentRankAddEquiv G hG hr
  have h := gradingRank_component G hG (Additive.toMul (e.symm 1))
  have he : componentRank G (Additive.toMul (e.symm 1)) = 1 := e.apply_symm_apply 1
  exact h.trans (congrArg (fun n : ℕ => (n : ℤ)) he)

/-- Bijective actual component rank makes the literal integral stable grading rank bijective. -/
theorem gradingRank_bijective (G : GradedGamma.{u}) (hG : G.E.IsSpecial)
    (hr : Function.Bijective (componentRank G)) : Function.Bijective (gradingRank G) := by
  let g := componentGenerator G hG hr
  let F : ℤ →+ G.E.nabla.stableHomotopyGroup 0 := zmultiplesHom _ g
  have hleft : F.comp (gradingRank G) = AddMonoidHom.id _ := by
    apply segalStableComponentHom_ext G.E hG
    intro a
    change (gradingRank G (segalStableComponentHom G.E hG (Additive.ofMul a))) • g = _
    rw [gradingRank_component, natCast_zsmul]
    exact (componentHom_eq_nsmul G hG hr a).symm
  constructor
  · intro a b hab
    have ha := DFunLike.congr_fun hleft a
    have hb := DFunLike.congr_fun hleft b
    exact ha.symm.trans ((congrArg F hab).trans hb)
  · intro n
    refine ⟨F n, ?_⟩
    change gradingRank G (n • g) = n
    rw [map_zsmul, gradingRank_generator, zsmul_eq_mul, mul_one, Int.cast_id]

/-- The actual localized GL zero spectrum has bijective integral stable grading rank. -/
theorem localizedGL_zero_gradingRank_bijective (p : ℕ) [Fact p.Prime]
    (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) :
    Function.Bijective (gradingRank (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded) :=
  gradingRank_bijective _ (localizedGL_zero_isSpecial p eT)
    (localizedGL_zero_componentRank_bijective p eT)

/-- Integral grading identifies actual localized GL zero stable degree zero with the integers. -/
def localizedGL_zero_gradingRankEquiv (p : ℕ) [Fact p.Prime]
    (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) :
    (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGamma.nabla.stableHomotopyGroup 0 ≃+ ℤ :=
  AddEquiv.ofBijective (gradingRank _) (localizedGL_zero_gradingRank_bijective p eT)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
