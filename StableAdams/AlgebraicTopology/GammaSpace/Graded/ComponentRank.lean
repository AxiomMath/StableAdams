module

public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.Components
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.PiZero.UnitHom
import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.SegalCondition
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ZeroSection.Special
import StableAdams.AlgebraicTopology.GammaSpace.DiscretePiZero
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rank on the actual component monoid

The literal grading commutes with pointed-fibre sums. Its one-factor rank
therefore carries the coherent Segal product to natural-number addition.
Connected, inhabited grading fibres make this a component-monoid equivalence.
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition
open StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- The nonbasepoint coordinate of the literal component grading. -/
def componentRank (G : GradedGamma.{u}) : (G.E.level 1).π₀ → ℕ :=
  fun a => (gradingComponent G 1 a).val 1

/-- A vertex has its actual nonbasepoint grade as component rank. -/
theorem componentRank_mk (G : GradedGamma.{u}) (x : G.E.level 1 _⦋0⦌) :
    componentRank G (SSet.π₀.mk x) = (G.grade 1 (op ⦋0⦌) x).val 1 := rfl

/-- The coherent Segal product adds the literal nonbasepoint ranks. -/
theorem componentRank_pMul (G : GradedGamma.{u}) (hG : G.E.IsSpecial)
    (a b : (G.E.level 1).π₀) :
    componentRank G (pMul (srcSp G.E hG) a b) = componentRank G a + componentRank G b := by
  obtain ⟨x, rfl, rfl⟩ := GammaSpace.exists_vertex_two hG a b
  have hm := pMul_mk (srcSp G.E hG) x
  change pMul (srcSp G.E hG)
    (SSet.π₀.mk (G.E.act (FinPt.proj 2 0) (op ⦋0⦌) x))
    (SSet.π₀.mk (G.E.act (FinPt.proj 2 1) (op ⦋0⦌) x)) =
      SSet.π₀.mk (G.E.act (FinPt.fold 2) (op ⦋0⦌) x) at hm
  refine (congrArg (componentRank G) hm).trans ?_
  change (G.grade 1 (op ⦋0⦌) (G.E.act (FinPt.fold 2) (op ⦋0⦌) x)).val 1 =
    (G.grade 1 (op ⦋0⦌) (G.E.act (FinPt.proj 2 0) (op ⦋0⦌) x)).val 1 +
      (G.grade 1 (op ⦋0⦌) (G.E.act (FinPt.proj 2 1) (op ⦋0⦌) x)).val 1
  rw [G.grade_act, G.grade_act, G.grade_act]
  rw [MonoidGamma.push_fold_two, MonoidGamma.push_proj_one, MonoidGamma.push_proj_one]
  rfl

/-- Bijective literal component rank identifies the actual coherent monoid with natural numbers. -/
def componentRankMulEquiv (G : GradedGamma.{u}) (hG : G.E.IsSpecial)
    (hr : Function.Bijective (componentRank G)) :
    (lev (srcSp G.E hG) 1).π₀ ≃* Multiplicative ℕ where
  toEquiv := Equiv.ofBijective (fun a => Multiplicative.ofAdd (componentRank G a))
    (Multiplicative.ofAdd.bijective.comp hr)
  map_mul' a b := componentRank_pMul G hG a b

/-- The component-rank equivalence written additively, with the same coherent monoid. -/
def componentRankAddEquiv (G : GradedGamma.{u}) (hG : G.E.IsSpecial)
    (hr : Function.Bijective (componentRank G)) :
    Additive (lev (srcSp G.E hG) 1).π₀ ≃+ ℕ :=
  MulEquiv.toAdditiveLeft (componentRankMulEquiv G hG hr)

/-- The literal localized GL zero Γ-space satisfies the actual Segal condition. -/
theorem localizedGL_zero_isSpecial (p : ℕ) [Fact p.Prime]
    (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) :
    (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGamma.IsSpecial :=
  zero_isSpecial _ (isSpecial_of_segalWeak (segalWeak_componentwisePLocalization p _ (topGL_segalWeak eT)))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
