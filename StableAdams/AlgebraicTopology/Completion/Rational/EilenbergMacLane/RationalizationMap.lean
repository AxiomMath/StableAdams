module

import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.Basic.Real.Basic
import all TauCeti.Topology.Homotopy.GenLoop.Map
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopyGroup.SingularWeakEquivalence
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy groups of a realized map, and `ℚ ⊗ A` as a localization

* `realMap_base`, `realMap_realPi`: for a map `f : K ⟶ K'` of Kan complexes, the realization `|f|`
  preserves realized base points and, under `realPiMulEquiv`, induces `mapπ f` on `π_{k+1}`;
* `isLocalizedModule_mk`: for an abelian group `A`, the map `a ↦ 1 ⊗ a : A → ULift ℚ ⊗ A` is the
  localization of `A` at the nonzero integers.
-/

open CategoryTheory Opposite Simplicial AlgebraicTopology
open scoped TensorProduct

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open SSet StableAdams.GammaSpaceHomotopyTheory KanCx StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKRational

variable (A : ModuleCat.{u} ℤ)

/-! ### The realization -/

section Realization

open StableAdams.ArithmeticFractureSquare.SimplicialModel.KanCubical

lemma cubicalMap_eq_map {N X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (g : C(X, Y)) (hg : g x = y) :
    CubicalMap.cubicalMap (N := N) g hg = HomotopyGroup.map (N := N) g hg := by
  funext a
  induction a using Quotient.inductionOn
  exact rfl

lemma realMap_base {K K' : SSet.{u}} [SSet.KanComplex K] [SSet.KanComplex K'] (f : K ⟶ K')
    {x : K _⦋0⦌} {x' : K' _⦋0⦌} (hf : f.app _ x = x') :
    (SSet.toTop.map f).hom (realPt K x) = realPt K' x' := by
  change _ = StableAdams.GammaSpaceHomotopyTheory.Models.theta.hom.app K' (basePt K' x')
  rw [← basePt_naturality f hf]
  exact (ConcreteCategory.congr_hom (StableAdams.GammaSpaceHomotopyTheory.Models.theta.hom.naturality f) (basePt K x)).symm

/-- `π_{k+1}` of a realized map, through `kanCubicalMulEquivBaseline`. -/
lemma realMap_realPi {K K' : SSet.{u}} [SSet.KanComplex K] [SSet.KanComplex K'] (f : K ⟶ K')
    {x : K _⦋0⦌} {x' : K' _⦋0⦌} (hf : f.app _ x = x') (k : ℕ) (s : π K (k + 1) x) :
    HomotopyGroup.map (SSet.toTop.map f).hom (realMap_base f hf) (realPiMulEquiv K x k s) =
      realPiMulEquiv K' x' k (mapπ f hf s) := by
  have := kanCubicalMulEquivBaseline_naturality f hf k s
  rw [cubicalMap_eq_map] at this
  exact this.symm

end Realization

/-! ### `ℚ ⊗ A` is the localization of `A` -/

section Tensor

instance : IsLocalization (nonZeroDivisors ℤ) Qu.{u} :=
  IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors ℤ) ULift.algEquiv.symm

instance isLocalizedModule_mk :
    IsLocalizedModule (nonZeroDivisors ℤ) (TensorProduct.mk ℤ Qu.{u} A 1) :=
  (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ) Qu.{u} _).2
    (TensorProduct.isBaseChange ℤ A Qu.{u})

end Tensor

end StableAdams.ArithmeticFractureSquare.BKCompleteness
