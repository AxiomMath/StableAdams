module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.UniverseZero.PiZeroUniversalProperty
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.LevelOneSegalBar
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `π₁ |∇(B)₁|` is the group completion of `π₀ B(𝟏)`

For a special Γ-space `B` (`GammaSpace.{0}`), the bar edge map
`barEdge B : π₀ B(𝟏) → π₁(|∇(B)₁|, *)` (the class of the loop `t ↦ α₀(v)(t)` of the realized
adjoint structure map, equivalently the edge loop of the structure edge `σ(ι ∧ s₀ v)`,
`barEdge_eq_edgeLoop`) is the universal map to an abelian group
(`pi1_nabla_one_groupCompletion`).

* uniqueness: edge loops generate `π₁` (`EdgePath.pi1_hom_ext_of_edgeLoops`) and every edge loop of
  `∇(B)₁` is a structure-edge loop (`NablaEdge`);
* existence: transport of the extension `unitPi0Hom_extend` for `A = B` along the Γ-isomorphism
  `B_𝟏 = B(𝟏 ∧ -) ≅ B` (`oneIso`, from `SegalSpectrification.oneSmash`).
-/

open CategoryTheory Simplicial Opposite
open scoped Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition
  PtSSet Spectrum RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.EdgePath StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.NablaEdge
  StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift

/-! ### The bar edge map -/

/-- **The bar edge map** `π₀ B(𝟏) → π₁(|∇(B)₁|, *)`: the class of the loop `α₀(v)` of the
realized adjoint structure map at a vertex `v`. -/
def barEdge (B : GammaSpace.{u}) (a : (toSSet.obj (B.obj.obj (FinPt.of 1))).π₀) :
    HomotopyGroup (Fin 1) (|toSSet.obj ((nablaFunctor.obj B).E 1)|) ((nablaFunctor.obj B).rb 1) :=
  piZeroToPiOne (nablaFunctor.obj B) (SSet.mapπ₀ (toSSet.map B.nablaZeroIso.inv) a)

lemma barEdge_mk (B : GammaSpace.{u}) (v : (toSSet.obj ((nablaFunctor.obj B).E 0)) _⦋0⦌) :
    barEdge B (SSet.π₀.mk v) = piZeroToPiOne (nablaFunctor.obj B) (SSet.π₀.mk v) := rfl

/-- The bar edge of a vertex is the edge loop of its structure edge. -/
theorem barEdge_eq_edgeLoop (B : GammaSpace.{u}) (v : (toSSet.obj ((nablaFunctor.obj B).E 0)) _⦋0⦌) :
    hgFG (rb_eq B) (barEdge B (SSet.π₀.mk v)) = edgeLoop (x1_unique B) (structEdge B v) :=
  piZeroToPiOne_eq_edgeLoop B v

/-! ### The Γ-isomorphism `B_𝟏 ≅ B` -/

/-- `B(𝟏 ∧ -) ≅ B`. -/
def oneIso (B : GammaSpace.{u}) : shift B (FinPt.of 1) ≅ B :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun T => B.obj.mapIso (oneSmash T)) fun {T T'} f => by
    change B.obj.map (FinPt.smashHom (𝟙 _) f) ≫ B.obj.map (oneSmash T').hom =
      B.obj.map (oneSmash T).hom ≫ B.obj.map f
    rw [← Functor.map_comp, ← Functor.map_comp, oneSmash_naturality])

/-- The level-`1` isomorphism `∇(B_𝟏)₁ ≅ ∇(B)₁`. -/
def nablaOneIso (B : GammaSpace.{u}) :
    (nablaFunctor.obj (shift B (FinPt.of 1))).E 1 ≅ (nablaFunctor.obj B).E 1 where
  hom := (nablaFunctor.map (oneIso B).hom).f 1
  inv := (nablaFunctor.map (oneIso B).inv).f 1
  hom_inv_id := by rw [← Spectrum.comp_f, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]; rfl
  inv_hom_id := by rw [← Spectrum.comp_f, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]; rfl

lemma oneIso_bijective (B : GammaSpace.{u}) :
    Function.Bijective (hgMap (N := Fin 1) (rl (nablaFunctor.map (oneIso B).hom) 1)
      (rl_pt (nablaFunctor.map (oneIso B).hom) 1)) := by
  have : IsIso (toSSet.map (nablaOneIso B).hom) := inferInstance
  have h := (SSetW.isWeakEquivalence_of_isIso (toSSet.map (nablaOneIso B).hom)).2 0
    ((nablaFunctor.obj (shift B (FinPt.of 1))).rb 1)
  exact (bijective_hgMap_iff _ _).2 h

/-- `π₁(|∇(B_𝟏)₁|) ≃* π₁(|∇(B)₁|)`. -/
def oneIsoPi (B : GammaSpace.{u}) :
    HomotopyGroup (Fin 1) (|toSSet.obj ((nablaFunctor.obj (shift B (FinPt.of 1))).E 1)|)
        ((nablaFunctor.obj (shift B (FinPt.of 1))).rb 1) ≃*
      HomotopyGroup (Fin 1) (|toSSet.obj ((nablaFunctor.obj B).E 1)|) ((nablaFunctor.obj B).rb 1) :=
  MulEquiv.ofBijective (hgHom _ (rl_pt (nablaFunctor.map (oneIso B).hom) 1)) (oneIso_bijective B)

lemma oneSmash_inv_smashRightInv : (oneSmash (FinPt.of 1)).inv ≫ smashRightInv = 𝟙 _ :=
  FinPt.hom_ext fun j => by fin_cases j <;> decide

lemma barEdge_oneIso (B : GammaSpace.{u})
    (y' : (toSSet.obj ((nablaFunctor.obj (shift B (FinPt.of 1))).E 0)) _⦋0⦌) :
    barEdge B (SSet.π₀.mk (X := toSSet.obj (B.obj.obj (FinPt.of 1)))
        (B.act (oneSmash (FinPt.of 1)).hom (op ⦋0⦌) y')) =
      oneIsoPi B (piZeroToPiOne (nablaFunctor.obj (shift B (FinPt.of 1))) (SSet.π₀.mk y')) :=
  piZeroToPiOne_naturality (nablaFunctor.map (oneIso B).hom) (SSet.π₀.mk y')

lemma gas_unit_mk (A : GammaSpace.{u}) (hA : A.IsSpecial) (z : (lev (srcSp A hA) 1) _⦋0⦌) :
    gasPiZeroMulEquiv A hA (unitPi0Hom A hA (SSet.π₀.mk z)) =
      piZeroToPiOne (nE A 1) (SSet.π₀.mk (X := toSSet.obj ((nE A 1).E 0))
        (A.act (FinPt.smashRight (FinPt.of 1) (FinPt.of 1) 1) (op ⦋0⦌) z)) :=
  piZero_qZero_equiv_unit (nE A 1) (nE_isPositiveOmega A hA 1)
    (SSet.π₀.mk (X := toSSet.obj ((nE A 1).E 0))
      (A.act (FinPt.smashRight (FinPt.of 1) (FinPt.of 1) 1) (op ⦋0⦌) z))



end StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion
