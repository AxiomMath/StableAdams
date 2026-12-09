module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Realization.SingularCounit
import all Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.AlgebraicTopology.TopologicalSimplex
import all Mathlib.Analysis.Convex.StdSimplex
import all Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
public import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularCubicalEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Opposite Simplicial Topology

namespace StableAdams.SectionedFibrationClassification.PointedSingularSmash

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.PtCGWH
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroCounit

noncomputable def pairSimplex (A B : PtCGWH.{0}) (n : SimplexCategoryᵒᵖ)
    (a : (sing A).right.obj n) (b : (sing B).right.obj n) :
    C(stdSimplex ℝ (Fin (n.unop.len + 1)), (A ⊗ B : PtCGWH.{0})) := by
  letI : IsGeneratedBy StableAdams.ArithmeticFractureSquare.CompactTest.tests.{0}
      (stdSimplex ℝ (Fin (n.unop.len + 1))) :=
    ⟨by
      rw [continuous_def]
      intro U hU
      rw [WithGeneratedByTopology.isOpen_iff] at hU
      exact hU (i := CompHaus.of (stdSimplex ℝ (Fin (n.unop.len + 1))))
        ⟨_root_.id, continuous_id⟩⟩
  exact (PtCGWH.smashMk A B).comp
    (StableAdams.ArithmeticFractureSquare.CompactTest.kProdLift ((TopCat.of A).toSSetObjEquivSet n a)
      ((TopCat.of B).toSSetObjEquivSet n b))

noncomputable def pairNat (A B : PtCGWH.{0}) :
    (sing A).right ⊗ (sing B).right ⟶ (sing (A ⊗ B)).right where
  app n := ↾fun p => ((TopCat.of ((A ⊗ B : PtCGWH.{0}) : Type)).toSSetObjEquivSet n).symm
    (pairSimplex A B n p.1 p.2)
  naturality n m θ := by
    ext p
    apply ((TopCat.of ((A ⊗ B : PtCGWH.{0}) : Type)).toSSetObjEquivSet m).injective
    ext t
    exact (congrArg₂ PtCGWH.sm
      (TopCat.toSSetObjEquivSet_naturality_apply (X := TopCat.of A) θ.unop p.1 t)
      (TopCat.toSSetObjEquivSet_naturality_apply (X := TopCat.of B) θ.unop p.2 t)).trans
      (TopCat.toSSetObjEquivSet_naturality_apply
        (X := TopCat.of ((A ⊗ B : PtCGWH.{0}) : Type)) θ.unop
        (((TopCat.of ((A ⊗ B : PtCGWH.{0}) : Type)).toSSetObjEquivSet n).symm
          (pairSimplex A B n p.1 p.2)) t).symm

theorem pairNat_left (A B : PtCGWH.{0}) (n : SimplexCategoryᵒᵖ)
    (b : (sing B).right.obj n) :
    (pairNat A B).app n ((sing A).point n, b) = (sing (A ⊗ B)).point n := by
  apply ((TopCat.of ((A ⊗ B : PtCGWH.{0}) : Type)).toSSetObjEquivSet n).injective
  ext t
  exact PtCGWH.mk_pt_left _

theorem pairNat_right (A B : PtCGWH.{0}) (n : SimplexCategoryᵒᵖ)
    (a : (sing A).right.obj n) :
    (pairNat A B).app n (a, (sing B).point n) = (sing (A ⊗ B)).point n := by
  apply ((TopCat.of ((A ⊗ B : PtCGWH.{0}) : Type)).toSSetObjEquivSet n).injective
  ext t
  exact PtCGWH.mk_pt_right _

noncomputable def chi (A B : PtCGWH.{0}) : sing A ⊗ sing B ⟶ sing (A ⊗ B) :=
  PointedSSet.smashLift (pairNat A B) (pairNat_left A B) (pairNat_right A B)

theorem chi_apply (A B : PtCGWH.{0}) (n : SimplexCategoryᵒᵖ)
    (a : (sing A).right.obj n) (b : (sing B).right.obj n)
    (t : stdSimplex ℝ (Fin (n.unop.len + 1))) :
    ((TopCat.of ((A ⊗ B : PtCGWH.{0}) : Type)).toSSetObjEquivSet n
      ((chi A B).right.app n (PointedSSet.smashMk a b))) t =
        PtCGWH.sm (((TopCat.of A).toSSetObjEquivSet n a) t)
          (((TopCat.of B).toSSetObjEquivSet n b) t) := (rfl)

theorem counit_chi_simplex (A B : PtCGWH.{0}) {k : ℕ}
    (a : (sing A).right.obj (op ⦋k⦌)) (b : (sing B).right.obj (op ⦋k⦌))
    (t : stdSimplex ℝ (Fin (k + 1))) :
    counit (A ⊗ B) (SSet.toTop.map (chi A B).right
      (simplex (PointedSSet.smashMk a b) t)) =
        PtCGWH.sm (counit A (simplex a t)) (counit B (simplex b t)) := by
  rw [simplex_naturality, counit_simplex, counit_simplex, counit_simplex]
  exact chi_apply A B _ a b t

end StableAdams.SectionedFibrationClassification.PointedSingularSmash
