module

public import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
import all TauCeti.Algebra.Homology.Kronecker
import all TauCeti.Algebra.Homology.Monoidal.Cup
import all TauCeti.Algebra.Homology.Monoidal.Homology.Cross
import all TauCeti.AlgebraicTopology.Cohomology.CrossProduct
import all TauCeti.AlgebraicTopology.Cohomology.Kronecker
import all TauCeti.AlgebraicTopology.Singular.CrossProduct
import all TauCeti.AlgebraicTopology.Singular.Shuffle
import Mathlib.Algebra.Category.ModuleCat.Algebra
import StableAdams.AlgebraicTopology.Cohomology.Cup.KroneckerCup
import StableAdams.Tactic.Extensions

@[expose] public section

set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory HomologicalComplex
open TauCeti
noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational

theorem singularHomologyCross_kronecker_cross
    (X Y : TopCat.{0}) (R S : ModuleCat.{0} ℚ)
    {M N P : ModuleCat.{0} ℚ} (μ : M ⊗ N ⟶ P)
    (p q n : ℕ) (h : p + q = n)
    (a : X.singularCohomology R ℚ M p)
    (b : Y.singularCohomology S ℚ N q) :
    TopCat.singularHomologyCross X Y R S p q n h ≫
        (X ⊗ Y).singularKronecker ℚ n (singularCross ℚ X Y μ p q n h a b) =
      (X.singularKronecker ℚ p a ⊗ₘ Y.singularKronecker ℚ q b) ≫ μ := by
  let A := (TopCat.toSSet.obj X).chainComplex R
  let B := (TopCat.toSSet.obj Y).chainComplex S
  let E := (TopCat.toSSet.obj (X ⊗ Y)).chainComplex (R ⊗ S)
  let c := singularCross ℚ X Y μ p q n h a b
  have hEZ := singularEilenbergZilberCohomologyIso_hom_singularCross
    (C := ModuleCat.{0} ℚ) (R := R) (S := S) ℚ X Y μ p q n h a b
  rw [singularEilenbergZilberCohomologyIso_hom] at hEZ
  have hK := ChainComplex.kronecker_naturality (k := ℚ) (Y := P)
    (TopCat.shuffle X Y R S) n c
  change homologyCross A B p q n h ≫ homologyMap (TopCat.shuffle X Y R S) n ≫
    ChainComplex.kronecker ℚ E P n c = _
  rw [← hK]
  exact (congrArg (fun v => homologyCross A B p q n h ≫
    ChainComplex.kronecker ℚ (HomologicalComplex.tensorObj A B) P n v) hEZ).trans
    (homologyCross_kronecker_cup A B μ p q n h a b)

end StableAdams.OddSphereHomotopyType.Rational
