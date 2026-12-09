module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.EtaleGammaSpace.CechZigzagEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.Basic
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Bisimplicial.LevelwiseSingular
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Sing-of-realization comparison for the actual analytic rigid nerves

For a simplicial space `Z`:

* `singReal Z : diag Sing Z ⟶ Sing |Z|`, the adjoint of the comparison
  `qZ Z : |diag Sing Z| ⟶ |Z|`, with `counit_singReal`;
* `singReal_natural`: naturality in every map `f : Z ⟶ Z'` (from `qZ_natural`);
* `singReal_weq`: for CGWH proper `Z`, `singReal Z` is a weak equivalence (`isWeak_qZ`, the
  counit, two-out-of-three).

For the map `z` of the actual analytic rigid nerves, `singReal_z_natural` is the naturality square.
-/

open CategoryTheory StableAdams.SimplicialSpaceRealization

namespace StableAdams.AlgebraicPermutativeCategories

/-! ### The comparison map and its naturality -/

section generic

variable (Z : SimplexCategoryᵒᵖ ⥤ TopCat.{0})

/-- **The Sing-of-realization comparison** `diag Sing Z ⟶ Sing |Z|`, the adjoint of `qZ`. -/
noncomputable def singReal :
    StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (singBis Z) ⟶ TopCat.toSSet.obj (TopCat.of (Q Z)) :=
  (sSetTopAdj.homEquiv _ _) (TopCat.ofHom (qZ Z))

/-- The counit recovers `qZ`. -/
theorem counit_singReal :
    (sSetTopAdj.counit.app (TopCat.of (Q Z))).hom.comp (SSet.toTop.map (singReal Z)).hom = qZ Z := by
  have h := sSetTopAdj.homEquiv_counit (g := singReal Z)
  unfold singReal at h
  rw [Equiv.symm_apply_apply] at h
  ext x
  exact (ConcreteCategory.congr_hom h x).symm

variable {Z}

/-- **Naturality** of the comparison in every map of simplicial spaces. -/
theorem singReal_natural {Z' : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} (f : Z ⟶ Z') :
    singReal Z ≫ TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map f)) =
      StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (singMap f) ≫ singReal Z' := by
  unfold singReal
  rw [← Adjunction.homEquiv_naturality_right, ← Adjunction.homEquiv_naturality_left]
  congr 1
  ext x
  exact (qZ_natural f x).symm

/-- **For CGWH proper `Z` the comparison is a weak equivalence.** -/
theorem singReal_weq (hZ : IsCGWHSimplicial Z) (hP : IsProperSimplicialSpace Z) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (singReal Z) :=
  StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_comp_left
    (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakHomotopyEquivalence_counit _)
    (by rw [counit_singReal]; exact isWeak_qZ hZ hP)

end generic

/-! ### The actual nerves and `z` -/

namespace EtGamma

open GradedPermCat

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- **Naturality of the comparison for `z`.** -/
theorem singReal_z_natural :
    singReal (anSO (nEN J S)) ≫
        TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map (Functor.whiskerRight (zNerve J S) ptFunctor))) =
      StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (singMap (Functor.whiskerRight (zNerve J S) ptFunctor)) ≫
        singReal (anSO (nSN J S)) :=
  singReal_natural _

end EtGamma

end StableAdams.AlgebraicPermutativeCategories
