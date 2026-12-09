module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.RigidSection.LoweringNaturality
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.MayComparison.ActionCategory
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Comparison coordinates of the realized May objects

For a graded permutative category `P` over `Spec ℂ` with constant symmetry labels and a pointed
`d`:

* `psi0`: the comparison-coordinate map `ψ_d : H_I ⟶ H_{d_* I}` (`ψd`) in simplicial degree `0`;
  `hlab0`: the comparison-label map `H_I ⊗ K_I ⟶ K_{d_* I}` (`Hlab`) in degree `0`;
* `finProd_symm_cc`: the first May coordinate `(oiPtHomeo I s o).1` of a degreewise analytic point
  `o`, read back through `finProdPtHomeo`, is the point `o ≫ cc` of comparison coordinates;
* `ccPt`: for a block presentation, the comparison point of a realized May object, read through
  `oIFiber` and `compHomeo`.
-/

open CategoryTheory AlgebraicGeometry Opposite Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.AlgebraicPermutativeCategories
  StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay
open StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.ConnectiveComplexKTheory.Graded
  CartesianMonoidalCategory

open scoped Simplicial MonoidalCategory

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

variable {P : StableAdams.AlgebraicPermutativeCategories.GradedPermCat (Over SpecC)} {n m : ℕ} (I : Fin m → ℕ) (d : StableAdams.AlgebraicPermutativeCategories.PtMap m n)
  (hcs : StableAdams.AlgebraicPermutativeCategories.ConstSymm P)

/-- The comparison-coordinate map in degree `0`. -/
abbrev psi0 : P.HI I ⟶ P.HI (imgGrading I d) := ψd (s := Opposite.op (SimplexCategory.mk 0)) d hcs

theorem finProd_symm_cc (s : SimplexCategoryᵒᵖ) (o : Pt (P.OIS I s Finset.univ).hom) :
    (finProdPtHomeo _).symm (oiPtHomeo I s o).1 = (ptE _).symm (ptE _ o ≫ P.cc I s Finset.univ) := by
  rw [Homeomorph.symm_apply_eq]
  funext k
  rw [oiPtHomeo_fst, finProdPtHomeo_apply, Equiv.apply_symm_apply, Category.assoc]

/-- The comparison-label map in degree `0`. -/
abbrev hlab0 : P.HI I ⊗ P.KI I ⟶ P.KI (imgGrading I d) :=
  Hlab (s := Opposite.op (SimplexCategory.mk 0)) d hcs

variable (B : StableAdams.AlgebraicPermutativeCategories.BlockPres P) (hG : StableAdams.AlgebraicPermutativeCategories.GroupConds P)
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]

/-- The comparison point of a realized May object, read through `oIFiber`. -/
def ccPt (y : OIQ P I) : Pt (P.HI I).hom :=
  (finProdPtHomeo _).symm ((compHomeo (P := P) hG I).symm (yh (B.RR hG) m (gradeOf I) (B.oIFiber hG I y)))

end StableAdams.SectionedFibrationClassification.FracQ
