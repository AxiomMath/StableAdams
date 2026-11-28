module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.ConeProduct
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.ZeroGrade

@[expose] public section

/-!
# Rational homology equivalences and isomorphisms

* `isRat_comp`, `isRat_of_isIso`, `isRat_cancel_left`, `isRat_cancel_right`: rational homology
  equivalences are closed under composition and isomorphisms, and cancel against isomorphisms;
* `isRat_conj_iff`: conjugation by isomorphisms does not change rational homology equivalence.
-/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.EtaleHomotopyType AnalyticMiddle StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.GammaSpaceHomotopyTheory.Bisimplicial
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
  StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

open StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.BKCompleteness

theorem isRat_comp {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsRatHomologyEquiv f)
    (hg : IsRatHomologyEquiv g) : IsRatHomologyEquiv (f ≫ g) := fun n => by
  rw [SSet.homologyMap_comp]
  have := hf n; have := hg n
  infer_instance

theorem isRat_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] : IsRatHomologyEquiv f :=
  isRatHomologyEquiv_of_isWeakEquivalence f (SSetW.isWeakEquivalence_of_isIso f)

theorem isRat_cancel_left {X Y Z : SSet.{u}} (f : X ⟶ Y) [IsIso f] {g : Y ⟶ Z}
    (h : IsRatHomologyEquiv (f ≫ g)) : IsRatHomologyEquiv g := fun n => by
  have h1 := h n
  rw [SSet.homologyMap_comp] at h1
  have := isRat_of_isIso f n
  exact IsIso.of_isIso_comp_left (SSet.homologyMap f _ n) _

theorem isRat_cancel_right {X Y Z : SSet.{u}} {f : X ⟶ Y} (g : Y ⟶ Z) [IsIso g]
    (h : IsRatHomologyEquiv (f ≫ g)) : IsRatHomologyEquiv f := fun n => by
  have h1 := h n
  rw [SSet.homologyMap_comp] at h1
  have := isRat_of_isIso g n
  exact IsIso.of_isIso_comp_right _ (SSet.homologyMap g _ n)

/-- **Conjugation by isomorphisms.** -/
theorem isRat_conj_iff {X Y X' Y' : SSet.{u}} (f : X ⟶ Y) (f' : X' ⟶ Y') (a : X ≅ X') (b : Y ≅ Y')
    (sq : f ≫ b.hom = a.hom ≫ f') : IsRatHomologyEquiv f ↔ IsRatHomologyEquiv f' := by
  constructor
  · intro hf
    have : IsRatHomologyEquiv (a.hom ≫ f') := sq ▸ isRat_comp hf (isRat_of_isIso b.hom)
    exact isRat_cancel_left a.hom this
  · intro hf'
    have : IsRatHomologyEquiv (f ≫ b.hom) := sq.symm ▸ isRat_comp (isRat_of_isIso a.hom) hf'
    exact isRat_cancel_right b.hom this

variable {n : ℕ} (I : Vec n)

end StableAdams.ArithmeticFractureSquare.ModP.Et
