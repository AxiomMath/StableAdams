module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.EtaleGammaSpace.CechZigzagEquivalence
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Bisimplicial.LevelwiseSingular
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.CollapseHomotopyEquiv
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic leg of the rigid `z` without a properness hypothesis

* `isWeakEquivalence_toSSet_map`: the singular functor sends a weak homotopy equivalence to an `SSetW`
  weak equivalence (counit `isWeakHomotopyEquivalence_counit`, two-out-of-three);
* `singDiag_weq_of_levelwise'`: **the stronger adapter** — a levelwise weak homotopy equivalence `f` of
  simplicial spaces induces a weak equivalence of the literal `diag.map (singMap f)`, by
  `StableAdams.GammaSpaceHomotopyTheory.Diagonal.diag_weakEquivalence_of_levelwise`; no CGWH or properness hypothesis;
* `singZ_weq'`: for the exact `zNerve J S`, using the proved `isWeak_homDiag_app`.
-/

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty Opposite MonoidalClosed

set_option maxHeartbeats 4000000

namespace StableAdams.AlgebraicPermutativeCategories

open SimplicialRigidCover StableAdams.EtaleHomotopyType HoLim StableAdams.SimplicialSpaceRealization

/-- **Sing preserves weak homotopy equivalences.** -/
theorem isWeakEquivalence_toSSet_map {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hf : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence f.hom) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (TopCat.toSSet.map f) := by
  have hsq : (sSetTopAdj.counit.app Y).hom.comp (SSet.toTop.map (TopCat.toSSet.map f)).hom =
      f.hom.comp (sSetTopAdj.counit.app X).hom :=
    congrArg TopCat.Hom.hom (sSetTopAdj.counit.naturality f)
  have h2 : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence
      ((sSetTopAdj.counit.app Y).hom.comp (SSet.toTop.map (TopCat.toSSet.map f)).hom) := by
    rw [hsq]; exact hf.comp (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakHomotopyEquivalence_counit X)
  exact StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_comp_left
    (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakHomotopyEquivalence_counit Y) h2

/-- **The stronger Sing-of-realization adapter**: no CGWH or properness hypothesis. -/
theorem singDiag_weq_of_levelwise' {Z Z' : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} (f : Z ⟶ Z')
    (hf : ∀ n, StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (f.app n).hom) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (singMap f)) :=
  StableAdams.GammaSpaceHomotopyTheory.Diagonal.diag_weakEquivalence_of_levelwise (singMap f) fun n =>
    isWeakEquivalence_toSSet_map (f.app n) (hf n)

namespace EtGamma

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- **The analytic leg of the rigid `z`**, with no properness hypothesis. -/
theorem singZ_weq' :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((singBisimp ⋙ bisimplicialDiag).map (zNerve J S)) :=
  singDiag_weq_of_levelwise' (Functor.whiskerRight (zNerve J S) ptFunctor) fun s => isWeak_homDiag_app J S s

end EtGamma

end StableAdams.AlgebraicPermutativeCategories
