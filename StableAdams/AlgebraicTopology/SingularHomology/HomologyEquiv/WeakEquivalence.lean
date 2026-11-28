module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SingularHomology.HomologyEquiv.Defs
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.SingularUnit
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.WeakEquivalenceComparison
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.SingularHomology.HomologyEquiv.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.BisimplicialDiagonal
public import StableAdams.AlgebraicTopology.AdamsConjecture.NormalizerBorel.ClosedHEPUnit
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Bisimplicial.SingularDiagonalComparison

@[expose] public section

/-!
# Homology equivalences from weak equivalences and from simplicial maps

For a commutative ring `R`:

* `isHomologyEquiv_of_isWeak`: a weak homotopy equivalence of spaces is a homology equivalence
  (singular weak equivalence criterion `StableAdams.GammaSpaceHomotopyTheory.kanW_sing_iff`, the Kan predicate comparison
  and the chain invariance of simplicial weak equivalences);
* `isHomologyEquiv_toTop_map`: the natural simplicial-to-singular realization comparison turns
  a simplicial homology isomorphism `g` into a singular homology isomorphism `|g|`.
-/

open CategoryTheory Opposite Topology StableAdams.SectionedFibrationClassification
open StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.ArithmeticFractureSquare.CubeAttachment
open scoped Simplicial

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.DiscreteOrbit

variable (R : Type u) [CommRing R]

/-! ### Homology equivalences from weak equivalences and from simplicial maps -/

/-- **A weak homotopy equivalence is a homology equivalence** (any commutative ring). -/
theorem isHomologyEquiv_of_isWeak {X Y : TopCat.{u}} (f : X ⟶ Y)
    (hf : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence f.hom) : IsHomologyEquiv (ModuleCat.of R R) f := by
  have hK : StableAdams.GammaSpaceHomotopyTheory.KanW (TopCat.toSSet.map f) := (StableAdams.GammaSpaceHomotopyTheory.kanW_sing_iff f).2 hf
  have hW : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (TopCat.toSSet.map f) :=
    (StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex.riouW_iff_isWeakEquivalence _).1 ((StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex.riouW_iff_kanW _).2 hK)
  have hq := SimplicialModel.quasiIso_chainComplexMap_of_weakEquivalence _ hW R
  intro n
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 (hq.quasiIsoAt n)

/-- **Realization comparison**: a simplicial homology isomorphism realizes to a singular
homology isomorphism. -/
theorem isHomologyEquiv_toTop_map {K L : SSet.{u}} (g : K ⟶ L)
    (hg : ∀ n, IsIso (SSet.homologyMap g (ModuleCat.of R R) n)) :
    IsHomologyEquiv (ModuleCat.of R R) (SSet.toTop.map g) := by
  intro n
  have h := congrArg (fun φ => HomologicalComplex.homologyMap φ n)
    (SimplicialModel.chainComplexMap_unit_naturality R g)
  simp only [HomologicalComplex.homologyMap_comp] at h
  have h1 := SimplicialModel.isIso_homologyMap_unit R K n
  have h2 := SimplicialModel.isIso_homologyMap_unit R L n
  have h3 := hg n
  have hc : IsIso (HomologicalComplex.homologyMap (SSet.chainComplexMap g (ModuleCat.of R R)) n ≫
      HomologicalComplex.homologyMap
        (SSet.chainComplexMap (sSetTopAdj.unit.app L) (ModuleCat.of R R)) n) := by
    change IsIso (SSet.homologyMap g (ModuleCat.of R R) n ≫
      SSet.homologyMap (sSetTopAdj.unit.app L) (ModuleCat.of R R) n)
    infer_instance
  rw [h] at hc
  have h1' : IsIso (HomologicalComplex.homologyMap
      (SSet.chainComplexMap (sSetTopAdj.unit.app K) (ModuleCat.of R R)) n) := h1
  exact IsIso.of_isIso_comp_left (HomologicalComplex.homologyMap
    (SSet.chainComplexMap (sSetTopAdj.unit.app K) (ModuleCat.of R R)) n) _

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
  {F F' : Type u} [TopologicalSpace F] [TopologicalSpace F']
  (β : ContLeftAction Γ F) (β' : ContLeftAction Γ F')

end StableAdams.ArithmeticFractureSquare.DiscreteOrbit
