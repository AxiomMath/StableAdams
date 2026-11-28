module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ParallelEdgeLoop
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ParallelEdgeRoof
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.OperatorBarMap
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar
open StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime] (m : ℕ)

private abbrev X := singularLocalTwoSphere p
private abbrev k := m + 1
private abbrev label (g : SM (X p) (k m)) :=
  SSet.yonedaEquiv (selfEqRankMonoidLabelEdge (X p) (k m) g)
private abbrev native (g : SM (X p) (k m)) := selfEqRankBarSimplex (X p) (k m) (label p m g)
private abbrev incl := selfEqRankBarSubdivisionInclude p (k m)
private abbrev edge₀ (g : SM (X p) (k m)) := selfEqRankBarSubdivisionLabelInitial p (k m) g
private abbrev edge₁ (g : SM (X p) (k m)) := selfEqRankBarSubdivisionLabelTerminal p (k m) g
private abbrev a₀ (g : SM (X p) (k m)) := (edge₀ p m g).map (incl p m)
private abbrev a₁ (g : SM (X p) (k m)) := (edge₁ p m g).map (incl p m)
private abbrev face (i : Fin 2) (g : SM (X p) (k m)) :=
  (mayOperatorBarGrothArrowAt (X p) (SimplexCategory.δ i) (native p m g)).fiber (0 : Fin 1)

theorem originalMayRankBarFamilyInitial_groth (g : SM (X p) (k m)) :
    Arrow.mk ((fib1 (C := CofSp)).map (originalMaySubdivisionFamilyArrow p (k m) (a₀ p m g).edge)) =
      Arrow.mk (face p m 1 g) := by
  let c := (edge₀ p m g).edge
  let h := originalMayStrictLaws p
  have eq := (selfEqRankFibreChain_map_anyRank (X p) (k m) h c
    (selfEqRankBarChain_constantTag (X p) (k m) c)
    (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) (0 : Fin 1)).1
  exact eq_of_heq eq

theorem originalMayRankBarFamilyTerminal_groth (g : SM (X p) (k m)) :
    Arrow.mk ((fib1 (C := CofSp)).map (originalMaySubdivisionFamilyArrow p (k m) (a₁ p m g).edge)) =
      Arrow.mk (face p m 0 g) := by
  let c := (edge₁ p m g).edge
  let h := originalMayStrictLaws p
  have eq := (selfEqRankFibreChain_map_anyRank (X p) (k m) h c
    (selfEqRankBarChain_constantTag (X p) (k m) c)
    (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) (0 : Fin 1)).1
  exact eq_of_heq eq

private theorem arrow_transport {C : Type*} [Category* C] {A B A' B' : C}
    (F : C ⥤ CofSp) (h₀ : A = A') (h₁ : B = B') (f : A' ⟶ B') :
    Arrow.mk (F.map (eqToHom h₀ ≫ f ≫ eqToHom h₁.symm)) = Arrow.mk (F.map f) := by
  subst A' B'
  simp

theorem originalMayRankBarFamilyParallelTerminal_groth (g : SM (X p) (k m)) :
    Arrow.mk ((fib1 (C := CofSp)).map (originalMaySubdivisionParallelFamilyArrow p (k m) (a₀ p m g) (a₁ p m g))) =
      Arrow.mk (face p m 0 g) := by
  refine (arrow_transport (fib1 (C := CofSp))
    (originalMaySubdivisionEdgeFamily_obj_eq_of_parallel p (k m) (a₀ p m g) (a₁ p m g) 0)
    (originalMaySubdivisionEdgeFamily_obj_eq_of_parallel p (k m) (a₀ p m g) (a₁ p m g) 1)
    (originalMaySubdivisionFamilyArrow p (k m) (a₁ p m g).edge)).trans ?_
  exact originalMayRankBarFamilyTerminal_groth p m g

end StableAdams.EvenPicardSpectrum.MayRectification
