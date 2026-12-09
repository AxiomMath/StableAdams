module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.ForwardLoopClass
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.TorusClassGenerator
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.BarTorusComparison
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.ForwardLoopClass

@[expose] public section

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.ProdSimplex
open StableAdams.ArithmeticFractureSquare.Bar StableAdams.SequentialMappingCone.SequentialCone
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open TauCeti StableAdams.SectionedFibrationClassification.CBar
open scoped MonoidalCategory

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

open private unaryReal unaryFibre unaryAdams unaryVertex unaryPrism unaryPrism_end
  baseLeg intervalLeg from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop
open private RankOneFrame from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.TorusClassGenerator
open private frameVertex from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.BarTorusComparison
open private sphereLeft sphereMay forward chosenClosing from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.ForwardLoopClass

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

private abbrev sphereBase := (sphereLeft p q hpq).comp (unaryVertex p q hpq)

private theorem sphereLeft_prism (t : unitInterval) (z : unaryReal p q hpq) :
    sphereLeft p q hpq (unaryPrism p q hpq (t, z)) = sphereBase p q hpq z := by
  let R := unaryFibre p q hpq
  let L := placCorrectedRankOneUnaryToSphereBar p q hpq
  let H := productHomeoOfCompact R interval
  let x := H.symm (z, intervalHomeo t)
  let π := CartesianMonoidalCategory.fst R interval
  have hLeg : intervalLeg p q hpq ≫ L = π ≫ baseLeg p q hpq ≫ L := by
    simp only [L, placCorrectedRankOneUnaryToSphereBar, Category.assoc, intervalLeg, baseLeg,
      placCorrectedRankOneUnaryToMayGrade, pushout.inl_desc_assoc, pushout.inr_desc_assoc]
    rfl
  have hFirst : SSet.toTop.map π x = z := by
    have h : coordEquiv R interval x = (z, intervalHomeo t) := H.apply_symm_apply _
    rw [coordEquiv_apply] at h
    exact congrArg Prod.fst h
  change SSet.toTop.map L (SSet.toTop.map (intervalLeg p q hpq) x) =
    SSet.toTop.map L (SSet.toTop.map (baseLeg p q hpq) z)
  calc
    _ = SSet.toTop.map (intervalLeg p q hpq ≫ L) x := by
      rw [Functor.map_comp, ConcreteCategory.comp_apply]
    _ = SSet.toTop.map (baseLeg p q hpq ≫ L) (SSet.toTop.map π x) := by
      rw [hLeg, Functor.map_comp, ConcreteCategory.comp_apply]
    _ = _ := by rw [hFirst, Functor.map_comp, ConcreteCategory.comp_apply]

private theorem sphereBase_invariant (z : unaryReal p q hpq) :
    sphereBase p q hpq (unaryAdams p q hpq z) = sphereBase p q hpq z := by
  have h := unaryPrism_end p q hpq true z
  simp only [ite_true, Functor.map_comp, ConcreteCategory.comp_apply] at h
  exact (congrArg (sphereLeft p q hpq) h).symm.trans (sphereLeft_prism p q hpq 1 z)

/-- The image of the actual return path is already a loop in the one-object sphere bar. -/
def placCorrectedRankOneUnarySphereBarReturn
    (z : unaryReal p q hpq) (c : Path (unaryAdams p q hpq z) z) :
    Path (sphereBase p q hpq z) (sphereBase p q hpq z) :=
  (c.map (sphereBase p q hpq).continuous).cast (sphereBase_invariant p q hpq z).symm rfl

/-- The sphere-bar left arrow collapses the interval and retains the entire return path. -/
theorem placCorrectedRankOneUnaryToSphereBar_forward_homotopic_return
    (z : unaryReal p q hpq) (c : Path (unaryAdams p q hpq z) z) :
    ((placCorrectedRankOneUnaryForwardLoop p q hpq z c).map (sphereLeft p q hpq).continuous).Homotopic
      (placCorrectedRankOneUnarySphereBarReturn p q hpq z c) := by
  let f := unaryAdams p q hpq
  let g := sphereBase p q hpq
  let T := placCorrectedRankOneUnaryIntervalTorusMap p q hpq
  let L := sphereLeft p q hpq
  let F := descInvariant f g (sphereBase_invariant p q hpq)
  have h (x : Torus f) : L (T x) = F x := by
    induction x using Quot.ind with
    | mk x =>
      cases x with
      | inl x => rfl
      | inr x => exact sphereLeft_prism p q hpq x.1 x.2
  let ℓ := loop f z c
  have equality : ((placCorrectedRankOneUnaryForwardLoop p q hpq z c).map L.continuous) =
      ℓ.map F.continuous := by
    exact Path.ext (funext fun t => h (ℓ t))
  rw [equality]
  exact descInvariant_loop f g (sphereBase_invariant p q hpq) z c

end StableAdams.PLocalStableAdamsConjecture
