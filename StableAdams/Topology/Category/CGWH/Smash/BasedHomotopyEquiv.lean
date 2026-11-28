module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Realization.GeneratorHomeomorph
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Symmetry
public import StableAdams.Topology.Homotopy.Telescope.CofibrationSequence
public import StableAdams.Topology.Category.CGWH.Smash.BasedHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Topology

namespace StableAdams.SectionedFibrationClassification.PointedSingularCWWeak

open StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.PtCGWH StableAdams.SectionedFibrationClassification.RealizedSmashPower
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevelEquivalence
open StableAdams.SectionedFibrationClassification.TopSmashBasedHomotopy
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.CWHEP

universe u

def swapHomeo {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (a : A) (b : B) :
    TopSmash a b ≃ₜ TopSmash b a where
  toFun := TopSmash.swap
  invFun := TopSmash.swap
  left_inv z := by induction z using Quot.ind with | mk p => rfl
  right_inv z := by induction z using Quot.ind with | mk p => rfl
  continuous_toFun := TopSmash.continuous_swap
  continuous_invFun := TopSmash.continuous_swap

noncomputable def leftEquiv {A A' B : Type u} [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace B]
    {a : A} {a' : A'} (b : B) (e : BasedHomotopyEquiv A A' a a') :
    BasedHomotopyEquiv (TopSmash a b) (TopSmash a' b) (smashBase a b) (smashBase a' b) :=
  ((basedHomeo (swapHomeo a b) rfl).trans (rightEquiv b e)).trans
    (basedHomeo (swapHomeo b a') rfl)

noncomputable def bothEquiv {A A' B B' : Type u} [TopologicalSpace A] [TopologicalSpace A']
    [TopologicalSpace B] [TopologicalSpace B'] {a : A} {a' : A'} {b : B} {b' : B'}
    (e : BasedHomotopyEquiv A A' a a') (f : BasedHomotopyEquiv B B' b b') :
    BasedHomotopyEquiv (TopSmash a b) (TopSmash a' b') (smashBase a b) (smashBase a' b') :=
  (leftEquiv b e).trans (rightEquiv a' f)

theorem bothEquiv_mk {A A' B B' : Type u} [TopologicalSpace A] [TopologicalSpace A']
    [TopologicalSpace B] [TopologicalSpace B'] {a : A} {a' : A'} {b : B} {b' : B'}
    (e : BasedHomotopyEquiv A A' a a') (f : BasedHomotopyEquiv B B' b b') (x : A) (y : B) :
    (bothEquiv e f).toFun (TopSmash.mk (kPair x y)) =
      TopSmash.mk (kPair (e.toFun x) (f.toFun y)) := rfl

end StableAdams.SectionedFibrationClassification.PointedSingularCWWeak
