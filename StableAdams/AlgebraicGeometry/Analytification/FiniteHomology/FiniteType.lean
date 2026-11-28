module

public import StableAdams.AlgebraicTopology.ProHomotopy.Cohomology.HomologyDuality
public import StableAdams.AlgebraicGeometry.Analytification.FiniteHomology.SimplicialScheme
import StableAdams.AlgebraicGeometry.Analytification.FiniteHomology.Affine
import StableAdams.AlgebraicGeometry.Analytification.FiniteHomology.AffineCover
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial
open StableAdams.AlgebraicPermutativeCategories StableAdams.EtaleHomotopyType.AnalyticMiddle

namespace StableAdams.AnalyticFiniteHomology

theorem affinePointHomology (p : ℕ) [Fact p.Prime] : AffinePointHomology p := by
  intro Z hA hL n
  let : IsAffine Z.left := hA
  let : LocallyOfFiniteType Z.hom := hL
  exact finiteHomology_affinePt (ZMod p) Z n

theorem finiteTypePointHomology (p : ℕ) [Fact p.Prime] : FiniteTypePointHomology p :=
  finiteTypePointHomology_of_affine p (affinePointHomology p)

theorem finite_singX (p : ℕ) [Fact p.Prime] (X : SimplicialObject (Over SpecC))
    (hL : ∀ m : ℕ, LocallyOfFiniteType (X.obj (op ⦋m⦌)).hom)
    (hC : ∀ m : ℕ, CompactSpace (X.obj (op ⦋m⦌)).left) (n : ℕ) :
    FiniteDimensional (ZMod p)
      (StableAdams.EtaleHomotopyType.HolimTot.HH (ZMod p) (singX ptFunctor (X := X)) n) :=
  finite_singX_of_finite_type_point_homology p (finiteTypePointHomology p) X hL hC n

end StableAdams.AnalyticFiniteHomology
