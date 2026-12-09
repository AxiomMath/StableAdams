module

public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.SingularCovering
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Homotopy.TopCat.Basic
public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.Transfer
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Homotopy.TopCat.ToSSet

@[expose] public section

open CategoryTheory Topology StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.AnalyticPower

/-- The kernel of the component's coordinatewise power is finite for positive exponent. -/
instance finite_analytic_power_ker (d k : ℕ) [NeZero k] :
    Finite ((powMonoidHom (α := Fin d → ℂˣ) k).ker) := by
  let coord : (powMonoidHom (α := Fin d → ℂˣ) k).ker → Fin d → rootsOfUnity k ℂ :=
    fun z i ↦ ⟨z.1 i, by
      have hz : (z.1 ^ k : Fin d → ℂˣ) = 1 := z.2
      exact congrFun hz i⟩
  exact Finite.of_injective coord fun x y h ↦ Subtype.ext (funext fun i ↦
    congrArg Subtype.val (congrFun h i))

/-- The literal coordinatewise power on a finite units component is a quotient covering. -/
theorem analytic_power_quotient_cover (d k : ℕ) [NeZero k] :
    IsQuotientCoveringMap (powMonoidHom (α := Fin d → ℂˣ) k)
      (powMonoidHom (α := Fin d → ℂˣ) k).ker := by
  have hopen : IsOpenQuotientMap (powMonoidHom (α := Fin d → ℂˣ) k) := by
    change IsOpenQuotientMap (Pi.map (fun _ : Fin d ↦ fun z : ℂˣ ↦ z ^ k))
    exact IsOpenQuotientMap.piMap fun _ ↦
      (Complex.isQuotientCoveringMap_npow k).isOpenQuotientMap
  exact hopen.isQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
    (Set.Finite.isDiscrete (inferInstanceAs
      (Finite ((powMonoidHom (α := Fin d → ℂˣ) k).ker))))

/-- The archived covering projection acts by the same power on each original coordinate. -/
theorem analytic_power_quotient_proj_apply (d k : ℕ) [NeZero k]
    (z : Fin d → ℂˣ) (i : Fin d) :
    (projTop (analytic_power_quotient_cover d k) z) i = z i ^ k := rfl

/-- Each actual kernel translation on the units component is homotopic to the identity. -/
def analytic_power_deck_homotopy (d k : ℕ) [NeZero k]
    (g : (powMonoidHom (α := Fin d → ℂˣ) k).ker) :
    TopCat.Homotopy (smulTop (analytic_power_quotient_cover d k) g)
      (𝟙 (TopCat.of (Fin d → ℂˣ))) := by
  let path : Path (g : Fin d → ℂˣ) (1 : Fin d → ℂˣ) :=
    PathConnectedSpace.somePath _ _
  refine
    { toFun := fun p ↦ path p.1 * p.2
      continuous_toFun := (path.continuous.comp continuous_fst).mul continuous_snd
      map_zero_left := fun x ↦ ?_
      map_one_left := fun x ↦ ?_ }
  · change path 0 * x = (g : Fin d → ℂˣ) * x
    rw [path.source]
  · change path 1 * x = x
    rw [path.target, one_mul]

/-- Singular homology of the identity acts as the identity. -/
theorem homologyMap_toSSet_id_apply (X : TopCat.{0}) (r : ℕ)
    (x : ratH (TopCat.toSSet.obj X) r) :
    (SSet.homologyMap (TopCat.toSSet.map (𝟙 X)) ratCoeff r).hom x = x := by
  rw [CategoryTheory.Functor.map_id, SSet.homologyMap_id]
  rfl

/-- The archived singular covering's deck representation is trivial on rational homology. -/
theorem analytic_power_deck_rat_homology (d k : ℕ) [NeZero k] (r : ℕ)
    (g : (powMonoidHom (α := Fin d → ℂˣ) k).ker)
    (x : ratH (singCovering (analytic_power_quotient_cover d k)).Sset r) :
    cov_homologyRep (singCovering (analytic_power_quotient_cover d k)) r g x = x := by
  rw [cov_homologyRep_apply]
  change (SSet.homologyMap
    (TopCat.toSSet.map (smulTop (analytic_power_quotient_cover d k) g)) ratCoeff r).hom x = x
  rw [(analytic_power_deck_homotopy d k g).toSSet.congr_homologyMap ratCoeff r]
  exact homologyMap_toSSet_id_apply _ r x

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.AnalyticPower
