module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.GammaSpace.Basic
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.SingularUnit
import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.SimplyConnected
import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite homology comparison under actual simplicial realization

The realization–singular unit transports degreewise homology comparisons.
Positive Γ-level connectivity supplies the basepoint-independent π₁ premise
for the finite Whitehead theorem. Provenance: fracture-adams.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaConnectivity
open TauCeti
open scoped Topology.Homotopy
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

private theorem realization_homology_square {K L : SSet.{u}} (f : K ⟶ L)
    (R : Type u) [CommRing R] (i : ℕ) :
    SSet.homologyMap (sSetTopAdj.unit.app K) (ModuleCat.of R R) i ≫
        SSet.homologyMap (TopCat.toSSet.map (SSet.toTop.map f)) (ModuleCat.of R R) i =
      SSet.homologyMap f (ModuleCat.of R R) i ≫
        SSet.homologyMap (sSetTopAdj.unit.app L) (ModuleCat.of R R) i := by
  rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp]
  congr 1
  exact (sSetTopAdj.unit.naturality f).symm

/-- A degreewise simplicial homology isomorphism gives the actual singular one. -/
theorem realization_homology_isIso {K L : SSet.{u}} (f : K ⟶ L)
    (R : Type u) [CommRing R] (i : ℕ)
    (h : IsIso (SSet.homologyMap f (ModuleCat.of R R) i)) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (SSet.toTop.map f))
      (ModuleCat.of R R) i) := by
  let _ := h
  let _ := StableAdams.ArithmeticFractureSquare.SimplicialModel.isIso_homologyMap_unit R K i
  let _ := StableAdams.ArithmeticFractureSquare.SimplicialModel.isIso_homologyMap_unit R L i
  have : IsIso (SSet.homologyMap (sSetTopAdj.unit.app K) (ModuleCat.of R R) i ≫
      SSet.homologyMap (TopCat.toSSet.map (SSet.toTop.map f)) (ModuleCat.of R R) i) := by
    rw [realization_homology_square]
    infer_instance
  exact IsIso.of_isIso_comp_left
    (SSet.homologyMap (sSetTopAdj.unit.app K) (ModuleCat.of R R) i) _

/-- A degreewise simplicial homology epimorphism gives the actual singular one. -/
theorem realization_homology_epi {K L : SSet.{u}} (f : K ⟶ L)
    (R : Type u) [CommRing R] (i : ℕ)
    (h : Epi (SSet.homologyMap f (ModuleCat.of R R) i)) :
    Epi (SSet.homologyMap (TopCat.toSSet.map (SSet.toTop.map f))
      (ModuleCat.of R R) i) := by
  let _ := h
  let _ := StableAdams.ArithmeticFractureSquare.SimplicialModel.isIso_homologyMap_unit R L i
  have : Epi (SSet.homologyMap (sSetTopAdj.unit.app K) (ModuleCat.of R R) i ≫
      SSet.homologyMap (TopCat.toSSet.map (SSet.toTop.map f)) (ModuleCat.of R R) i) := by
    rw [realization_homology_square]
    infer_instance
  exact epi_of_epi
    (SSet.homologyMap (sSetTopAdj.unit.app K) (ModuleCat.of R R) i) _

/-- Every point of the actual second-or-higher Γ-level has trivial π₁. -/
theorem nablaLevel_pi1_subsingleton_at (B : GammaSpace.{u}) (m : ℕ)
    (x : SSet.toTop.obj (PtSSet.toSSet.obj (B.nablaLevel (m + 2)))) :
    Subsingleton (HomotopyGroup (Fin 1)
      (SSet.toTop.obj (PtSSet.toSSet.obj (B.nablaLevel (m + 2)))) x) := by
  let _ := pathConnectedSpace_nablaLevel B (m + 1)
  let _ := subsingleton_pi1_nablaLevel B m
  exact (homotopyGroupEquivOfPath
    (PathConnectedSpace.somePath x (PtSSet.realBase (B.nablaLevel (m + 2))))).injective.subsingleton

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
