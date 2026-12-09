module

public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Components of the singular complex

For every topological space `Y`, sending the singular vertex at `y` to its path component gives a
bijection `π₀ (Sing Y) ≃ π₀^{path} Y`, natural in continuous maps, with no local connectedness or
separation assumption.
-/

open CategoryTheory Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

/-- The bijection `c_Y : π₀ (Sing Y) ≃ π₀^{path} Y`. -/
noncomputable def singularPiZeroEquiv (Y : TopCat.{u}) :
    (TopCat.toSSet.obj Y).π₀ ≃ ZerothHomotopy Y :=
  TopCat.zerothHomotopyEquiv.symm

lemma singularPiZeroEquiv_mk (Y : TopCat.{u}) (y : (TopCat.toSSet.obj Y) _⦋0⦌) :
    singularPiZeroEquiv Y (SSet.π₀.mk y) = ZerothHomotopy.mk (TopCat.toSSetObj₀Equiv y) :=
  TopCat.zerothHomotopyEquiv_symm_mk y

/-- Naturality: `c_Z ∘ π₀(Sing f) = π₀^{path}(f) ∘ c_Y`. -/
lemma singularPiZeroEquiv_naturality {Y Z : TopCat.{u}} (f : Y ⟶ Z)
    (a : (TopCat.toSSet.obj Y).π₀) :
    singularPiZeroEquiv Z (SSet.mapπ₀ (TopCat.toSSet.map f) a) =
      zerothMap f.hom (singularPiZeroEquiv Y a) := by
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective a
  rw [SSet.mapπ₀_mk, singularPiZeroEquiv_mk, singularPiZeroEquiv_mk, zerothMap_mk]
  rfl

end StableAdams.GammaSpaceHomotopyTheory
