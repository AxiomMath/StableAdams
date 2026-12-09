module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.Basic
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fat wedge of the coordinate product diagram

For the rigid-subset Reedy structure `RigidSubset.reedyStructure` (`rR`; direct maps = inclusions)
and the coordinate product diagram `Ffun Yf : Rig n ⥤ TopCat`:

* `FW S = {x ∈ F(S) | ∃ j, xⱼ = *}`, the fat wedge with the subspace topology of the CGWH product;
* `coord_Fmap_incl_out`, `coord_Fmap_incl_in`: the coordinates of a coordinate insertion
  `F(U) → F(S)`;
* `Fmap_incl_retr_of`: points of `F(T)` whose coordinates outside `U` are basepoints come from
  `F(U)`.
-/

open CategoryTheory Limits Set Topology StableAdams.SectionedFibrationClassification

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {n : ℕ} (Yf : CWFactors.{u} n)

/-- The Reedy structure of the rigid category. -/
abbrev rR : HomotopicalAlgebra.ReedyStructure (RigidSubset.inverse : MorphismProperty (Rig n))
    RigidSubset.direct ℕ :=
  RigidSubset.reedyStructure

/-- **The fat wedge** `{x ∈ F(S) | ∃ j, xⱼ = *}` with its subspace topology. -/
abbrev FW (S : Rig n) : Type u := {x : Fobj Yf S // ∃ j, coord Yf x j = Yf.y₀ j.1}

variable {Yf}

/-! ### Coordinate insertions -/

theorem coord_Fmap_incl_out {U S : Rig n} (h : U.carrier ⊆ S.carrier) (x : Fobj Yf U) (j : Crd S)
    (hj : j.1.succ ∉ U.carrier) : coord Yf (Fmap Yf (RigidSubset.incl h) x) j = Yf.y₀ j.1 := by
  rw [coord_Fmap]; exact dite_eq_right hj

theorem coord_Fmap_incl_in {U S : Rig n} (h : U.carrier ⊆ S.carrier) (x : Fobj Yf U) (j : Crd S)
    (hj : j.1.succ ∈ U.carrier) : coord Yf (Fmap Yf (RigidSubset.incl h) x) j = coord Yf x ⟨j.1, hj⟩ := by
  rw [coord_Fmap]; exact dite_eq_left hj

/-- Points of `F(T)` with all coordinates outside `U` basepoints come from `F(U)`. -/
theorem Fmap_incl_retr_of {U T : Rig n} (h : U.carrier ⊆ T.carrier) (x : Fobj Yf T)
    (hx : ∀ j : Crd T, j.1.succ ∉ U.carrier → coord Yf x j = Yf.y₀ j.1) :
    Fmap Yf (RigidSubset.incl h) (Fmap Yf (RigidSubset.retr h) x) = x := by
  funext c
  show coord Yf (Fmap Yf _ (Fmap Yf _ x)) c = coord Yf x c
  by_cases hc : c.1.succ ∈ U.carrier
  · rw [coord_Fmap_incl_in h _ c hc, coord_Fmap, dite_eq_left (show c.1.succ ∈ (RigidSubset.retr h).supp from hc)]
  · rw [coord_Fmap_incl_out h _ c hc, hx c hc]

variable (Yf)

variable {Yf}

variable (Yf)

end StableAdams.ConnectiveComplexKTheory.Principalization
