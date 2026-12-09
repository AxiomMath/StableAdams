module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.Basic
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.LatchingObject
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coordinate subspaces of the product

* `incl_comp_retr_self`: a rigid inclusion followed by the corresponding retraction is the
  identity;
* `range_Fmap_incl`: the image of the coordinate insertion `F(T) → F(S)` is `{x | xⱼ = * for j ∉ T}`.
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {n : ℕ} {Yf : CWFactors.{u} n}

theorem incl_comp_retr_self {T S : Rig n} (h : T.carrier ⊆ S.carrier) :
    (RigidSubset.incl h : T ⟶ S) ≫ RigidSubset.retr h = 𝟙 T :=
  RigidSubset.hom_ext (by simp [RigidSubset.comp_supp, RigidSubset.incl, RigidSubset.retr])

theorem range_Fmap_incl {T S : Rig n} (h : T.carrier ⊆ S.carrier) :
    range (Fmap Yf (RigidSubset.incl h)) = {x | ∀ j : Crd S, j.1.succ ∉ T.carrier → coord Yf x j = Yf.y₀ j.1} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ j hj
    exact coord_Fmap_incl_out h y j hj
  · intro hx
    exact ⟨_, Fmap_incl_retr_of h x hx⟩

end StableAdams.ConnectiveComplexKTheory.Principalization
