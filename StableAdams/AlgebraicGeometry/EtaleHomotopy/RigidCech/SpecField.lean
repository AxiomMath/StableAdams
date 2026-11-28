module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.Basic
public import StableAdams.AlgebraicGeometry.Morphisms.Etale.ConnectedOverAlgClosed
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rigid Cech type of the spectrum of an algebraically closed field
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.AlgebraicPermutativeCategories

variable (k : Type u) [Field k] [IsAlgClosed k] (Ω : Type u) [Field Ω]

/-- Any two rigid covers of `Spec k` admit a (unique) map. -/
noncomputable def RigidCover.homSpecField (A B : RigidCover Ω (Spec (.of k))) : A ⟶ B :=
  have hA : ∀ x, IsIso (A.nbhd x).p := fun x => isIso_of_etale_of_connected k _ _
  have hB : ∀ x, IsIso (B.nbhd x).p := fun x => isIso_of_etale_of_connected k _ _
  ⟨fun x => (A.nbhd x).p ≫ inv (B.nbhd x).p, fun x => by simp,
    fun x => by rw [SepEtaleNbhd.fac_assoc, IsIso.comp_inv_eq, SepEtaleNbhd.fac]⟩

/-- The constant simplicial scheme `Spec k`. -/
noncomputable abbrev constSpec : SimplicialObject Scheme.{u} :=
  (Functor.const _).obj (Spec (.of k))

instance (n : SimplexCategoryᵒᵖ) : IsLocallyNoetherian ((constSpec k).obj n) :=
  inferInstanceAs (IsLocallyNoetherian (Spec (.of k)))

end StableAdams.AlgebraicPermutativeCategories
