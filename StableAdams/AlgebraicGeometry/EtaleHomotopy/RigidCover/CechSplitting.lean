module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Hypercover.CechSplitting
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.ConnectedSummand
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.EtaleHypercovering
import StableAdams.AlgebraicGeometry.Morphisms.SigmaSeparated
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The splitting of the Čech nerve of a rigid cover

The total map `∐ₓ Uₓ ⟶ X` of a rigid cover is étale and separated, and when `Ω` is separably closed
and receives the residue fields of `X`, every point of every Čech term lies under an `Ω`-point.
Hence the Čech nerve of a rigid cover is split (`RigidCover.cechSplitting`).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType


variable {Ω : Type u} [Field Ω] {X : Scheme.{u}}

instance RigidCover.isSeparated_totalMap (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X) :
    IsSeparated A.totalMap :=
  isSeparated_sigmaDesc _

/-- Every point of every Čech term of a rigid cover lies under an `Ω`-point. -/
lemma RigidCover.cech_hpt [IsSepClosed Ω]
    (hΩ₀ : ∀ z : X, Nonempty (X.residueField z ⟶ CommRingCat.of Ω))
    (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X) (m : ℕ)
    (p : (Arrow.mk A.totalMap).cechNerve.obj (op ⦋m⦌)) :
    ∃ y : Spec (.of Ω) ⟶ (Arrow.mk A.totalMap).cechNerve.obj (op ⦋m⦌), CechSplitting.pt Ω y = p := by
  haveI : Etale (Arrow.mk A.totalMap).hom := RigidCover.etale_totalMap A
  obtain ⟨φ⟩ := residueField_embed_of_etale (CechFace.base (Arrow.mk A.totalMap) m) hΩ₀ p
  refine ⟨Spec.map φ ≫ Scheme.fromSpecResidueField _ p, ?_⟩
  have h := CechSplitting.mem_of_factors Ω (Scheme.fromSpecResidueField _ p) _ (Spec.map φ) rfl
  rw [Scheme.range_fromSpecResidueField] at h
  exact h

/-- **The splitting of the Čech nerve of a rigid cover.** -/
def RigidCover.cechSplitting [IsSepClosed Ω]
    (hΩ₀ : ∀ z : X, Nonempty (X.residueField z ⟶ CommRingCat.of Ω))
    (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X) :
    SimplicialObject.Splitting (Arrow.mk A.totalMap).cechNerve :=
  haveI : Etale (Arrow.mk A.totalMap).hom := RigidCover.etale_totalMap A
  haveI : IsSeparated (Arrow.mk A.totalMap).hom := RigidCover.isSeparated_totalMap A
  CechSplitting.cechSplitting (Arrow.mk A.totalMap) (RigidCover.cech_hpt hΩ₀ A)

end StableAdams.EtaleHomotopyType
