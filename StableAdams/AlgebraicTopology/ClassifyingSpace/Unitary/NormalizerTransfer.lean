module

public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.TwoSidedBar
public import StableAdams.LinearAlgebra.Matrix.GeneralLinearGroup.WeylGroup
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.Topology.Algebra.UnitaryGroup.TorusMonomialTopology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The permutation homomorphism of the compact monomial normalizer

For a finite index type `ι` (including the empty one), let `N_ι^c` be the compact monomial
normalizer and `Σ_ι` the Weyl group with the discrete topology (`WeylGrp`).

* `normPerm : N_ι^c → Σ_ι`, the permutation of a monomial unitary, is a continuous homomorphism
  (`continuous_normPerm`);
* `normSection : Σ_ι → N_ι^c`, the permutation matrices, is a section of it
  (`normPerm_normSection`);
* `ker_normPerm`: the kernel of `normPerm` is the compact torus `T_ι^c` inside `N_ι^c`;
* `kerConj_normSection_apply`: `Σ_ι` acts on the kernel by conjugation with permutation matrices
  (the Weyl action).
-/

noncomputable section

open CategoryTheory

namespace StableAdams.ConnectiveComplexKTheory

/-- The Weyl group `Σ_ι` with the discrete topology. -/
def WeylGrp (ι : Type) := Equiv.Perm ι

instance (ι : Type) : Group (WeylGrp ι) := inferInstanceAs (Group (Equiv.Perm ι))
instance (ι : Type) : TopologicalSpace (WeylGrp ι) := ⊥
instance (ι : Type) : DiscreteTopology (WeylGrp ι) := ⟨rfl⟩
instance (ι : Type) [Fintype ι] [DecidableEq ι] : Fintype (WeylGrp ι) :=
  inferInstanceAs (Fintype (Equiv.Perm ι))

variable {ι : Type} [Fintype ι] [DecidableEq ι]

instance : TopologicalSpace.MetrizableSpace (uLift ι).N :=
  inferInstanceAs (TopologicalSpace.MetrizableSpace (monomialU ι))

instance : FirstCountableTopology (uLift ι).N := inferInstance

/-- The permutation homomorphism `N_ι^c → Σ_ι`. -/
def normPerm : (uLift ι).N →* WeylGrp ι := (uLift ι).permHom

theorem continuous_normPerm : Continuous (normPerm (ι := ι)) :=
  IsLocallyConstant.continuous (Y := WeylGrp ι)
    ((uLift ι).isLocallyConstant_perm continuous_uLift)

/-- The permutation matrices as a section `Σ_ι → N_ι^c`. -/
def normSection : WeylGrp ι →* (uLift ι).N :=
  ((uLift ι).p).codRestrict _ fun σ => (uLift ι).p_mem_N σ

theorem normPerm_normSection (σ : WeylGrp ι) : normPerm (normSection σ) = σ := by
  change permOf ((uLift ι).ρ ((uLift ι).p σ)) = σ
  erw [(uLift ι).ρ_p]
  exact permOf_permUnit (show Equiv.Perm ι from σ)

/-- The kernel of `normPerm` is the compact torus inside `N_ι^c`. -/
theorem ker_normPerm : (normPerm (ι := ι)).ker = (uLift ι).T.subgroupOf (uLift ι).N :=
  (uLift ι).ker_permHom

/-- The Weyl action used is conjugation by the permutation unitary. -/
theorem kerConj_normSection_apply (σ : WeylGrp ι) (k : (normPerm (ι := ι)).ker) :
    ((kerConj normPerm normSection σ k : (uLift ι).N) : UG ι) =
      permUnitary σ * ((k : (uLift ι).N) : UG ι) * (permUnitary σ)⁻¹ := rfl

end StableAdams.ConnectiveComplexKTheory
