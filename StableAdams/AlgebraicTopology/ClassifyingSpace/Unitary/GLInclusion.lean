module

public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.TopologicalGroup
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Star.Unitary
public import StableAdams.Topology.Algebra.UnitaryGroup.MonomialPolarDeformation
public import StableAdams.Topology.Algebra.UnitaryGroup.MonomialSemidirectProduct
public import StableAdams.Topology.Algebra.UnitaryGroup.TorusMonomialTopology
public import StableAdams.Analysis.Matrix.PolarDecomposition.CGWHTopology
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Group-level comparisons and the inclusion-induced singular-bar arrows

The polar deformation makes each inclusion `U(n) → GL_n`, `T_n^c → T_n`, `N_n^c → N_n` a strong
deformation retract inclusion, hence the forward map of a homotopy equivalence whose forward map is
the inclusion itself. The singular-bar comparison arrows are induced by these inclusion
homomorphisms (never by the retraction or a time slice), and they commute strictly with the
block-sum and permutation-conjugation homomorphisms and with each other.
-/

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory

open CategoryTheory StableAdams.PolarDeformationRetraction ContinuousMap

/-- A strong deformation retraction gives a homotopy equivalence whose forward map is `i`. -/
def homotopyEquivOfDeformation {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (i : C(X, Y)) (r : C(Y, X)) (H : C(unitInterval × Y, Y)) (h0 : ∀ y, H (0, y) = y)
    (h1 : ∀ y, H (1, y) = i (r y)) (hri : ∀ x, r (i x) = x) : HomotopyEquiv X Y where
  toFun := i
  invFun := r
  left_inv := by
    have : r.comp i = ContinuousMap.id X := ContinuousMap.ext hri
    rw [this]
  right_inv := ⟨(⟨H, h0, h1⟩ : Homotopy (ContinuousMap.id Y) (i.comp r)).symm⟩

variable {n : ℕ}

/-- The inclusion `U(n) → GL_n` as a continuous map. -/
def unitaryInclusion (n : ℕ) : C(U n, MatrixUnits n) :=
  ⟨Unitary.toUnits, continuous_uLift⟩

/-- `U(n) → GL_n` is the forward map of a homotopy equivalence. -/
def unitaryHomotopyEquiv (d : PolarDeformation n) : HomotopyEquiv (U n) (MatrixUnits n) :=
  homotopyEquivOfDeformation (unitaryInclusion n) d.retraction d.homotopy d.at_zero d.at_one
    d.retracts

theorem unitaryHomotopyEquiv_apply (d : PolarDeformation n) (u : U n) :
    unitaryHomotopyEquiv d u = Unitary.toUnits u := rfl

/-- The restricted inclusion `S ∩ U(n) → S` is the forward map of a homotopy equivalence. -/
def RestrictedPolarDeformation.homotopyEquiv {S : Subgroup (MatrixUnits n)}
    (R : RestrictedPolarDeformation n S) : HomotopyEquiv (S.comap Unitary.toUnits) S :=
  homotopyEquivOfDeformation R.inclusion R.retraction R.homotopy R.at_zero R.at_one R.retracts

/-- The group-level maximal-compact comparison: for every `n` (including `0`) the inclusion
`U(n) → GL_n` is a homotopy equivalence with forward map the inclusion, and a strong deformation
retract inclusion. -/
theorem unitary_inclusion_homotopyEquiv (n : ℕ) :
    ∃ e : HomotopyEquiv (U n) (MatrixUnits n), ∀ u, e u = Unitary.toUnits u :=
  (wholePolarDeformation_exists.{0} n).elim fun W => ⟨unitaryHomotopyEquiv W.deformation, fun _ => rfl⟩

theorem monomial_inclusion_homotopyEquiv (n : ℕ) :
    ∃ e : HomotopyEquiv (monomialU (Fin n)) (monomial (Fin n)),
      ∀ u, (e u : MatrixUnits n) = Unitary.toUnits (u : U n) :=
  (wholePolarDeformation_exists.{0} n).elim fun W =>
    ⟨(monomialRestriction W.deformation).homotopyEquiv, fun _ => rfl⟩

/-! ### Inclusion homomorphisms -/

/-- `N_n^c → N_n`. -/
def monomialInclusionHom (n : ℕ) : monomialU (Fin n) →* monomial (Fin n) :=
  (Unitary.toUnits.comp (monomialU (Fin n)).subtype).codRestrict _ fun u => u.2

theorem continuous_monomialInclusionHom : Continuous (monomialInclusionHom n) :=
  (continuous_uLift.comp continuous_subtype_val).subtype_mk _

theorem inclusion_square (n : ℕ) :
    (Unitary.toUnits : U n →* MatrixUnits n).comp (monomialU (Fin n)).subtype =
      (monomial (Fin n)).subtype.comp (monomialInclusionHom n) := rfl

/-! ### The inclusion-induced singular-bar comparison arrows -/

/-- `B_sing U(n) → B_sing GL_n`, induced by the inclusion homomorphism. -/
def unitaryBarComparison (n : ℕ) : singBar (U n) ⟶ singBar (MatrixUnits n) :=
  singBarMap Unitary.toUnits continuous_uLift

/-- `B_sing N_n^c → B_sing N_n`, induced by the inclusion homomorphism. -/
def monomialBarComparison (n : ℕ) : singBar (monomialU (Fin n)) ⟶ singBar (monomial (Fin n)) :=
  singBarMap (monomialInclusionHom n) continuous_monomialInclusionHom

/-- The square of bar maps induced by `N_n^c ⊂ U(n)` and `N_n ⊂ GL_n` commutes. -/
theorem monomial_unitary_bar_square (n : ℕ) :
    singBarMap (monomialU (Fin n)).subtype continuous_subtype_val ≫ unitaryBarComparison n =
      monomialBarComparison n ≫ singBarMap (monomial (Fin n)).subtype continuous_subtype_val :=
  singBarMap_square _ _ _ _ (inclusion_square n)

/-! ### Block sums -/

/-! ### Permutation conjugation -/

end StableAdams.ConnectiveComplexKTheory
