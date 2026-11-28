module

public import StableAdams.LinearAlgebra.Matrix.GeneralLinearGroup.Monomial
public import StableAdams.Analysis.Matrix.PolarDecomposition.DeformationRetractionDefs
public import StableAdams.Analysis.Matrix.PolarDecomposition.UnitaryCovariance
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.Measurability.Init
public import StableAdams.Topology.Algebra.UnitaryGroup.DiagonalPolar
public import StableAdams.Analysis.Matrix.PolarDecomposition.Coherence
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restricting the polar deformation to the torus and the monomial group

The polar strong deformation retraction of `GL_n` onto `U(n)` preserves `T_n` and `N_n`,
since its values are given by the polar formulas, which preserve the support pattern. It therefore
restricts to strong deformation retractions `T_n → T_n^c` and `N_n → N_n^c` in the subspace
topologies, with the same formulas.
-/

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory

open Matrix StableAdams.PolarDeformationRetraction StableAdams.MatrixPolarDecomposition.PolarEquivariance

variable {n : ℕ}

/-- A strong deformation retraction of a subgroup `S ≤ GL_n` onto `S ∩ U(n)` by polar formulas. -/
structure RestrictedPolarDeformation (n : ℕ) (S : Subgroup (MatrixUnits n)) where
  inclusion : C(S.comap Unitary.toUnits, S)
  inclusion_val : ∀ u, ((inclusion u : S) : MatrixUnits n) = Unitary.toUnits (u : U n)
  retraction : C(S, S.comap Unitary.toUnits)
  retraction_formula : ∀ a : S,
    ((retraction a : U n) : Mat n) = polarFactor ((a : MatrixUnits n) : Mat n)
  retracts : ∀ u, retraction (inclusion u) = u
  homotopy : C(I × S, S)
  homotopy_formula : ∀ (t : I) (a : S),
    (((homotopy (t, a) : S) : MatrixUnits n) : Mat n) =
      StableAdams.MatrixPolarDecomposition.PolarEquivariance.polarHomotopy t ((a : MatrixUnits n) : Mat n)
  at_zero : ∀ a, homotopy (⟨0, by norm_num⟩, a) = a
  at_one : ∀ a, homotopy (⟨1, by norm_num⟩, a) = inclusion (retraction a)
  fixed : ∀ (t : I) u, homotopy (t, inclusion u) = inclusion u

/-- Restriction of a polar deformation to any subgroup preserved by both polar maps. -/
def restrictDeformation (d : PolarDeformation n) (S : Subgroup (MatrixUnits n))
    (hr : ∀ a ∈ S, Unitary.toUnits (d.retraction a) ∈ S)
    (hH : ∀ (t : I), ∀ a ∈ S, d.homotopy (t, a) ∈ S) : RestrictedPolarDeformation n S where
  inclusion := ⟨fun u => ⟨Unitary.toUnits (u : U n), u.2⟩,
    (d.inclusion_continuous.comp continuous_subtype_val).subtype_mk _⟩
  inclusion_val _ := rfl
  retraction := ⟨fun a => ⟨d.retraction a, hr a a.2⟩,
    (d.retraction.continuous.comp continuous_subtype_val).subtype_mk _⟩
  retraction_formula a := StableAdams.MatrixPolarDecomposition.PolarEquivariance.polarCoherence.{0, 0, 0}.retraction_bridge n d a
  retracts u := Subtype.ext (d.retracts u)
  homotopy := ⟨fun p => ⟨d.homotopy (p.1, p.2), hH p.1 p.2 p.2.2⟩,
    (d.homotopy.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  homotopy_formula t a := StableAdams.MatrixPolarDecomposition.PolarEquivariance.polarCoherence.{0, 0, 0}.homotopy_bridge n d a t
  at_zero a := Subtype.ext (d.at_zero a)
  at_one a := Subtype.ext (d.at_one a)
  fixed t u := Subtype.ext (d.fixed t u)

theorem retraction_supportedOn (d : PolarDeformation n) {σ : Equiv.Perm (Fin n)}
    {a : MatrixUnits n} (ha : SupportedOn σ (a : Mat n)) :
    SupportedOn σ (Unitary.toUnits (d.retraction a) : Mat n) := by
  change SupportedOn σ ((d.retraction a : U n) : Mat n)
  rw [StableAdams.MatrixPolarDecomposition.PolarEquivariance.polarCoherence.{0, 0, 0}.retraction_bridge n d a]
  exact (ha.polarFactor a).1

theorem homotopy_supportedOn (d : PolarDeformation n) {σ : Equiv.Perm (Fin n)}
    {a : MatrixUnits n} (ha : SupportedOn σ (a : Mat n)) (t : I) :
    SupportedOn σ (d.homotopy (t, a) : Mat n) := by
  rw [StableAdams.MatrixPolarDecomposition.PolarEquivariance.polarCoherence.{0, 0, 0}.homotopy_bridge n d a t]
  exact (ha.polarHomotopy a t).1

/-- The polar deformation restricted to `T_n → T_n^c`. -/
def torusRestriction (d : PolarDeformation n) :
    RestrictedPolarDeformation n (torus (Fin n)) :=
  restrictDeformation d _ (fun _ ha => retraction_supportedOn d ha)
    fun t _ ha => homotopy_supportedOn d ha t

/-- The polar deformation restricted to `N_n → N_n^c`. -/
def monomialRestriction (d : PolarDeformation n) :
    RestrictedPolarDeformation n (monomial (Fin n)) :=
  restrictDeformation d _ (fun _ ⟨_, ha⟩ => ⟨_, retraction_supportedOn d ha⟩)
    fun t _ ⟨_, ha⟩ => ⟨_, homotopy_supportedOn d ha t⟩

/-! ### Two-sided equivariance restricted to the monomial group -/

end StableAdams.ConnectiveComplexKTheory
