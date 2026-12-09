module

public import TauCeti.Analysis.Complex.Circle.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Category.TopCat.Sphere
public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.TopologicalGroup
public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.Transfer
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import TauCeti.AlgebraicTopology.Singular.Torus.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rational homology of the nerve levels of the circle bar

The `p`-th nerve level of the selected bar of a topological group `G` is homeomorphic to `Gᵖ`.
For the circle group, `Gᵖ` is the torus `(S¹)ᵖ`, so Tau Ceti's torus computation gives
`dim H_q(N_p(*, S¹); ℚ) = (p choose q)`.
-/

noncomputable section

universe u

open CategoryTheory StableAdams.SectionedFibrationClassification Opposite TopologicalSpace
open scoped Simplicial

namespace StableAdams.ConnectiveComplexKTheory

/-- The k-ification of a compactly generated space is homeomorphic to the space. -/
def kspaceHomeomorph (Y : Type u) [TopologicalSpace Y] [UCompactlyGeneratedSpace.{u} Y] :
    KSpace Y ≃ₜ Y where
  toFun y := y
  invFun y := y
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_kspace_val
  continuous_invFun := continuous_id_iff_le.2 UCompactlyGeneratedSpace.le_compactlyGenerated

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SequentialSpace G]
  [T2Space G]

/-- The `p`-th nerve level of the selected bar of `G` is homeomorphic to `Gᵖ`, provided the
product `PUnit × Gᵖ` is compactly generated (for instance, `G` metrizable). -/
def barLevelHomeomorph (p : ℕ) [UCompactlyGeneratedSpace.{u} (PUnit.{u + 1} × (Fin p → G))] :
    (barCat G).Level p ≃ₜ (Fin p → G) :=
  ((pointAction G).levelHomeomorph p).trans
    ((kspaceHomeomorph _).trans (Homeomorph.punitProd _))

/-- Rational singular homology of homeomorphic spaces. -/
def ratHomologyHomeo {X Y : TopCat.{0}} (e : X ≃ₜ Y) (q : ℕ) :
    ratH (TopCat.toSSet.obj X) q ≅ ratH (TopCat.toSSet.obj Y) q :=
  (SSet.homologyFunctor ratCoeff q).mapIso (TopCat.toSSet.mapIso (TopCat.isoOfHomeo e))

/-- The unit circle is homeomorphic to the `1`-sphere of the Euclidean plane. -/
def circleHomeomorphSphere : Circle ≃ₜ TopCat.sphere.{0} 1 :=
  Circle.homeomorphSphere.trans
    ((Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype (p := fun z => z ∈ Metric.sphere 0 1)
      (q := fun x => x ∈ Metric.sphere 0 1) fun z => by
        simp [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]).trans
      Homeomorph.ulift.symm)

/-- **Homology of the circle-bar levels.** -/
theorem finrank_ratH_circleBarLevel (p q : ℕ) :
    Module.finrank ℚ (ratH (TopCat.toSSet.obj ((barCat Circle).internalNerve.obj (op ⦋p⦌))) q) =
      p.choose q := by
  let e : (barCat Circle).internalNerve.obj (op ⦋p⦌) ≃ₜ
      TopCat.of (Fin p → TopCat.sphere.{0} 1) :=
    (barLevelHomeomorph Circle p).trans (Homeomorph.piCongrRight fun _ => circleHomeomorphSphere)
  rw [(ratHomologyHomeo e q).toLinearEquiv.finrank_eq]
  have h := ModuleCat.finrank_singularHomology_torus (k := ℚ) ratCoeff (Fin p) q
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  refine h.trans ?_
  simp

instance finite_ratH_circleBarLevel (p q : ℕ) :
    Module.Finite ℚ (ratH (TopCat.toSSet.obj ((barCat Circle).internalNerve.obj (op ⦋p⦌))) q) := by
  let e : (barCat Circle).internalNerve.obj (op ⦋p⦌) ≃ₜ
      TopCat.of (Fin p → TopCat.sphere.{0} 1) :=
    (barLevelHomeomorph Circle p).trans (Homeomorph.piCongrRight fun _ => circleHomeomorphSphere)
  have : Module.Finite ℚ (ratH (TopCat.toSSet.obj (TopCat.of (Fin p → TopCat.sphere.{0} 1))) q) :=
    ModuleCat.finite_singularHomology_torus (k := ℚ) ratCoeff (Fin p) q
  exact Module.Finite.equiv (ratHomologyHomeo e q).symm.toLinearEquiv

end StableAdams.ConnectiveComplexKTheory
