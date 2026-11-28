module

public import StableAdams.AlgebraicTopology.ClassifyingSpace.Torus.RationalHomology
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.NormalizerTransfer
public import Mathlib.Topology.Algebra.Star.Unitary
public import StableAdams.Topology.Algebra.UnitaryGroup.TorusMonomialTopology
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rational homology of the selected bars of the matrix tori

Continuous group isomorphisms `T_ι^c = torusU ι ≅ ι → U(1) ≅ ι → S¹ ≅ Fin (card ι) → S¹` and the
identification of `ker (N_ι^c → Σ_ι)` with `T_ι^c` transport the torus-bar computation to the
selected bars of the compact torus, of the kernel torus used by the normalizer transfer and (by
the polar deformation) of the complex torus `T_n`. Consequences for `B_sing N_ι^c`: vanishing of
odd rational homology.
-/

noncomputable section

open CategoryTheory Opposite StableAdams.PolarDeformationRetraction
open scoped Simplicial

namespace StableAdams.ConnectiveComplexKTheory

/-- `U(1) ≅ S¹`. -/
def unitaryCircleEquiv : unitary ℂ ≃* Circle where
  toFun u := ⟨(u : ℂ), by
    change (u : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]; exact CStarRing.norm_coe_unitary u⟩
  invFun z := ⟨(z : ℂ), mem_unitary_complex_of_norm (by
    have := z.2; change (z : ℂ) ∈ Metric.sphere (0 : ℂ) 1 at this
    rwa [mem_sphere_zero_iff_norm] at this)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem continuous_unitaryCircleEquiv : Continuous unitaryCircleEquiv :=
  continuous_subtype_val.subtype_mk _

theorem continuous_unitaryCircleEquiv_symm : Continuous unitaryCircleEquiv.symm :=
  continuous_subtype_val.subtype_mk _

/-- Reindexing a product of circles. -/
def circlePiReindex {α β : Type} (e : α ≃ β) : (α → Circle) ≃* (β → Circle) where
  toFun f := f ∘ e.symm
  invFun g := g ∘ e
  left_inv f := by funext a; simp
  right_inv g := by funext b; simp
  map_mul' _ _ := rfl

theorem continuous_circlePiReindex {α β : Type} (e : α ≃ β) : Continuous (circlePiReindex e) :=
  continuous_pi fun b => continuous_apply (e.symm b)

theorem continuous_circlePiReindex_symm {α β : Type} (e : α ≃ β) :
    Continuous (circlePiReindex e).symm :=
  continuous_pi fun a => continuous_apply (e a)

/-- Coordinatewise `U(1) ≅ S¹`. -/
def unitaryCirclePi (α : Type) : (α → unitary ℂ) ≃* (α → Circle) :=
  MulEquiv.piCongrRight fun _ => unitaryCircleEquiv

theorem continuous_unitaryCirclePi (α : Type) : Continuous (unitaryCirclePi α) :=
  continuous_pi fun a => continuous_unitaryCircleEquiv.comp (continuous_apply a)

theorem continuous_unitaryCirclePi_symm (α : Type) : Continuous (unitaryCirclePi α).symm :=
  continuous_pi fun a => continuous_unitaryCircleEquiv_symm.comp (continuous_apply a)

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- `T_ι^c ≅ Fin (card ι) → S¹` as topological groups. -/
def torusUCircleEquiv : torusU ι ≃* TorusN (Fintype.card ι) :=
  (torusUContinuousMulEquiv (ι := ι)).toMulEquiv.trans
    ((unitaryCirclePi ι).trans (circlePiReindex (Fintype.equivFin ι)))

theorem continuous_torusUCircleEquiv : Continuous (torusUCircleEquiv ι) :=
  (continuous_circlePiReindex _).comp
    ((continuous_unitaryCirclePi ι).comp (torusUContinuousMulEquiv (ι := ι)).continuous_toFun)

theorem continuous_torusUCircleEquiv_symm : Continuous (torusUCircleEquiv ι).symm :=
  (torusUContinuousMulEquiv (ι := ι)).continuous_invFun.comp
    ((continuous_unitaryCirclePi_symm ι).comp (continuous_circlePiReindex_symm _))

/-- **Rational homology of the compact torus bar**: for every finite `ι` (including the empty
type), `dim H_m(B_sing T_ι^c; ℚ)` is the number of monomials of degree `m/2` in `card ι` variables
for even `m` and `0` for odd `m`. -/
theorem finrank_ratH_torusUBar (m : ℕ) :
    Module.finrank ℚ (ratH (singBar (torusU ι)) m) =
      if Even m then Nat.multichoose (Fintype.card ι) (m / 2) else 0 := by
  rw [(ratHMapIso (singBarIsoOfMulEquiv (torusUCircleEquiv ι) (continuous_torusUCircleEquiv ι)
    (continuous_torusUCircleEquiv_symm ι)) m).toLinearEquiv.finrank_eq, finrank_ratH_torusBar]

/-- The kernel of `N_ι^c → Σ_ι` is the compact torus. -/
def kerTorusEquiv : (normPerm (ι := ι)).ker ≃* torusU ι :=
  (MulEquiv.subgroupCongr (ker_normPerm (ι := ι))).trans
    (Subgroup.subgroupOfEquivOfLe (torusU_le_monomialU (ι := ι)))

theorem continuous_kerTorusEquiv : Continuous (kerTorusEquiv ι) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem continuous_kerTorusEquiv_symm : Continuous (kerTorusEquiv ι).symm :=
  (continuous_subtype_val.subtype_mk _).subtype_mk _

instance finite_ratH_kerBar (m : ℕ) :
    Module.Finite ℚ (ratH (singBar (normPerm (ι := ι)).ker) m) :=
  Module.Finite.equiv ((ratHMapIso (singBarIsoOfMulEquiv (kerTorusEquiv ι)
    (continuous_kerTorusEquiv ι) (continuous_kerTorusEquiv_symm ι)) m) ≪≫
    ratHMapIso (singBarIsoOfMulEquiv (torusUCircleEquiv ι) (continuous_torusUCircleEquiv ι)
      (continuous_torusUCircleEquiv_symm ι)) m).symm.toLinearEquiv

end StableAdams.ConnectiveComplexKTheory
