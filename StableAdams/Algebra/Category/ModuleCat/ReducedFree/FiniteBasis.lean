module

public import StableAdams.AlgebraicTopology.GammaSpace.Discrete
public import StableAdams.Algebra.Category.ModuleCat.ReducedFree.SmashPairing
import StableAdams.AlgebraicTopology.Completion.AffineResolution.ReducedFreeProduct

@[expose] public section

open CategoryTheory Finset
open scoped BigOperators

noncomputable section

namespace StableAdams.EilenbergMacLaneRingSpectrum

open StableAdams.ArithmeticFractureSquare.ReducedFree StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma

variable (R : Type) [CommRing R]

abbrev finiteVecSpace (X : FinPt) : Submodule R (X.Elt → R) :=
  LinearMap.ker (LinearMap.proj 0)

def finiteDelta (X : FinPt) (x : X.Elt) : finiteVecSpace R X :=
  ⟨fun y ↦ if y = x ∧ x ≠ 0 then 1 else 0, by
    change (if 0 = x ∧ x ≠ 0 then (1 : R) else 0) = 0
    simp only [ite_eq_right_iff]
    intro h
    exact (h.2 h.1.symm).elim⟩

theorem finiteDelta_zero (X : FinPt) : finiteDelta R X 0 = 0 := by
  apply Subtype.ext
  funext y
  simp [finiteDelta]

def finiteToVec (X : FinPt) :
    Lmod R (FinPt.toPointed.obj X) →ₗ[R] finiteVecSpace R X :=
  lift (M := ModuleCat.of R (finiteVecSpace R X))
    ⟨fun x ↦ finiteDelta R X x.down, finiteDelta_zero R X⟩

theorem finiteToVec_e (X : FinPt) (x : X.Elt) :
    finiteToVec R X (e (X := FinPt.toPointed.obj X) (ULift.up x)) = finiteDelta R X x :=
  lift_e _ _

def finiteFromVec (X : FinPt) :
    finiteVecSpace R X →ₗ[R] Lmod R (FinPt.toPointed.obj X) where
  toFun v := ∑ x, v.1 x • e (X := FinPt.toPointed.obj X) (ULift.up x)
  map_add' v w := by
    simp only [Submodule.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.smul_sum, smul_smul]

theorem finiteFromVec_delta (X : FinPt) (x : X.Elt) :
    finiteFromVec R X (finiteDelta R X x) =
      e (X := FinPt.toPointed.obj X) (ULift.up x) := by
  change (∑ y, (if y = x ∧ x ≠ 0 then (1 : R) else 0) • e (X := FinPt.toPointed.obj X) (ULift.up y)) = _
  by_cases hx : x = 0
  · subst hx
    simp only [ne_eq, not_true_eq_false, and_false, ite_false, zero_smul, Finset.sum_const_zero]
    exact (e_point (FinPt.toPointed.obj X)).symm
  · rw [Finset.sum_eq_single x]
    · simp [hx]
    · intro y _ hy
      simp [hy]
    · simp

theorem finiteFromVec_toVec (X : FinPt) :
    (finiteFromVec R X).comp (finiteToVec R X) = LinearMap.id := by
  apply Lmod_ext
  intro x
  rcases x with ⟨x⟩
  change finiteFromVec R X (finiteToVec R X (e (ULift.up x))) = _
  rw [finiteToVec_e]
  exact finiteFromVec_delta R X x

theorem finiteToVec_fromVec (X : FinPt) :
    (finiteToVec R X).comp (finiteFromVec R X) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  funext y
  change (finiteToVec R X (∑ x, v.1 x • e (X := FinPt.toPointed.obj X) (ULift.up x))).1 y = v.1 y
  simp only [map_sum, map_smul, finiteToVec_e]
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    finiteDelta, smul_eq_mul]
  by_cases hy : y = 0
  · subst hy
    rw [show v.1 0 = 0 from v.2]
    apply Finset.sum_eq_zero
    intro x _
    rw [ite_eq_right (fun h ↦ h.2 h.1.symm), mul_zero]
  · rw [Finset.sum_eq_single y]
    · simp [hy]
    · intro x _ hx
      simp [Ne.symm hx]
    · simp

def finiteVecPointedIso (X : FinPt) :
    (linearize (R := R)).obj (FinPt.toPointed.obj X) ≅ ptVec R X where
  hom := ⟨finiteToVec R X, by exact map_zero (finiteToVec R X)⟩
  inv := ⟨finiteFromVec R X, by exact map_zero (finiteFromVec R X)⟩
  hom_inv_id := Pointed.Hom.ext (funext fun x ↦
    LinearMap.congr_fun (finiteFromVec_toVec R X) x)
  inv_hom_id := Pointed.Hom.ext (funext fun x ↦
    LinearMap.congr_fun (finiteToVec_fromVec R X) x)

end StableAdams.EilenbergMacLaneRingSpectrum
