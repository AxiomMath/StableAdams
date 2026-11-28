module

public import StableAdams.Algebra.Category.ModuleCat.ReducedFree.FiniteBasis
import StableAdams.AlgebraicTopology.Completion.AffineResolution.ReducedFreeProduct

@[expose] public section

open CategoryTheory Finset
open scoped BigOperators

noncomputable section

namespace StableAdams.EilenbergMacLaneRingSpectrum

open StableAdams.ArithmeticFractureSquare.ReducedFree StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma

variable (R : Type) [CommRing R]

def finitePush {X Y : FinPt} (f : X ⟶ Y) :
    finiteVecSpace R X →ₗ[R] finiteVecSpace R Y where
  toFun := push f
  map_add' v w := by
    apply Subtype.ext
    funext y
    change (if y = 0 then 0 else ∑ t ∈ univ.filter (fun t ↦ f.toFun t = y),
      (v.1 t + w.1 t)) =
      (if y = 0 then 0 else ∑ t ∈ univ.filter (fun t ↦ f.toFun t = y), v.1 t) +
      (if y = 0 then 0 else ∑ t ∈ univ.filter (fun t ↦ f.toFun t = y), w.1 t)
    by_cases hy : y = 0 <;> simp [hy, Finset.sum_add_distrib]
  map_smul' c v := by
    apply Subtype.ext
    funext y
    change (if y = 0 then 0 else ∑ t ∈ univ.filter (fun t ↦ f.toFun t = y),
      c * v.1 t) =
      c * (if y = 0 then 0 else ∑ t ∈ univ.filter (fun t ↦ f.toFun t = y), v.1 t)
    by_cases hy : y = 0 <;> simp [hy, Finset.mul_sum]

theorem finitePush_delta {X Y : FinPt} (f : X ⟶ Y) (x : X.Elt) :
    finitePush R f (finiteDelta R X x) = finiteDelta R Y (f.toFun x) := by
  by_cases hx : x = 0
  · subst hx
    rw [finiteDelta_zero, map_zero, f.map_zero, finiteDelta_zero]
  apply Subtype.ext
  funext y
  by_cases hy : y = 0
  · subst hy
    exact (finitePush R f (finiteDelta R X x)).2.trans
      (finiteDelta R Y (f.toFun x)).2.symm
  change (if y = 0 then 0 else
    ∑ t ∈ univ.filter (fun t ↦ f.toFun t = y), if t = x ∧ x ≠ 0 then (1 : R) else 0) =
    (if y = f.toFun x ∧ f.toFun x ≠ 0 then 1 else 0)
  simp only [ne_eq, hy, ite_false, hx, not_false_eq_true, and_true]
  rw [Finset.sum_ite_eq']
  by_cases hxy : f.toFun x = y
  · have hfx : f.toFun x ≠ 0 := hxy ▸ hy
    simp [hxy, hfx, hy]
  · simp [hxy, Ne.symm hxy]

theorem finiteToVec_natural {X Y : FinPt} (f : X ⟶ Y) :
    (finiteToVec R Y).comp (Lmap (FinPt.toPointed.map f)) =
      (finitePush R f).comp (finiteToVec R X) := by
  apply Lmod_ext
  intro x
  rcases x with ⟨x⟩
  change finiteToVec R Y (Lmap (FinPt.toPointed.map f) (e (ULift.up x))) =
    finitePush R f (finiteToVec R X (e (ULift.up x)))
  erw [Lmap_e, finiteToVec_e, finiteToVec_e, finitePush_delta]

def finiteVecNatIso :
    FinPt.toPointed.{0} ⋙ linearize (R := R) ≅ pointedFunctor R :=
  NatIso.ofComponents (finiteVecPointedIso R) (fun {X Y} f ↦ by
    apply Pointed.Hom.ext
    funext v
    exact LinearMap.congr_fun (finiteToVec_natural R f) v)

end StableAdams.EilenbergMacLaneRingSpectrum
