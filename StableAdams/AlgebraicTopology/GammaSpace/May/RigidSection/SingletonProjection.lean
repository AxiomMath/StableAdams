module

public import StableAdams.AlgebraicTopology.SphericalFibration.RepresentationSphere.GradedSphere
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Coordinates
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Singleton coordinates of forward records as `Σ`-points

* `sig_cast`: a cast along an equality of grades does not change a `Σ`-point;
* `vcoord_sigma`: the singleton coordinate `v_t` of a forward record `b`, as a point of `Σ k, V_k`,
  is the image of the singleton object `b_{0,t}` under `P.obEquiv`;
* `castT`: transport of sphere points along an equality of grades `i = j`; by `castT_of_sig`, if
  `⟨i, x⟩ = ⟨j, y⟩` in `Σ k, SphT k` then the transport of `x` is `y`.
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.FixedSmashData StableAdams.PolarDeformationRetraction

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.GammaBar

/-! ### Σ-coordinates -/

lemma sig_cast {F : ℕ → Type u} {i j : ℕ} (h : i = j) (x : F i) : (⟨j, h ▸ x⟩ : Σ k, F k) = ⟨i, x⟩ := by
  subst h; rfl

variable {P : FixedSmashData.{u}} {A : Type} [DecidableEq A] [LinearOrder A] {a₀ : A} {I : NatGrade A a₀}

/-- **Singleton points as `Σ`-points**: `⟨I t, v_t⟩ = ⟨|a_{0,t}|, a_{0,t}⟩`. -/
lemma vcoord_sigma (b : FwdOb P I) (t : {t : A // t ≠ a₀}) :
    (⟨I t, vcoord b t⟩ : Σ k, P.V k) = P.obEquiv (b.1.ob (single t)) := by
  rw [vcoord_eq_fwdRec, sig_cast]
  exact (P.obEquiv_eq_ptAt _ _).symm

/-! ### Transport along grade identities -/

/-- Transport of sphere points along `i = j`. -/
def castT : {i j : ℕ} → i = j → SphT i → SphT j
  | _, _, rfl => id

theorem castT_of_sig {i j : ℕ} {x : SphT i} {y : SphT j} (hs : (⟨i, x⟩ : Σ k, SphT k) = ⟨j, y⟩) (h : i = j) :
    castT h x = y := by
  cases h
  exact eq_of_heq (Sigma.mk.inj_iff.1 hs).2

end StableAdams.ConnectiveComplexKTheory.GammaBar
