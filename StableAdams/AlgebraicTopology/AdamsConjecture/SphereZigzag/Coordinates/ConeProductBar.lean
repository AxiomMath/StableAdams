module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.Coordinates.ConeProductHomotopyEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Equivariance of the realized cone product of the zigzag leg `(E, N) ⟶ (𝒟, GL)`

In grade `m + 1`:

* `labT_rhoN`, `fXrTau_act`: the realized cone product `|τ|` (`fXrTau`) is equivariant along
  `rhoN = psiT ∘ nPtHom` from the realized `(E, N)` coordinate `actXE` to the realized `(𝒟, GL)`
  coordinate `actXD`;
* `xrTau_act`: hence `xrToCS ∘ |τ|` is equivariant from `actXE` to the `P(N_{m+1})`-space `csNE`.
-/

noncomputable section

open CategoryTheory StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

variable (m : ℕ)

theorem labT_rhoN (h : Pt (NStr SpecC (m + 1))) :
    labT m (rhoN m h) = GradedPermCat.fGAn (sphereTauHom SpecC) (show GradedPermCat.GP PEN (m + 1) from h) := by
  change (glPtMulEquiv (m + 1)).symm (psiT (m + 1) (psiT (m + 1) (nPtHom (m + 1) h))) = _
  rw [psiT_involutive]
  change (glPtMulEquiv (m + 1)).symm (glPtMulEquiv (m + 1) (nPtToGL (m + 1) h)) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

/-- **`|τ|` is equivariant along `rhoN`.** -/
theorem fXrTau_act (x : enBlock.Xr (m + 1)) (h : Pt (NStr SpecC (m + 1))) :
    fXrTau m ((actXE m).act x h) = (actXD m).act (fXrTau m x) (rhoN m h) := by
  have e := BlockPres.fXr_actR (sphereTauHom SpecC) (BP := enBlock) (BQ := dglBlock) (m + 1) x
    (show GradedPermCat.GP PEN (m + 1) from h)
  refine e.trans ?_
  change _ = dglBlock.actR (m + 1) (fXrTau m x) (labT m (rhoN m h))
  rw [labT_rhoN]
  rfl

theorem xrTau_act (x : enBlock.Xr (m + 1)) (h : Pt (NStr SpecC (m + 1))) :
    xrToCS m (fXrTau m ((actXE m).act x h)) = (csNE m).act (xrToCS m (fXrTau m x)) h := by
  rw [fXrTau_act]
  exact xrToCS_actXD m _ _

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
