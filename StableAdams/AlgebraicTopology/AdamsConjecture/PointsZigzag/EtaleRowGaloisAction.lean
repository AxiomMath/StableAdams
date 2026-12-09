module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.StraightenedMapArrowChain
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.RigidSectionGalois
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Galois actions on the étale rows and equivariance of `η̃ ≫ α̃`, `z` and `τ̃`

For `ρ ∈ Gal(ℂ)` and the literal completion `C_p`:

* `descSN`: the integral descent datum of the `(S, N)` system with the Galois structures `galSN`
  (`IntDescent`, from `bcSN πZ`, `bcSN_isPullback_X/G`, `bcSN_comp_X/G`);
* **`thetaN_eq_etaLFT`**: the presentation comparison — `η̃ ≫ α̃ = thetaN p` (the composite of `rowEta`
  and `rowAlpha`) is `etaLFT p ℂ` (`etaTildeP_alphaTilde`, `eta_eq_bridge_etaH`); the source
  and target functors agree definitionally (`ptsF C_p = ptsE C_p`, `etF C_p ⋙ Map(K, -) = toDom ⋙ etE0 ℂ C_p`);
* `galEtS`, `galEtEN`, `galEtGL`: the conjugation actions (`tgtGal`, `normRigSAct`) on the three étale
  Γ-spaces with rigid sections `etS`, `etEN`, `etGL` at every vertex, strict right actions (`galEt*_one`,
  `galEt*_mul`);
* **`ptsToEt_gal`**: `ptsToEt ≫ galEtS ρ = galEtRigS ρ ≫ ptsToEt` (`etaLFT_intertwines descSN`,
  `normRigSHom_act`);
* the equivariance of `z` and `τ̃` is `rigZ_gal`, `rigTau_gal`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.AlgebraicPermutativeCategories.EtGamma
  StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 4000000

/-- **The integral descent datum of the `(S, N)` system** with the Galois structures `galSN`. -/
def descSN : IntDescent fixedSN where
  P₀ := (sphereSN specZ).toGradedPermCat
  β₀ := bcSN πZ
  hpX := bcSN_isPullback_X πZ
  hpG := bcSN_isPullback_G πZ
  βg ρ := galSN ρ
  hXρ ρ i s := bcSN_comp_X (galSpec ρ) πZ πZ (galSpec_πZ ρ) i s
  hGρ ρ i := bcSN_comp_G (galSpec ρ) πZ πZ (galSpec_πZ ρ) i

variable (p : ℕ) [Fact p.Prime]

local notation "Cp" => StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p
local notation "Kt" => etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ)

/-- **The presentation comparison**: `η̃ ≫ α̃` is the prescribed `η` on the LFT domain. -/
theorem thetaN_eq_etaLFT : thetaN p = FullDomain.etaLFT p ℂ := by
  ext A : 2
  exact (EtaLift.etaTildeP_alphaTilde A.obj Cp _).trans
    (PointsToEtaleType.eta_eq_bridge_etaH (PointsToEtaleType.completionPP₀ p) _ _).symm

/-! ### The Galois actions on the étale rows -/

variable (ρ : Gal ℂ)

/-- The conjugation action on `Ét_p 𝓝(𝒮)` with rigid sections. -/
abbrev galEtS (e : Vtx (etF Cp ⋙ ihom Kt)) : etS p e ⟶ etS p e :=
  Nerve.normRigSAct (lft_hD fixedSN goodFactors_SN) (lft_hR fixedSN goodFactors_SN) e (basepointFixed_SN specC)
    (constSymm_SN specC) (tgtGal (fun ρ => galSN ρ) ℂ Cp) ρ

/-- The conjugation action on `Ét_p 𝓝(𝒟¹)` with rigid sections. -/
abbrev galEtEN (e : Vtx (etF Cp ⋙ ihom Kt)) : etEN p e ⟶ etEN p e :=
  Nerve.normRigSAct (lft_hD fixedEN goodFactors_EN) (lft_hR fixedEN goodFactors_EN) e (basepointFixed_EN specC)
    (constSymm_EN specC) (tgtGal (fun ρ => galEN ρ) ℂ Cp) ρ

/-- The conjugation action on `Ét_p GL(𝒟)` with rigid sections. -/
abbrev galEtGL (e : Vtx (etF Cp ⋙ ihom Kt)) : etGL p e ⟶ etGL p e :=
  Nerve.normRigSAct (lft_hD fixedDGL goodFactors_DGL) (lft_hR fixedDGL goodFactors_DGL) e
    (basepointFixed_DGL specC) (constSymm_DGL specC) (tgtGal (fun ρ => galDGL ρ) ℂ Cp) ρ

omit [Fact p.Prime] in
variable {p} in
theorem galEtGL_one (e : Vtx (etF Cp ⋙ ihom Kt)) : galEtGL p 1 e = RigSHom.id _ :=
  Nerve.normRigSAct_one _ _ e _ _ _ (tgtGal_laws galoisLaws_DGL ℂ Cp)

omit [Fact p.Prime] in
theorem galEtGL_mul (σ : Gal ℂ) (e : Vtx (etF Cp ⋙ ihom Kt)) :
    (galEtGL p ρ e).comp (galEtGL p σ e) = galEtGL p (ρ * σ) e :=
  Nerve.normRigSAct_mul _ _ e _ _ _ (tgtGal_laws galoisLaws_DGL ℂ Cp) ρ σ

/-! ### Equivariance of `η̃ ≫ α̃` -/

/-- **Galois equivariance of the forward map** `𝓝(ℂ, 𝒮(ℂ)) → Ét_p 𝓝(𝒮)`: the source action is the semilinear
action, the target action conjugation. -/
theorem ptsToEt_gal (eP : Vtx (ptsF Cp)) (eS : Vtx (setF Cp ⋙ ihom Kt)) (eE : Vtx (etF Cp ⋙ ihom Kt)) :
    ptsToEt p eP eS eE ≫ galEtS p ρ eE = galEtRigS p ρ eP ≫ ptsToEt p eP eS eE := by
  rw [ptsToEt_eq, thetaN_eq_etaLFT]
  exact Nerve.normRigSHom_act (lft_hD fixedSN goodFactors_SN) (lft_hR fixedSN goodFactors_SN) eP eE
    (basepointFixed_SN specC) (constSymm_SN specC) _ _ (FullDomain.etaLFT p ℂ) (etaLFT_intertwines descSN p ℂ) ρ

end StableAdams.ArithmeticFractureSquare.PointNerve
