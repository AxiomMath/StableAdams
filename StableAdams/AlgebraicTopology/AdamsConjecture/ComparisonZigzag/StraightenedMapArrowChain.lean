module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.GluedZigzag
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The points-to-étale transformation on the sphere systems

* `thetaN`: the transformation `θ = η̃ ≫ α̃ : pts ⟶ Map(K, ét)`, and `ptsToEt_eq`: `ptsToEt` is the
  map of Γ-spaces with rigid sections induced by `θ` (`etRigHom`);
* `AlphaWeak P hP`: the full-nerve `α̃` comparison for a graded permutative category `P`, the
  proposition that `α̃` is a weak equivalence on every full nerve of `P`;
* `ptEN`, `etEN`, `ptGL`: the points and étale Γ-spaces with rigid sections of `𝒟¹` and the points
  Γ-space of `GL(𝒟)`, with `θ` on `𝒟¹` and `GL(𝒟)` (`thetaEN`, `thetaGL`);
* `gluedJ`: the map `j : X̂ ⟶ Ét_p 𝓝(𝒟¹)` out of the straightened object of the glued zigzag, on
  rigid sections.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

variable (p : ℕ) [Fact p.Prime]

local notation "Cp" => StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p
local notation "Kt" => etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ)

/-! ### The points-to-étale transformation -/

/-- `θ = η̃ ≫ α̃ : pts ⟶ Map(K, ét)`. -/
abbrev thetaN : ptsF Cp ⟶ etF Cp ⋙ ihom Kt :=
  etaN Cp (EtaLift.completionNaturalPairing₀ p) ≫ alphaTildeN Cp

/-- genuine full-nerve `α̃` comparison for `P`. -/
def AlphaWeak (P : GradedPermCat (Over specC)) (hP : GoodFactors P) : Prop :=
  ∀ {n : ℕ} (J : Fin n → ℕ), SSetW.IsWeakEquivalence ((alphaTildeN Cp).app (fullL P hP J))

variable {P : GradedPermCat (Over specC)} (hP : GoodFactors P) (hpt : P.BasepointFixed) (hcs : ConstSymm P)

/-- `ptsToEt` is the rigid map of `θ`. -/
theorem ptsToEt_eq (eP : Vtx (ptsF Cp)) (eS : Vtx (setF Cp ⋙ ihom Kt)) (eE : Vtx (etF Cp ⋙ ihom Kt)) :
    ptsToEt p eP eS eE =
      etRigHom goodFactors_SN (basepointFixed_SN specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_SN specC) (thetaN p) eP eE :=
  (etRigHom_comp _ _ _ eP eS eE _ _).symm

/-! ### The points Γ-spaces -/

/-- The normalizer Γ-space of `𝒟¹` on points. -/
abbrev ptEN (e : Vtx (ptsF Cp)) :=
  etRigObj _ goodFactors_EN (basepointFixed_EN specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_EN specC) (ptsF Cp) e

/-- `Ét_p` of the normalizer Γ-space of `𝒟¹`. -/
abbrev etEN (e : Vtx (etF Cp ⋙ ihom Kt)) :=
  etRigObj _ goodFactors_EN (basepointFixed_EN specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_EN specC) (etF Cp ⋙ ihom Kt) e

/-- The general-linear Γ-space on points. -/
abbrev ptGL (e : Vtx (ptsF Cp)) :=
  etRigObj _ goodFactors_DGL (basepointFixed_DGL specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_DGL specC) (ptsF Cp) e

/-- `θ` on `𝒟¹`. -/
abbrev thetaEN (e : Vtx (ptsF Cp)) (f : Vtx (etF Cp ⋙ ihom Kt)) : ptEN p e ⟶ etEN p f :=
  etRigHom goodFactors_EN (basepointFixed_EN specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_EN specC) (thetaN p) e f

/-- `θ` on `GL(𝒟)`. -/
abbrev thetaGL (e : Vtx (ptsF Cp)) (f : Vtx (etF Cp ⋙ ihom Kt)) : ptGL p e ⟶ etGL p f :=
  etRigHom goodFactors_DGL (basepointFixed_DGL specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_DGL specC) (thetaN p) e f

/-! ### The straightened glued zigzag on rigid sections -/

section Chain

variable (hz : ZWeak (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙ ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ)))) (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙ ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ)))) (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙ ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ)))) (n : ℕ) (I : Vec n)

/-- The map `j : X̂ ⟶ Ét_p 𝓝(𝒟¹)` of the straightened glued zigzag on rigid sections. -/
abbrev gluedJ :
    hat (secNat (ptsToEt p eP eS eE) n I) (secNat (rigZ (etF Cp ⋙ ihom Kt) e₁ eE) n I) ⟶ (etEN p e₁).X.sec n I :=
  jM (secNat (ptsToEt p eP eS eE) n I) (secNat (rigZ (etF Cp ⋙ ihom Kt) e₁ eE) n I)

end Chain

end StableAdams.ArithmeticFractureSquare.ModP.Et
