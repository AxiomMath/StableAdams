module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Morphism.PermutativeFunctor
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.GeneralSystemRigidSection
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphereScheme.Endofunctor
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.FrobeniusGaloisAction
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.FrobeniusPoints
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# The Γ-level integral Adams operation `ψ̂^q` is the completed Frobenius on `F̄_q`

* `psiRigS p k F`: the completed map of `F`-point Γ-spaces with rigid sections induced by `psiSNHom k`
  (generic `zRigHomC`);
* `psi_frob_preGamma`, **`psi_frob_rigS`**: `psiRigS p q (F̄_q) = labRigSCU p (Fr^q)`, from
  `psi_rigPts_frob` at full support: the Γ-level `ψ̂^q` on `F̄_q` is the completed Frobenius action.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.AlgebraicPermutativeCategories.EtGamma
  StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve


variable {q : ℕ} [Fact q.Prime]

variable (p : ℕ) [Fact p.Prime]

/-- **The completed map of `F`-point Γ-spaces with rigid sections induced by the integral Adams operation `ψ^k`.** -/
abbrev psiRigS (k : ℕ) (hk : 0 < k) (F : Type) [Field F] :
    rigSObjFCUG PZ (basepointFixed_SN ZB) (constSymm_SN ZB) p F ⟶
      rigSObjFCUG PZ (basepointFixed_SN ZB) (constSymm_SN ZB) p F :=
  zRigHomC CT hDG hRG hDG hRG (psiSNHom k hk) (basepointFixed_SN ZB) (basepointFixed_SN ZB)
    (E0F F ⋙ compU p) hTT (eFCU p F) (eFCU p F) (constSymm_SN ZB) (constSymm_SN ZB)

omit [Fact p.Prime] in
theorem psi_frob_preGamma :
    preHomCC CT hDG hDG (psiSNHom q (Fact.out : q.Prime).pos) (E0F (Fqbar q) ⋙ compU p) =
      structPreGammaMap ((ofNT (preNat (frobenius (Fqbar q) q))).whiskerRightU (compU p)) :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun r => by
    obtain ⟨a, x⟩ := r
    exact congrArg (Sigma.mk a) (congrFun (congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ k) : _ → _))
      (congrArg (compU p).map (psi_rigPts_frob (vecI a) Finset.univ))) x)))

/-- **The Γ-level integral Adams operation `ψ̂^q` on `F̄_q` is the completed Frobenius action.** -/
theorem psi_frob_rigS :
    psiRigS p q (Fact.out : q.Prime).pos (Fqbar q) =
      (show rigSObjFCUG PZ (basepointFixed_SN ZB) (constSymm_SN ZB) p (Fqbar q) ⟶
        rigSObjFCUG PZ (basepointFixed_SN ZB) (constSymm_SN ZB) p (Fqbar q) from
          labRigSCU p (frobenius (Fqbar q) q)) :=
  RigSHom.ext (GradedHom.ext (ObjectProperty.hom_ext _ (congrArg (EtGamma.normMap _ _) (psi_frob_preGamma p))))

end StableAdams.ArithmeticFractureSquare.PointNerve
