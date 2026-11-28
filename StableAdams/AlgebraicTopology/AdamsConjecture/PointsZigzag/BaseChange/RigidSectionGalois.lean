module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.RigidSection
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.Galois.NerveLocallyFiniteType
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.GaloisStructure
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.TeichmullerFrobeniusSquare
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.SemilinearAction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Galois equivariance of the Γ-level points bridge

For `ρ ∈ Gal(ℂ)`:

* `galIntRigS p ρ : rigSObjFCU p ℂ ⟶ rigSObjFCU p ℂ` is the action of `ρ⁻¹` on the complex points of the integral
  `(S, N)` system (`preNat (ρ⁻¹)`, a natural transformation of `E0F ℂ`), completed and lifted; it is
  `normRigSHom` of that transformation;
* `galEtRigS p e ρ` is the semilinear source action on the normalized points Γ-space of the `ℂ`-form:
  `Nerve.normRigSAct` of `srcGal (galSN ·) C_p`.

**`ptsBaseChangeRigS_gal`**: `ptsBaseChangeRigS p e ≫ galEtRigS p e ρ = galIntRigS p ρ ≫ ptsBaseChangeRigS p e`, an equation of
morphisms of Γ-spaces with rigid sections (`RigSObj.{1}`), base graded maps included. It is proved on the unnormalized
Γ-diagrams (`bridge_preAct`, summandwise `ptsBaseChangeIso_srcN` at the full nerves), then passed through
normalization (`normMap_comp`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob
  StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

attribute [local irreducible] bisimplicialDiag

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable (p : ℕ) [Fact p.Prime] (ρ : Gal ℂ)

/-- **The action of `ρ⁻¹` on the completed integral complex points Γ-space.** -/
abbrev galIntRigS : rigSObjFCU p ℂ ⟶ rigSObjFCU p ℂ :=
  normRigSHom CT hDT hRT (basepointFixed_SN ZB) (Functor.whiskerRight (preNat (ρ⁻¹).toRingHom) (compU p)) hTT
    (eFCU p ℂ) (eFCU p ℂ) (constSymm_SN ZB)

variable (e : StableAdams.ArithmeticFractureSquare.ModP.Et.Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))

/-- **The semilinear source action** on the normalized points Γ-space of the `ℂ`-form. -/
abbrev galEtRigS :
    StableAdams.ArithmeticFractureSquare.ModP.Et.etRigObj fixedSN goodFactors_SN (basepointFixed_SN specC) (constSymm_SN specC)
        (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) e ⟶
      StableAdams.ArithmeticFractureSquare.ModP.Et.etRigObj fixedSN goodFactors_SN (basepointFixed_SN specC) (constSymm_SN specC)
        (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) e :=
  Nerve.normRigSAct (lft_hD fixedSN goodFactors_SN) (lft_hR fixedSN goodFactors_SN) e (basepointFixed_SN specC)
    (constSymm_SN specC) (srcGal (fun ρ => galSN ρ) (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) ρ

omit [Fact p.Prime] in
/-- **The bridge intertwines the actions on the unnormalized Γ-diagrams.** -/
theorem bridge_preAct :
    structPreGammaMapX (ptsBaseChangeStruct p) ≫
        Nerve.preAct (lft_hD fixedSN goodFactors_SN) (lft_hR fixedSN goodFactors_SN)
          (srcGal (fun ρ => galSN ρ) (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) ρ =
      preGammaMap PZ CT hDT (Functor.whiskerRight (preNat (ρ⁻¹).toRingHom) (compU p)) ≫
        structPreGammaMapX (ptsBaseChangeStruct p) :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun q => by
    obtain ⟨a, x⟩ := q
    exact congrArg (Sigma.mk a) (congrFun (congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ k) : _ → _))
      (ptsBaseChangeIso_srcN (vecI a) Finset.univ ρ (lft_hD fixedSN goodFactors_SN (vecI a))
        (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)).symm) x)))

/-- **Galois equivariance of the Γ-level points bridge**: through `ptsBaseChangeRigS`, the action of `ρ⁻¹` on the
completed integral complex points is the semilinear source action of `ρ`, as morphisms of Γ-spaces with rigid
sections. -/
theorem ptsBaseChangeRigS_gal : ptsBaseChangeRigS p e ≫ galEtRigS p ρ e = galIntRigS p ρ ≫ ptsBaseChangeRigS p e :=
  RigSHom.ext (GradedHom.ext (ObjectProperty.hom_ext _
    ((EtGamma.normMap_comp _ _ _ _ _).symm.trans ((congrArg (EtGamma.normMap _ _) (bridge_preAct p ρ)).trans
      (EtGamma.normMap_comp _ _ _ _ _)))))

end StableAdams.ArithmeticFractureSquare.PointNerve
