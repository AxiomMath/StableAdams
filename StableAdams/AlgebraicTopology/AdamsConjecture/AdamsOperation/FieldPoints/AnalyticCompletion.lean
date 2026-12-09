module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.CompletedFrobenius
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.Teichmuller.DiskToSphereSectionSquare
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.AnalyticFrobeniusSquare
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic Adams operation on the source of the paper's `κ` zigzag

The paper's zigzag starts at the universe-`1` completed analytic Γ-space `rigSObjAnCU p`, with
first backward leg the completed topological Teichmüller arrow `iotaTopRigSCU` (an equivalence for `p ≠ q`).

* **`psiAnRigSCU p k`**: the completed analytic Adams operation on `rigSObjAnCU p` (`psiSNHom k` through
  `E0an ⋙ compU p`, generic `zRigHomC`);
* `psi_iotaTopU_preGamma`, **`psi_iotaTopU_square`**: `ψ̂^k_{F̄_q} ≫ ι^{top} = ι^{top} ≫ ψ̂^k_an` in `RigSObj.{1}`;
* **`iotaTopU_frob_psiAn`**: `F̂r^q ≫ ι^{top} = ι^{top} ≫ ψ̂^q_an` (`psi_frob_rigS`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.AlgebraicPermutativeCategories.EtGamma
  StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten

attribute [local irreducible] bisimplicialDiag

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q) (k : ℕ) (hk : 0 < k)

/-- **The completed analytic Adams operation in universe `1`.** -/
abbrev psiAnRigSCU : rigSObjAnCU p ⟶ rigSObjAnCU p :=
  zRigHomC CT hDG hRG hDG hRG (psiSNHom k hk) (basepointFixed_SN ZB) (basepointFixed_SN ZB)
    (E0an ⋙ compU p) hTT (eAnCU p) (eAnCU p) (constSymm_SN ZB) (constSymm_SN ZB)

omit [Fact p.Prime] in
theorem psi_iotaTopU_preGamma :
    preHomCC CT hDG hDG (psiSNHom k hk) (E0F (Fqbar q) ⋙ compU p) ≫
        structPreGammaMap ((iotaTopST E).whiskerRightU (compU p)) =
      structPreGammaMap ((iotaTopST E).whiskerRightU (compU p)) ≫
        preHomCC CT hDG hDG (psiSNHom k hk) (E0an ⋙ compU p) :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun s => ConcreteCategory.hom_ext _ _ fun r => by
    obtain ⟨a, x⟩ := r
    exact congrArg (Sigma.mk a) (congrFun (congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ s) : _ → _))
      (sqU (E0F (Fqbar q)) E0an (compU p) (homFCC CT hDG hDG (psiSNHom k hk) (vecI a))
        ((iotaTopST E).appF (vecI a)) ((iotaTopST E).appF (vecI a)) (iotaTop_psi_full E k hk (vecI a)))) x)))

/-- **The universe-`1` completed topological Teichmüller arrow intertwines `ψ̂^k` with `ψ̂^k_an`.** -/
theorem psi_iotaTopU_square :
    psiRigS p k hk (Fqbar q) ≫ (show rigSObjFCUG PZ (basepointFixed_SN ZB) (constSymm_SN ZB) p (Fqbar q) ⟶
        rigSObjAnCU p from iotaTopRigSCU p E) =
      (show rigSObjFCUG PZ (basepointFixed_SN ZB) (constSymm_SN ZB) p (Fqbar q) ⟶ rigSObjAnCU p from
        iotaTopRigSCU p E) ≫ psiAnRigSCU p k hk :=
  RigSHom.ext (GradedHom.ext (ObjectProperty.hom_ext _
    ((EtGamma.normMap_comp _ _ _ _ _).symm.trans ((congrArg (EtGamma.normMap _ _)
      (psi_iotaTopU_preGamma p E k hk)).trans (EtGamma.normMap_comp _ _ _ _ _)))))

/-- **The analytic Adams square on the source of the paper zigzag**: `F̂r^q ≫ ι^{top} = ι^{top} ≫ ψ̂^q_an`. -/
theorem iotaTopU_frob_psiAn :
    labRigSCU p (frobenius (Fqbar q) q) ≫ iotaTopRigSCU p E =
      iotaTopRigSCU p E ≫ psiAnRigSCU p q (Fact.out : q.Prime).pos :=
  (congrArg (· ≫ (show rigSObjFCUG PZ (basepointFixed_SN ZB) (constSymm_SN ZB) p (Fqbar q) ⟶ rigSObjAnCU p from
    iotaTopRigSCU p E)) (psi_frob_rigS p).symm).trans (psi_iotaTopU_square p E q (Fact.out : q.Prime).pos)

end StableAdams.ArithmeticFractureSquare.PointNerve
