module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.UncompletedAnalyticSource
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.AnalyticCompletion
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic Adams operation before completion, in universe `1`

* **`psiAnRigSU k hk`**: the analytic Adams operation `ψ^k` (`z ↦ z^k`, the integral Adams functor `psiSNHom k`) on the
  universe-`1` uncompleted analytic Γ-space with rigid sections `rigSObjAnU` (the source of the paper's `κ` zigzag);
* `psiAnU_pre`, **`psiAnU_unit`**: `ψ^k ≫ η = η ≫ ψ̂^k` for the universe-`1` completion unit `unitAnU`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.AlgebraicPermutativeCategories.EtGamma
  StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop

variable (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 0 < k)

/-- **The analytic Adams operation before completion, in universe `1`.** -/
abbrev psiAnRigSU : rigSObjAnU ⟶ rigSObjAnU :=
  zRigHomC CT hDG hRG hDG hRG (psiSNHom k hk) (basepointFixed_SN ZB) (basepointFixed_SN ZB)
    (E0an ⋙ idU) hTT eAnU eAnU (constSymm_SN ZB) (constSymm_SN ZB)

private theorem preHomCC_preGammaMap {P Q : GradedPermCat (Over ZB)}
    (C : ObjectProperty (SimplexCategoryᵒᵖ ⥤ Over ZB))
    (hDP : ∀ {n : ℕ} (J : Fin n → ℕ), C (diagN P J)) (hDQ : ∀ {n : ℕ} (J : Fin n → ℕ), C (diagN Q J))
    (F : GradedPermCat.Hom P Q) {E E' : C.FullSubcategory ⥤ SSet.{1}} (α : E ⟶ E') :
    preHomCC C hDP hDQ F E ≫ FullDomain.preGammaMap Q C hDQ α =
      FullDomain.preGammaMap P C hDP α ≫ preHomCC C hDP hDQ F E' :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun s => ConcreteCategory.hom_ext _ _ fun r => by
    obtain ⟨a, x⟩ := r
    exact congrArg (Sigma.mk a) (congrFun (congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ s) : _ → _))
      (α.naturality (homFCC C hDP hDQ F (vecI a)))) x)))

theorem psiAnU_pre :
    preHomCC CT hDG hDG (psiSNHom k hk) (E0an ⋙ idU) ≫
        FullDomain.preGammaMap PZ CT hDT (Functor.whiskerLeft E0an (unitU p)) =
      FullDomain.preGammaMap PZ CT hDT (Functor.whiskerLeft E0an (unitU p)) ≫
        preHomCC CT hDG hDG (psiSNHom k hk) (E0an ⋙ compU p) :=
  preHomCC_preGammaMap CT hDG hDG (psiSNHom k hk) (Functor.whiskerLeft E0an (unitU p))

/-- **The completion unit is Adams-equivariant in universe `1`**: `ψ^k_an ≫ η = η ≫ ψ̂^k_an`. -/
theorem psiAnU_unit : psiAnRigSU k hk ≫ unitAnU p = unitAnU p ≫ psiAnRigSCU p k hk :=
  RigSHom.ext (GradedHom.ext (ObjectProperty.hom_ext _
    ((EtGamma.normMap_comp _ _ _ _ _).symm.trans ((congrArg (EtGamma.normMap _ _) (psiAnU_pre p k hk)).trans
      (EtGamma.normMap_comp _ _ _ _ _)))))

end StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
