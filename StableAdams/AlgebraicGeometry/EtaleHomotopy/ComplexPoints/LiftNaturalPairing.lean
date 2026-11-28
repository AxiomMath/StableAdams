module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.LiftIdentities
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.NaturalPairing
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import StableAdams.AlgebraicTopology.Completion.Product.Pairing
import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.BetaDiscrete
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The lift `η̃` for a natural pairing, and the literal Bousfield–Kan completion

The construction of the lift `η̃` and its two identities uses only the binary pairing of the
coefficient functor and its naturality. Here it is stated for a `NaturalPairing C` (no unit or
coherence), against `η = StableAdams.ComplexPointsEtaleComparison.etaH Ω C P`:

* `etaTildeP C P`, with `etaTildeP_alphaTilde : η̃ ≫ α̃ = etaH ℂ C P` and, given
  `SndCompatibleP C P` (the pairing followed by `C(snd)` is `snd`),
  `etaTildeP_betaTilde : η̃ ≫ β̃ = ptsToSingC ≫ pointProj`.

For `C = completionFunctor₀ p`, the pairing `completionPairing₀` is a natural pairing
(`completionNaturalPairing₀`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory
open MonoidalClosed

namespace StableAdams.EtaleHomotopyType

namespace EtaLift

open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover HoLim StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ComplexPointsEtaleComparison

variable (Xo : SimplicialObject (Over SpecC)) (C : SSet.{0} ⥤ SSet.{0}) (P : NaturalPairing C)

/-- The pairing `ét_C(Spec ℂ) ⊗ C(Q) ⟶ ét_C(Q_ℂ)` for a natural pairing. -/
def pairDiscP (Q : SSet.{0}) : etC ℂ C (constSpec ℂ) ⊗ SSet.uliftFunctor.{1, 0}.obj (C.obj Q) ⟶
    etC ℂ C (discOver Q ⋙ Over.forget SpecC) :=
  ((etSpecIso C).hom ▷ _) ≫ (uliftTensorIso _ _).hom ≫
    SSet.uliftFunctor.map (P.μ _ _) ≫ (etDiscreteIso C _).inv

/-- The pairing into the singular Čech type. -/
def pairSetP : etC ℂ C (constSpec ℂ) ⊗ SSet.uliftFunctor.{1, 0}.obj (C.obj (pts Xo)) ⟶ setC ℂ C Xo :=
  pairDiscP C P (pts Xo) ≫ (alphaDiscIso (pts Xo) C).inv ≫ setMap (tautOver Xo) C

/-- **The lift `η̃` for a natural pairing.** -/
def etaTildeP : SSet.uliftFunctor.{1, 0}.obj (C.obj (pts Xo)) ⟶
    (ihom (etC ℂ C (constSpec ℂ))).obj (setC ℂ C Xo) :=
  curry (pairSetP Xo C P)

theorem pairSetP_alphaC :
    pairSetP Xo C P ≫ alphaC ℂ C Xo = StableAdams.ComplexPointsEtaleComparison.etaPair ℂ C P (Xo ⋙ Over.forget SpecC) (piX Xo) := by
  have h1 : (alphaDiscIso (pts Xo) C).inv ≫ setMap (tautOver Xo) C ≫ alphaC ℂ C Xo =
      etMap C (fgt (tautOver Xo)) := by
    rw [setMap_alphaC, ← alphaDiscIso_hom, Iso.inv_hom_id_assoc]
  unfold pairSetP
  erw [Category.assoc, Category.assoc, h1]
  simp only [StableAdams.ComplexPointsEtaleComparison.etaPair, Category.assoc]
  rfl

/-- **`α̃ ∘ η̃ = η`** for a natural pairing. -/
theorem etaTildeP_alphaTilde :
    etaTildeP Xo C P ≫ alphaTilde Xo C = StableAdams.ComplexPointsEtaleComparison.etaH ℂ C P (Xo ⋙ Over.forget SpecC) (piX Xo) := by
  rw [etaTildeP, alphaTilde, ← curry_natural_right, pairSetP_alphaC]
  rfl

/-- The `β` premise for a natural pairing. -/
def SndCompatibleP : Prop :=
  ∀ A B : SSet.{0}, P.μ A B ≫ C.map (SemiCartesianMonoidalCategory.snd A B) =
    SemiCartesianMonoidalCategory.snd _ _

set_option maxHeartbeats 1000000 in
/-- **The `β` identity, uncurried**, for a natural pairing. -/
theorem pairSetP_betaC [∀ n, IsLocallyNoetherian ((Xo ⋙ Over.forget SpecC).obj (op n))]
    (hC : SndCompatibleP C P) :
    pairSetP Xo C P ≫ betaC ℂ C Xo = SemiCartesianMonoidalCategory.snd _ _ ≫ ptsToSingC Xo C := by
  have hD := alphaDiscIso_inv_betaRaw (pts Xo) C
  have hR := constD_singTargetMap Xo C
  have key : (alphaDiscIso (pts Xo) C).inv ≫ setMap (tautOver Xo) C ≫ betaRaw (Ω := ℂ) C Xo =
      (etDiscIso (pts Xo) C).hom ≫ SSet.uliftFunctor.map (C.map (SemiCartesianMonoidalCategory.snd _ _)) ≫
        SSet.uliftFunctor.map (C.map (constSingular.app Xo)) ≫ constTarget (Ω := ℂ) C Xo := by
    rw [setMap_betaRaw, ← Category.assoc, hD]
    simp only [Category.assoc, C.map_comp, Functor.map_comp]
    erw [hR]
    rfl
  have hP : ∀ {Z} (h : _ ⟶ Z), pairDiscP C P (pts Xo) ≫ (etDiscIso (pts Xo) C).hom ≫ h =
      ((etSpecIso (k := ℂ) (Ω := ℂ) C).hom ▷ _) ≫ (uliftTensorIso _ _).hom ≫
        SSet.uliftFunctor.map (P.μ _ _) ≫ h := fun h => by
    have e := (etDiscreteIso (k := ℂ) (Ω := ℂ) C (pts Xo)).inv_hom_id_assoc h
    unfold pairDiscP etDiscIso
    simp only [Category.assoc]
    congr 2
    exact (Category.assoc _ _ _).trans (congrArg _ e)
  have hS : ∀ {Z} (h : _ ⟶ Z), ((etSpecIso (k := ℂ) (Ω := ℂ) C).hom ▷ _) ≫ (uliftTensorIso _ _).hom ≫
      SSet.uliftFunctor.map (P.μ _ _) ≫
        SSet.uliftFunctor.map (C.map (SemiCartesianMonoidalCategory.snd (egal ℂ ℂ) (pts Xo))) ≫ h =
        SemiCartesianMonoidalCategory.snd _ (SSet.uliftFunctor.{1, 0}.obj (C.obj (pts Xo))) ≫ h :=
    fun h => by
      rw [← Functor.map_comp_assoc, hC]
      rfl
  have hRaw : pairSetP Xo C P ≫ betaRaw (Ω := ℂ) C Xo = SemiCartesianMonoidalCategory.snd _ _ ≫
      SSet.uliftFunctor.map (C.map (constSingular.app Xo)) ≫ constTarget (Ω := ℂ) C Xo := by
    have e1 : pairSetP Xo C P ≫ betaRaw (Ω := ℂ) C Xo = pairDiscP C P (pts Xo) ≫
        ((alphaDiscIso (pts Xo) C).inv ≫ setMap (tautOver Xo) C ≫ betaRaw (Ω := ℂ) C Xo) := by
      unfold pairSetP
      exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
    rw [e1, key, hP, hS]
    rfl
  unfold ptsToSingC
  rw [betaC_eq]
  erw [reassoc_of% hRaw]
  rfl

/-- **`β̃ ∘ η̃`** for a natural pairing. -/
theorem etaTildeP_betaTilde [∀ n, IsLocallyNoetherian ((Xo ⋙ Over.forget SpecC).obj (op n))]
    (hC : SndCompatibleP C P) :
    etaTildeP Xo C P ≫ betaTilde Xo C = ptsToSingC Xo C ≫ pointProj C (singTargetC ℂ C Xo) := by
  rw [etaTildeP, betaTilde, pointProj, ← curry_natural_right, ← curry_natural_left,
    pairSetP_betaC Xo C P hC, CartesianMonoidalCategory.whiskerLeft_snd]

/-! ### The literal Bousfield–Kan completion -/

section completion

open StableAdams.ArithmeticFractureSquare.Totalization

variable (p : ℕ) [Fact p.Prime]

/-- The pairing of the literal completion, as a natural pairing. -/
def completionNaturalPairing₀ : NaturalPairing (completionFunctor₀ p) where
  μ := completionPairing₀ p
  naturality f g := (completionPairing₀_natural p f g).symm

end completion

end EtaLift

end StableAdams.EtaleHomotopyType
