module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.StableDegree.SmashProduct
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ArithmeticFractureSquare
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]
private abbrev Y := smallPointed X
private abbrev A (n : ℕ) := PtTop.sing (commonRealPointed X n)

private theorem singLabel_one :
    PtTop.singMap (nativeConstantLabelAtPoint X (n := 0) 1) = 𝟙 (A X 0) := by
  have h : nativeConstantLabelAtPoint X (n := 0) 1 = 𝟙 _ := by
    apply PtTop.hom_ext
    apply ContinuousMap.ext
    intro x
    exact (smallPowerTensorHomeo X 0).apply_symm_apply x
  rw [h]
  exact PtTop.singFunctor.map_id _

open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.PLocalPicardGroup.InvertibleSpectra

private abbrev V (n : ℕ) := asCofSpectrum (A X n)
private abbrev product (m : ℕ) : V X m ⊗ V X 0 ⟶ V X (m+1) := nativePositiveSuspendedTensorChart X m 0

theorem nativePositiveSuspendedLabel_tensorOne (m : ℕ) (g : SM X (m+1)) :
    product X m ≫ nativePositiveSuspendedLabel X (selfEqTensorOneHom X (m+1) g) =
      nativePositiveSuspendedLabel X g ▷ V X 0 ≫ product X m := by
  have hi : nativePositiveSuspendedLabel X (n := 0) 1 = 𝟙 _ := by
    unfold nativePositiveSuspendedLabel
    rw [singLabel_one]
    exact (StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed ⋙ symmetricSuspension).map_id _
  have he : nativePositiveSuspendedLabel X g ⊗ₘ nativePositiveSuspendedLabel X (n := 0) 1 = nativePositiveSuspendedLabel X g ▷ V X 0 := by rw [hi, tensorHom_id]
  rw [← he]
  exact (nativePositiveSuspendedLabel_appendOne_square X g).symm

variable (p : ℕ)
def nativePositiveSuspendedProductIso (m : ℕ) :
    obP p (V X m) ⊗ obP p (V X 0) ≅ obP p (V X (m+1)) := by
  haveI : IsIso ((obPF p).map (product X m)) := nativePositiveSuspendedTensorChart_isIso X p m 0
  exact Functor.Monoidal.μIso (obPF p) _ _ ≪≫ asIso ((obPF p).map (product X m))

theorem nativePositiveSuspendedProductIso_natural (m : ℕ) (g : SM X (m+1)) :
    (nativePositiveSuspendedProductIso X p m).hom ≫
        (obPF p).map (nativePositiveSuspendedLabel X (selfEqTensorOneHom X (m+1) g)) =
      (obPF p).map (nativePositiveSuspendedLabel X g) ▷ obP p (V X 0) ≫
        (nativePositiveSuspendedProductIso X p m).hom := by
  change (Functor.LaxMonoidal.μ (obPF p) _ _ ≫ (obPF p).map (product X m)) ≫ _ = _ ≫ Functor.LaxMonoidal.μ (obPF p) _ _ ≫ (obPF p).map (product X m)
  rw [Category.assoc, ← Functor.map_comp, nativePositiveSuspendedLabel_tensorOne, Functor.map_comp,
    ← Functor.LaxMonoidal.μ_natural_left_assoc]

end StableAdams.EvenPicardSpectrum.MayRectification
