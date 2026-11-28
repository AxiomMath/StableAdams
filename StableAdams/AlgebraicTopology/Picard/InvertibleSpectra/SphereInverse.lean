module

public import StableAdams.AlgebraicTopology.Picard.InvertibleSpectra.SphereTensor
public import StableAdams.AlgebraicTopology.Picard.InvertibleSpectra.SphereRecognition
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sphere shifts in the `p`-local Picard groupoid: inverses, suspension and degree

In the monoidal `p`-local homotopy category `HP p`, `[E] = cofReplP p E`:

* **`sphInvP`**: `[sph d] ⊗ [sph (-d)] ≅ 𝟙`, so every sphere is invertible (`sphMulP`, `unitHP`);
* `Ls1`: the suspension object `L` of `H` is `[sph 1]` (sphere family `θh`, `qsphIso`);
* **`suspHP`**: the actual internal suspension of a cofibrant spectrum satisfies `[ΣA] ≅ [sph 1] ⊗ [A]`
  (`suspH`), and **`suspUnitHP`**: `[Σ 𝟙] ≅ [sph 1]` — the sphere suspension corresponds to `1`;
* **`susp_shift`**: if `[A] ≅ [sph d]` then `[ΣA] ≅ [sph (d+1)]`;
* **`inverse_sphere`**, **`invertible_classification_left`**: for `[X] ⊗ [Y] ≅ 𝟙`, the homology line of `X` alone
  gives `[X] ≅ [sph d]` and `[Y] ≅ [sph (-d)]`, both degrees unique;
* **`sph_shift_injective`**: `d ↦ [sph d]` is injective on isomorphism classes.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra
open scoped ZeroObject

set_option backward.isDefEq.respectTransparency false

set_option linter.style.haveILetI false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.PLocalPicardGroup.InvertibleSpectra

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.MonoidalStableHomotopyCategory
open StableAdams.IntervalObjectMappingCone StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.CWedge StableAdams.ConnectiveComplexKTheory.ModStab

variable (p : ℕ)

/-- Reindexing of spheres along an equality of degrees. -/
def sphCast {d e : ℤ} (h : d = e) : (cofReplP p).obj (sph d) ≅ (cofReplP p).obj (sph e) :=
  eqToIso (congrArg (fun k => (cofReplP p).obj (sph k)) h)

/-- **Spheres are invertible**: `[sph d] ⊗ [sph (-d)] ≅ 𝟙` in `HP p`. -/
def sphInvP (d : ℤ) : (cofReplP p).obj (sph d) ⊗ (cofReplP p).obj (sph (-d)) ≅ 𝟙_ (HP p) :=
  sphMulP p d (-d) ≪≫ sphCast p (by omega) ≪≫ (unitHP p).symm

/-- The suspension object `L` of `H` is `[sph 1]`. -/
def Ls1 : hoD.L ≅ ob (Hom.Kq (sph 1)) :=
  (ρ_ hoD.L).symm ≪≫ (hoD.θh 0 1 (by norm_num)).symm ≪≫ (qsphIso 1).symm

/-- **The actual suspension is tensoring with `[sph 1]`**: `[ΣA] ≅ [sph 1] ⊗ [A]` in `HP p`. -/
def suspHP (A : CofSp) : obP p (SA A) ≅ (cofReplP p).obj (sph 1) ⊗ obP p A :=
  isoHP p (suspH A ≪≫ whiskerRightIso Ls1 (ob A) ≪≫ μI (Hom.Kq (sph 1)) A) ≪≫
    (Functor.Monoidal.μIso (obPF p) (Hom.Kq (sph 1)) A).symm

/-- **The sphere suspension corresponds to `1`**: `[Σ 𝟙] ≅ [sph 1]` in `HP p`. -/
def suspUnitHP : obP p (SA (𝟙_ CofSp)) ≅ (cofReplP p).obj (sph 1) :=
  suspHP p (𝟙_ CofSp) ≪≫ whiskerLeftIso _ (εP p).symm ≪≫ ρ_ _

/-- **Suspension raises the sphere degree by one.** -/
theorem susp_shift (A : CofSp) {d : ℤ} (e : obP p A ≅ (cofReplP p).obj (sph d)) :
    Nonempty (obP p (SA A) ≅ (cofReplP p).obj (sph (d + 1))) :=
  ⟨suspHP p A ≪≫ whiskerLeftIso _ e ≪≫ sphMulP p 1 d ≪≫ sphCast p (by omega)⟩

variable [Fact p.Prime]

/-- **`d ↦ [sph d]` is injective on isomorphism classes.** -/
theorem sph_shift_injective {d e : ℤ} (h : Nonempty ((cofReplP p).obj (sph d) ≅ (cofReplP p).obj (sph e))) :
    d = e :=
  sphere_degree_unique_HP p h.some

/-- **The inverse is determined by `X`**: if `[X] ⊗ [Y] ≅ 𝟙` and `[X] ≅ [sph d]` then `[Y] ≅ [sph (-d)]`. -/
def inverse_sphere {X Y : SymmetricSpectrum} (e : obP p (QcF.obj X) ⊗ obP p (QcF.obj Y) ≅ 𝟙_ (HP p)) {d : ℤ}
    (eX : (cofReplP p).obj X ≅ (cofReplP p).obj (sph d)) : (cofReplP p).obj Y ≅ (cofReplP p).obj (sph (-d)) :=
  let u : 𝟙_ (HP p) ≅ (cofReplP p).obj (sph (-d)) ⊗ (cofReplP p).obj (sph d) :=
    (unitHP p) ≪≫ sphCast p (by omega) ≪≫ (sphMulP p (-d) d).symm
  (λ_ _).symm ≪≫ whiskerRightIso u _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (whiskerRightIso eX.symm _ ≪≫ e) ≪≫ ρ_ _

/-- **Classification of an invertible `p`-local spectrum and its inverse from the homology line of `X` alone**:
`[X] ≅ [sph d]` and `[Y] ≅ [sph (-d)]`, with both degrees unique. -/
theorem invertible_classification_left {X Y : SymmetricSpectrum}
    (e : obP p (QcF.obj X) ⊗ obP p (QcF.obj Y) ≅ 𝟙_ (HP p)) (d : ℤ)
    (hX0 : ∀ i ≠ d, Subsingleton (Spec.H (Rl p) i X)) (hX : Nonempty (Spec.H (Rl p) d X ≃ₗ[Rl p] Rl p)) :
    Nonempty ((cofReplP p).obj X ≅ (cofReplP p).obj (sph d)) ∧
      Nonempty ((cofReplP p).obj Y ≅ (cofReplP p).obj (sph (-d))) ∧
      (∀ k, Nonempty ((cofReplP p).obj X ≅ (cofReplP p).obj (sph k)) → k = d) ∧
      (∀ k, Nonempty ((cofReplP p).obj Y ≅ (cofReplP p).obj (sph k)) → k = -d) := by
  obtain ⟨eX⟩ := sphere_recognition_HP p X d (invertible_lpi_lower p e).1 hX0 hX
  let eY := inverse_sphere p e eX
  exact ⟨⟨eX⟩, ⟨eY⟩, fun k ⟨f⟩ => (invertible_degree_unique p X eX f).symm,
    fun k ⟨f⟩ => (invertible_degree_unique p Y eY f).symm⟩

end StableAdams.PLocalPicardGroup.InvertibleSpectra
