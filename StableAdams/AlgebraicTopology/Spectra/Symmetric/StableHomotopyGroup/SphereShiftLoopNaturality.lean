module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableHomotopyGroup.SphereShiftLoop
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the derived sphere-shift identification

* **`sphMapIso_natural`**: `Map_*(Sᵐ, X) ≅ Ωsᵐ X` is natural in `X`.
* **`derivedSphereEquiv_natural`**: `π₀ Map(F_nSᵐ, Z) ≃ π₀ Ωₛᵐ (U Z)_n` is natural in `Z`: it carries
  `π₀ Map(F_nSᵐ, g)` to `π₀ Ωₛᵐ (U g)_n`; **`derivedSphereSingEquiv_natural`**: on level-Kan spectra the
  identification with `π₀ Sing Ωᵐ |(U Z)_n|` is natural (`chi_natural`).
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open IhomComp

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

/-- Pasting two naturality squares (generic). -/
lemma paste2 {C : Type*} [Category C] {A B A' B' D D' : C} {u : A ⟶ A'} {e : A ⟶ B} {e' : A' ⟶ B'}
    {v : B ⟶ B'} {f : B ⟶ D} {f' : B' ⟶ D'} {w : D ⟶ D'} (h1 : u ≫ e' = e ≫ v)
    (h2 : v ≫ f' = f ≫ w) : u ≫ (e' ≫ f') = (e ≫ f) ≫ w := by
  rw [← Category.assoc, h1, Category.assoc, h2, Category.assoc]

/-- **`sphMapIso` is natural.** -/
theorem sphMapIso_natural : ∀ (m : ℕ) {X X' : PointedSSet.{0}} (g : X ⟶ X'),
    (ihom (sphK m (𝟙_ PointedSSet.{0}))).map g ≫ (sphMapIso m X').hom =
      (sphMapIso m X).hom ≫ (pLoopF m).map g
  | 0, _, _, g => unitHomIso_natural g
  | m + 1, X, X', g =>
      paste2 (inv_square (asIso (phi PointedSSet.circle (sphK m (𝟙_ PointedSSet.{0})) X))
        (asIso (phi PointedSSet.circle (sphK m (𝟙_ PointedSSet.{0})) X'))
        (phi_natural_right PointedSSet.circle (sphK m (𝟙_ PointedSSet.{0})) g))
        (sphMapIso_natural m (Ωs.map g))

/-- Underlying squares of pointed squares (generic). -/
lemma right_square {T : Type*} [Category T] {X₀ : T} {A B A' B' : Under X₀} {u : A ⟶ A'} {e : A ⟶ B}
    {e' : A' ⟶ B'} {v : B ⟶ B'} (h : u ≫ e' = e ≫ v) : u.right ≫ e'.right = e.right ≫ v.right := by
  rw [← Under.comp_right, h, Under.comp_right]

/-- `π₀` of a commutative square (generic). -/
lemma mapπ₀_square {A B A' B' : SSet.{0}} {u : A ⟶ A'} {e : A ⟶ B} {e' : A' ⟶ B'} {v : B ⟶ B'}
    (h : u ≫ e' = e ≫ v) (x : SSet.π₀ A) :
    SSet.mapπ₀ e' (SSet.mapπ₀ u x) = SSet.mapπ₀ v (SSet.mapπ₀ e x) := by
  rw [← SSet.mapπ₀_comp_apply, h, SSet.mapπ₀_comp_apply]

open StableAdams.ConnectiveComplexKTheory.SymStab.Qs in
/-- **Naturality of `derivedSphereEquiv`.** -/
theorem derivedSphereEquiv_natural (n m : ℕ) {Z Z' : SymmetricSpectrum} (g : Z ⟶ Z')
    (x : SSet.π₀ ((MapG.obj (Opposite.op ((freeSpectrum n).obj (sphK m (𝟙_ PointedSSet.{0}))))).obj Z).right) :
    derivedSphereEquiv n m Z' (SSet.mapπ₀
      ((MapG.obj (Opposite.op ((freeSpectrum n).obj (sphK m (𝟙_ PointedSSet.{0}))))).map g).right x) =
      SSet.mapπ₀ (StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.map (inLoopMap m ((forgetSeq.map g).f n)))
        (derivedSphereEquiv n m Z x) := by
  have s1 := derivedShiftEquiv_natural n (sphK m (𝟙_ PointedSSet.{0})) g x
  have s2 := mapπ₀_square (right_square (sphMapIso_natural m ((evSpectrum n).map g)))
    (derivedShiftEquiv n _ Z x)
  have s3 := mapπ₀_square (map_square StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet (Th_natural m ((evSpectrum n).map g)))
    (SSet.mapπ₀ (sphMapIso m ((evSpectrum n).obj Z)).hom.right (derivedShiftEquiv n _ Z x))
  change SSet.mapπ₀ _ (SSet.mapπ₀ _ (derivedShiftEquiv n _ Z' _)) = _
  rw [s1]
  exact (congrArg (SSet.mapπ₀ _) s2).trans s3

open StableAdams.ConnectiveComplexKTheory.SymStab.Qs in
/-- **Naturality of `derivedSphereSingEquiv`** (`chi_natural`). -/
theorem derivedSphereSingEquiv_natural (n m : ℕ) {Z Z' : SymmetricSpectrum} (hZ : IsLevelKan Z)
    (hZ' : IsLevelKan Z') (g : Z ⟶ Z')
    (x : SSet.π₀ ((MapG.obj (Opposite.op ((freeSpectrum n).obj (sphK m (𝟙_ PointedSSet.{0}))))).obj Z).right) :
    derivedSphereSingEquiv n m hZ' (SSet.mapπ₀
      ((MapG.obj (Opposite.op ((freeSpectrum n).obj (sphK m (𝟙_ PointedSSet.{0}))))).map g).right x) =
      SSet.mapπ₀ (StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.map (StableAdams.GammaSpaceHomotopyTheory.PtTop.singMap
        ((StableAdams.GammaSpaceHomotopyTheory.PtTop.iterLoopFunctor m).map (StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.rmap ((forgetSeq.map g).f n)))))
        (derivedSphereSingEquiv n m hZ x) := by
  change SSet.mapπ₀ _ (derivedSphereEquiv n m Z' _) = _
  rw [derivedSphereEquiv_natural]
  exact mapπ₀_square (map_square StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet (chi_natural m ((forgetSeq.map g).f n))) _

end

end StableAdams.ConnectiveComplexKTheory.SymStab
