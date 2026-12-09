module

public import StableAdams.AlgebraicTopology.SingularHomology.Smash.RelativeHomology
public import StableAdams.AlgebraicTopology.SingularHomology.Smash.Product
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.AlgebraicTopology.SingularHomology.HomologyEquiv.Kification
import StableAdams.AlgebraicTopology.SingularHomology.Smash.ProductTopDegree
import TauCeti.Algebra.Category.ModuleCat.AB
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Scalar multiplication on the top homology of a binary smash

In degrees above the homology of both factors, the coordinate wedge has zero
positive homology. The quotient therefore carries the scalar from the product
in the top degree, with a vanishing wedge group also in the preceding degree.
-/

open CategoryTheory Limits MonoidalCategory AlgebraicTopology Topology Set
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh StableAdams.ArithmeticFractureSquare.NDR
open StableAdams.ArithmeticFractureSquare.SmashHomologyInputs TauCeti

noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u

namespace StableAdams.ArithmeticFractureSquare.BinarySmashRelativeHomology

variable {K : Type u} [CommRing K] {A B : PSpace.{u}}
  [UCompactlyGeneratedSpace.{u} A.X] [UCompactlyGeneratedSpace.{u} B.X]
  [T2Space A.X] [T2Space B.X]

/-- The positive homology of the coordinate wedge vanishes when both factors
have zero homology in that degree. -/
theorem isZero_wedgeHomology_succ (hA : IsClosedHEP.{u} ({A.pt} : Set A.X))
    (hB : IsClosedHEP.{u} ({B.pt} : Set B.X)) (R : ModuleCat.{u} K) (k : ℕ)
    (ha : IsZero (H R (TopCat.of A.X) (k + 1)))
    (hb : IsZero (H R (TopCat.of B.X) (k + 1))) :
    IsZero (H R (TopCat.of (Wedge A B)) (k + 1)) := by
  let e := BinaryCoordinateWedge.positiveHomologyIso A B hA hB R k
  refine IsZero.of_iso ?_ e.symm
  rw [IsZero.iff_id_eq_zero]
  apply Sigma.hom_ext
  intro i
  have hi : IsZero (BinaryCoordinateWedge.factorHomology A B R k i) := by
    rcases i with ⟨i⟩
    cases i
    · exact hb
    · exact ha
  exact hi.eq_of_src _ _

/-- The quotient from the product to the smash carries an isomorphism in any
degree where the wedge vanishes in that degree and the preceding positive degree. -/
theorem isIso_homologyMap_quotient_of_top (hA : IsClosedHEP.{u} ({A.pt} : Set A.X))
    (hB : IsClosedHEP.{u} ({B.pt} : Set B.X)) (R : ModuleCat.{u} K) (k : ℕ)
    (ha : IsZero (H R (TopCat.of A.X) (k + 1)))
    (ha' : IsZero (H R (TopCat.of A.X) (k + 2)))
    (hb : IsZero (H R (TopCat.of B.X) (k + 1)))
    (hb' : IsZero (H R (TopCat.of B.X) (k + 2))) :
    IsIso (Hmap R (TopCat.ofHom (quotientMap A B)) (k + 2)) := by
  let P := TopPair.ofSubset (X := TopCat.of (Product A B)) (Wedge A B)
  have h₀ : IsZero ((reducedSingularHomologyFunctor R (k + 1)).obj P.snd) :=
    (isZero_wedgeHomology_succ hA hB R k ha hb).of_iso
      ((reducedSingularHomologySuccIso R k).app P.snd)
  have h₁ : IsZero ((reducedSingularHomologyFunctor R (k + 2)).obj P.snd) :=
    (isZero_wedgeHomology_succ hA hB R (k + 1) ha' hb').of_iso
      ((reducedSingularHomologySuccIso R (k + 1)).app P.snd)
  have hπ : IsIso (P.singularHomologyπ R (k + 2)) := P.isIso_singularHomologyπ R h₁ h₀
  have hquot := positiveHomologyIso_quotient A B hA hB R (k + 1)
  change P.singularHomologyπ R (k + 2) ≫ (positiveHomologyIso A B hA hB R (k + 1)).hom =
    Hmap R (TopCat.ofHom (quotientMap A B)) (k + 2) at hquot
  rw [← hquot]
  exact IsIso.comp_isIso' hπ (positiveHomologyIso A B hA hB R (k + 1)).isIso_hom

/-- Top-degree scalars multiply on the binary topological smash. Both degrees
are at least two so the adjacent wedge groups are above both factor degrees. -/
theorem homologyMap_smash_top_nsmul (f : C(A.X, A.X)) (g : C(B.X, B.X))
    (hf : f A.pt = A.pt) (hg : g B.pt = B.pt)
    (hA : IsClosedHEP.{u} ({A.pt} : Set A.X)) (hB : IsClosedHEP.{u} ({B.pt} : Set B.X))
    [∀ j, Projective (H (𝟙_ (ModuleCat.{u} K)) (TopCat.of A.X) j)]
    [∀ j, Projective (H (𝟙_ (ModuleCat.{u} K)) (TopCat.of B.X) j)]
    (a b c d : ℕ) (h₂a : 2 ≤ a) (h₂b : 2 ≤ b)
    (ha : ∀ j, a < j → IsZero (H (𝟙_ (ModuleCat.{u} K)) (TopCat.of A.X) j))
    (hb : ∀ j, b < j → IsZero (H (𝟙_ (ModuleCat.{u} K)) (TopCat.of B.X) j))
    (hfa : Hmap (𝟙_ (ModuleCat.{u} K)) (TopCat.ofHom f) a = c • 𝟙 _)
    (hgb : Hmap (𝟙_ (ModuleCat.{u} K)) (TopCat.ofHom g) b = d • 𝟙 _) :
    Hmap (𝟙_ (ModuleCat.{u} K)) (TopCat.ofHom (smashMap f g hf hg)) (a + b) =
      (c * d) • 𝟙 _ := by
  let R := 𝟙_ (ModuleCat.{u} K)
  let p := TopCat.ofHom (BinaryCoordinateWedge.productMap f g)
  let s := TopCat.ofHom (smashMap f g hf hg)
  let q := TopCat.ofHom (quotientMap A B)
  let r := TopCat.ofHom f ⊗ₘ TopCat.ofHom g
  let i := StableAdams.SectionedFibrationClassification.SingK.kCounit (TopCat.of (A.X × B.X))
  let F := (singularHomologyFunctor (ModuleCat.{u} K) (a + b)).obj R
  have hi : IsIso (F.map i) :=
    CubeAttachment.isHomologyEquiv_kCounit R (TopCat.of (A.X × B.X)) (a + b)
  have hp : F.map p = (c * d) • 𝟙 _ := by
    have h : p ≫ i = i ≫ r := by rfl
    apply (cancel_mono (F.map i)).mp
    erw [← F.map_comp, h, F.map_comp]
    have hr : F.map r = (c * d) • 𝟙 _ :=
      homologyMap_prod_top_nsmul _ _ a b c d ha hb hfa hgb
    erw [hr]
    simp only [Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.id_comp]
    exact congrArg ((c * d) • ·) (Category.comp_id (F.map i))
  have hq : IsIso (F.map q) := by
    have hd : a + b = (a + b - 2) + 2 := by omega
    change IsIso (Hmap R q (a + b))
    rw [hd]
    exact isIso_homologyMap_quotient_of_top hA hB R (a + b - 2)
      (ha _ (by omega)) (ha _ (by omega)) (hb _ (by omega)) (hb _ (by omega))
  change F.map s = (c * d) • 𝟙 _
  have hsq : p ≫ q = q ≫ s := by rfl
  apply (cancel_epi (F.map q)).mp
  erw [← F.map_comp, ← hsq, F.map_comp, hp]
  simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp]
  exact congrArg ((c * d) • ·) (Category.comp_id (F.map q)).symm

end StableAdams.ArithmeticFractureSquare.BinarySmashRelativeHomology
