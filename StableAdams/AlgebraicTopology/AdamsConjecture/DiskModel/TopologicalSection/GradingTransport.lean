module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.GammaNaturality
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag StableAdams.SectionedFibrationClassification.ContArrowCat.internalNerve TopCat.toSSet StableAdams.SectionedFibrationClassification.ContArrowFunctor.nerveMap StableAdams.AlgebraicPermutativeCategories.realizedData

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.EtaleHomotopyType AnalyticMiddle StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
  StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset

/-!
# The R16 identification at arbitrary gradings: casts and pointed May squares

* `isoK J U`: `Sing |rigN(J, U)^{an}| ≅ Sing Q N(actJ J U)` (the `Sing` form of leg);
* `sing_cast`, **`isoK_cast`**: transport along equalities of gradings and supports;
* **`isoK_inv_fd`**: the inverse identification carries `Sing |fdφ|` to `Sing Q N(realFdS)` (`isoJ_fd_sq`);
* `sq_paste` (generic), `topGLMayIso_eq_isoK`: `topGLMayIso n I S = isoK (vecI I) (nz S)`.
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

/-- The `Sing`-level R16 identification at an arbitrary grading and support. -/
abbrev isoK {n : ℕ} (J : Fin n → ℕ) (U : Finset (Fin n)) :
    TopCat.toSSet.obj (TopCat.of (StableAdams.SimplicialSpaceRealization.Q (anSO (rigN fixedDGL J U)))) ≅
      TopCat.toSSet.obj (TopCat.of (StableAdams.SimplicialSpaceRealization.Q (actJ J U).actionCat.internalNerve)) :=
  (singKifyIso (TopCat.of (StableAdams.SimplicialSpaceRealization.Q (anSO (rigN fixedDGL J U))))).symm ≪≫
    TopCat.toSSet.mapIso (TopCat.isoOfHomeo (X := TopCat.of (StableAdams.SimplicialSpaceRealization.Qk (anSO (rigN fixedDGL J U))))
      (Y := TopCat.of (StableAdams.SimplicialSpaceRealization.Q (actJ J U).actionCat.internalNerve)) (legJ J U))

/-- `Sing` of the realization of an equality cast. -/
theorem sing_cast {A B : SimplexCategoryᵒᵖ ⥤ Over SpecC} (h : A = B) :
    TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map (Functor.whiskerRight (eqToHom h) ptFunctor))) =
      eqToHom (by rw [h]) := by
  subst h
  rw [eqToHom_refl, Functor.whiskerRight_id', StableAdams.SimplicialSpaceRealization.map_id, eqToHom_refl]
  exact TopCat.toSSet.map_id _

/-- **Transport of the identification along equalities of gradings and supports.** -/
theorem isoK_cast {n : ℕ} {J J' : Fin n → ℕ} {U U' : Finset (Fin n)} (hJ : J = J') (hU : U = U') :
    (isoK J U).inv ≫ TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map
        (Functor.whiskerRight (eqToHom (by rw [hJ, hU] : rigN fixedDGL J U = rigN fixedDGL J' U')) ptFunctor))) =
      eqToHom (by rw [hJ, hU]) ≫ (isoK J' U').inv := by
  subst hJ hU
  refine (congrArg (fun k => (isoK J U).inv ≫ k) (sing_cast rfl)).trans ?_
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- **The inverse identification intertwines the pointed May maps.** -/
theorem isoK_inv_fd {n m : ℕ} (J : Fin m → ℕ) (d : PtMap m n) (U : Finset (Fin m)) :
    (isoK J U).inv ≫ TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map (fdφ J d U))) =
      TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map (fdJ J d U).nerveMap)) ≫
        (isoK (imgGrading J d) (dI J d U)).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact isoJ_fd_sq J d U

/-- Pasting two commuting squares (generic). -/
theorem sq_paste {𝒞 : Type*} [Category 𝒞] {X₁ X₂ X₃ Y₁ Y₂ Y₃ : 𝒞} {i₁ : X₁ ⟶ Y₁} {a : Y₁ ⟶ Y₂} {b : Y₂ ⟶ Y₃}
    {c : X₁ ⟶ X₂} {e : X₂ ⟶ X₃} {i₂ : X₂ ⟶ Y₂} {i₃ : X₃ ⟶ Y₃} (h₁ : i₁ ≫ a = c ≫ i₂) (h₂ : i₂ ≫ b = e ≫ i₃) :
    i₁ ≫ a ≫ b = c ≫ e ≫ i₃ := by
  rw [← Category.assoc, h₁, Category.assoc, h₂]

theorem topGLMayIso_eq_isoK {n : ℕ} (I : Vec n) (S : RS n) : topGLMayIso n I S = isoK (vecI I) (nz S.carrier) :=
  rfl

end StableAdams.ArithmeticFractureSquare.ModP.Et
