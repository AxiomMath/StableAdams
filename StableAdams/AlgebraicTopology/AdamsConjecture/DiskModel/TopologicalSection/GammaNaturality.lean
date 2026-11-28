module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.ActionCategoryPointedMaps
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.KificationNaturality
public import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.EtaleHomotopyType AnalyticMiddle StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
  StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset

/-!
# The rigid realization identification of `(𝒟, GL)` is natural for pointed May (Γ) maps

At an arbitrary grading `J : Fin m → ℕ` and support `U`:

* `actJ`, `legJ`: the rigid May action `|O_J|_{up U} ⋊ GL_J(ℂ)` and the rigid realization leg
  `Qk(anSO(rigN(J, U))) ≃ₜ Q N(actJ J U)`;
* `fdJ`: the realized pointed May functor `realFdS` for a pointed map `d`, and `fdφ`: the realized rigid
  pointed May map `fdRigCoord` of the analytic rigid nerves;
* **`legJ_fd`**: the leg intertwines them (`rigidRealLeg_fd`);
* **`isoJ_fd_sq`**: hence the `Sing`-level identification `Sing |rigN(J, U)^{an}| ≅ Sing Q N(actJ J U)` intertwines
  `Sing |fdφ|` with `Sing Q N(realFdS)` (`kifyIso_square`).

This is the Γ-structural counterpart of the retraction squares, for the singleton projections `d_s` of
clauses (2), (3).
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

/-- The rigid May action of `(𝒟, GL)` at an arbitrary grading `J` and support `U`. -/
abbrev actJ {n : ℕ} (J : Fin n → ℕ) (U : Finset (Fin n)) :=
  realActS dglBlock dglGroupConds J (fun _ _ => realizedDGL_vui _) realizedDGL_pointedLabels (up U)
    (whY_realizedDGL n _) (whM_realizedDGL n _)

/-- The rigid realization leg at an arbitrary grading and support. -/
def legJ {n : ℕ} (J : Fin n → ℕ) (U : Finset (Fin n)) :
    StableAdams.SimplicialSpaceRealization.Qk (anSO (rigN fixedDGL J U)) ≃ₜ StableAdams.SimplicialSpaceRealization.Q (actJ J U).actionCat.internalNerve :=
  rigidRealLeg dglBlock dglGroupConds J (basepointFixed_DGL SpecC) U (fun _ _ => realizedDGL_vui _)
    realizedDGL_pointedLabels (whY_realizedDGL n _) (whM_realizedDGL n _)
    (isClosedHEP_one_MJ dglBlock dglGroupConds J euclid_DGL)

/-- The realized pointed May functor of `(𝒟, GL)` for `d`. -/
def fdJ {n m : ℕ} (J : Fin m → ℕ) (d : PtMap m n) (U : Finset (Fin m)) :
    ContArrowFunctor (actJ J U).actionCat (actJ (imgGrading J d) (dI J d U)).actionCat :=
  realFdS dglBlock dglGroupConds J d (fun _ _ => realizedDGL_vui _) (fun _ _ => realizedDGL_vui _)
    realizedDGL_pointedLabels (whY_realizedDGL m _) (whM_realizedDGL m _) (whY_realizedDGL n _)
    (whM_realizedDGL n _) U

/-- The realized rigid pointed May map of the analytic rigid nerves. -/
def fdφ {n m : ℕ} (J : Fin m → ℕ) (d : PtMap m n) (U : Finset (Fin m)) :
    anSO (rigN fixedDGL J U) ⟶ anSO (rigN fixedDGL (imgGrading J d) (dI J d U)) :=
  Functor.whiskerRight (fdRigCoord fixedDGL (basepointFixed_DGL SpecC) J d U).diagHom ptFunctor

/-- **The leg is natural for pointed May maps** (`rigidRealLeg_fd`). -/
theorem legJ_fd {n m : ℕ} (J : Fin m → ℕ) (d : PtMap m n) (U : Finset (Fin m))
    (x : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigN fixedDGL J U))) :
    legJ (imgGrading J d) (dI J d U) (StableAdams.SimplicialSpaceRealization.kmap (fdφ J d U) x) =
      StableAdams.SimplicialSpaceRealization.map (fdJ J d U).nerveMap (legJ J U x) :=
  rigidRealLeg_fd dglBlock dglGroupConds J d (fun _ _ => realizedDGL_vui _) (fun _ _ => realizedDGL_vui _)
    realizedDGL_pointedLabels (whY_realizedDGL m _) (whM_realizedDGL m _) (whY_realizedDGL n _)
    (whM_realizedDGL n _) (basepointFixed_DGL SpecC) (isClosedHEP_one_MJ dglBlock dglGroupConds J euclid_DGL)
    (isClosedHEP_one_MJ dglBlock dglGroupConds _ euclid_DGL) U x

/-- **The rigid realization identification is natural for pointed May maps**, on singular complexes:
`Sing |fdφ| ≫ iso_{dI} = iso_I ≫ Sing Q N(realFdS)`. -/
theorem isoJ_fd_sq {n m : ℕ} (J : Fin m → ℕ) (d : PtMap m n) (U : Finset (Fin m)) :
    type_of% (kifyIso_square (fdφ J d U) (legJ J U) (legJ (imgGrading J d) (dI J d U))
      (StableAdams.SimplicialSpaceRealization.map (fdJ J d U).nerveMap) (legJ_fd J d U)) :=
  kifyIso_square (fdφ J d U) (legJ J U) (legJ (imgGrading J d) (dI J d U))
    (StableAdams.SimplicialSpaceRealization.map (fdJ J d U).nerveMap) (legJ_fd J d U)

end StableAdams.ArithmeticFractureSquare.ModP.Et
