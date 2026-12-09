module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.RigidNerve
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The structural maps of the integral and `ℂ`-form `(S, N)` nerves are compatible with base change

The relation `BCom f' f` (a map `f'` of `ℂ`-form nerves and a map `f` of integral nerves commute with
the base-change maps `diagBC (bcSN πZ)`) holds for all four kinds of structural maps of the normalized
Γ-construction:

* the May pieces `gammaPiece f a` (`diagBC_fd` together with a transport, `bCom_piece`);
* the rigid insertions and retractions (`diagBC_ins`, `diagBC_retr`);
* the rigid May lifts `fdRigCoord … ≫ eqToHom` (`bCom_fdRig`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

attribute [local irreducible] bisimplicialDiag

/-! ### Compatible maps -/

lemma bCom_eqToHom {m : ℕ} {J J' : Fin m → ℕ} {S S' : Finset (Fin m)} (h1 : J = J') (h2 : S = S')
    (hA : rigN fixedSN J S = rigN fixedSN J' S') (hB : rigN PZ J S = rigN PZ J' S') :
    BCom (eqToHom hA) (eqToHom hB) := by
  subst h1 h2
  intro s
  rw [eqToHom_refl, eqToHom_refl, NatTrans.id_app, NatTrans.id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id]

lemma bCom_fd {m n : ℕ} (I : Fin m → ℕ) (d : PtMap m n) :
    BCom (S := Finset.univ) (R := Finset.univ) (fdSimpCoord fixedSN I d).diagHom (fdSimpCoord PZ I d).diagHom :=
  fun s => diagBC_fd (bcSN πZ) I d s

lemma bCom_ins {n : ℕ} (J : Fin n → ℕ) (R S : Finset (Fin n)) :
    BCom (insSimpCoord fixedSN J (basepointFixed_SN specC) R S).diagHom
      (insSimpCoord PZ J (basepointFixed_SN ZB) R S).diagHom :=
  fun s => diagBC_ins (bcSN πZ) J (basepointFixed_SN specC) (basepointFixed_SN ZB) R S s

lemma bCom_retr {n : ℕ} (J : Fin n → ℕ) {R S : Finset (Fin n)} (h : R ⊆ S) :
    BCom (retrSimpCoord fixedSN J h).diagHom (retrSimpCoord PZ J h).diagHom :=
  fun s => diagBC_retr (bcSN πZ) J h s

/-- **The May pieces are compatible.** -/
lemma bCom_piece {X Y : FinPt} (f : X ⟶ Y) (a : MonoidGamma.Vec ℕ X) :
    BCom (S := Finset.univ) (R := Finset.univ) (gammaPiece fixedSN f a) (gammaPiece PZ f a) :=
  BCom.comp (bCom_fd _ _) (bCom_eqToHom (vecI_push f a) rfl _ _)

/-- The coordinate rigid May lifts are compatible. -/
lemma bCom_fdRigCoord {m n : ℕ} (I : Fin m → ℕ) (d : PtMap m n) (U : Finset (Fin m)) :
    BCom (fdRigCoord fixedSN (basepointFixed_SN specC) I d U).diagHom
      (fdRigCoord PZ (basepointFixed_SN ZB) I d U).diagHom := by
  have a := bCom_ins I U Finset.univ
  have b := bCom_fd I d
  have c := bCom_retr (imgGrading I d) (Finset.subset_univ (dI I d U))
  have e1 : (fdRigCoord fixedSN (basepointFixed_SN specC) I d U).diagHom =
      (insSimpCoord fixedSN I (basepointFixed_SN specC) U Finset.univ).diagHom ≫ (fdSimpCoord fixedSN I d).diagHom ≫
        (retrSimpCoord fixedSN (imgGrading I d) (Finset.subset_univ (dI I d U))).diagHom :=
    (SimplicialCoordFunctor.diagHom_comp _ _).trans
      (congrArg (_ ≫ ·) (SimplicialCoordFunctor.diagHom_comp _ _))
  have e2 : (fdRigCoord PZ (basepointFixed_SN ZB) I d U).diagHom =
      (insSimpCoord PZ I (basepointFixed_SN ZB) U Finset.univ).diagHom ≫ (fdSimpCoord PZ I d).diagHom ≫
        (retrSimpCoord PZ (imgGrading I d) (Finset.subset_univ (dI I d U))).diagHom :=
    (SimplicialCoordFunctor.diagHom_comp _ _).trans
      (congrArg (_ ≫ ·) (SimplicialCoordFunctor.diagHom_comp _ _))
  exact (congrArg₂ BCom e1 e2).mpr (BCom.comp a (BCom.comp b c))

/-- **The rigid May lifts are compatible.** -/
lemma bCom_fdRig {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m) :
    BCom ((fdRigCoord fixedSN (basepointFixed_SN specC) (vecI I) (toPtMap d) (nz U.carrier)).diagHom ≫
        eqToHom (rigN_img fixedSN d I U))
      ((fdRigCoord PZ (basepointFixed_SN ZB) (vecI I) (toPtMap d) (nz U.carrier)).diagHom ≫
        eqToHom (rigN_img PZ d I U)) := by
  have h1 := bCom_fdRigCoord (vecI I) (toPtMap d) (nz U.carrier)
  have h2 := bCom_eqToHom (J := imgGrading (vecI I) (toPtMap d)) (J' := vecI (MonoidGamma.push d I))
    (S := dI (vecI I) (toPtMap d) (nz U.carrier)) (S' := nz (imageRS d I U).carrier) (vecI_push d I)
    (nz_imageRS d I U) (rigN_img fixedSN d I U) (rigN_img PZ d I U)
  exact BCom.comp h1 h2

end StableAdams.ArithmeticFractureSquare.PointNerve
