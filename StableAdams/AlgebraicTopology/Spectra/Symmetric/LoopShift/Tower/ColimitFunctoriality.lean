module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.Iterate
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functoriality of the `R^∞` tower

* `iterTower`, `iterTowerMap` (generic): the tower `Z → R Z → R² Z → ⋯` of an endofunctor `R`
  with a map `r : Z ⟶ R Z`, functorial in `Z` when `r` is natural (`iterF_square`).
* `rMap_natural`, `rTowerMap`, `RInfMap`, `rInfι_natural`: for `R = F_𝕊(F_1C, -)` the map `r` is
  natural, and the tower `rTower` and its colimit `R^∞` are functorial, compatibly with `rInfι`.
-/

open CategoryTheory MonoidalCategory Limits MonoidalClosed MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

lemma rMap_natural {Z Z' : SymmetricSpectrum} (f : Z ⟶ Z') :
    rMap Z ≫ (ihom F1C).map f = f ≫ rMap Z' := by
  rw [rMap, rMap, Category.assoc, ← (pre lam0').naturality, ← Category.assoc,
    ← IhomComp.unitHom_natural, Category.assoc]

/-- `R^{i+1} f = R^i (R f)` (generic). -/
lemma iterF_succ_map {C : Type*} [Category C] (R : C ⥤ C) (i : ℕ) {X Y : C} (f : X ⟶ Y) :
    (iterF R (i + 1)).map f = (iterF R i).map (R.map f) := rfl

/-- The tower `Z → R Z → R² Z → ⋯` of a functor with a map `r : Z ⟶ R Z` (generic). -/
abbrev iterTower {C : Type*} [Category C] (R : C ⥤ C) (r : ∀ Z : C, Z ⟶ R.obj Z) (Z : C) : ℕ ⥤ C :=
  Functor.ofSequence (fun i => (iterF R i).map (r Z))

lemma iterF_square {C : Type*} [Category C] (R : C ⥤ C) (r : ∀ Z : C, Z ⟶ R.obj Z)
    (hr : ∀ {Z Z' : C} (f : Z ⟶ Z'), r Z ≫ R.map f = f ≫ r Z') {Z Z' : C} (f : Z ⟶ Z') (i : ℕ) :
    (iterF R i).map (r Z) ≫ (iterF R i).map (R.map f) =
      (iterF R i).map f ≫ (iterF R i).map (r Z') := by
  rw [← Functor.map_comp, ← Functor.map_comp, hr]

/-- Its functoriality for natural `r` (generic). -/
def iterTowerMap {C : Type*} [Category C] (R : C ⥤ C) (r : ∀ Z : C, Z ⟶ R.obj Z)
    (hr : ∀ {Z Z' : C} (f : Z ⟶ Z'), r Z ≫ R.map f = f ≫ r Z') {Z Z' : C} (f : Z ⟶ Z') :
    iterTower R r Z ⟶ iterTower R r Z' :=
  NatTrans.ofSequence (fun i => (iterF R i).map f) (fun i => by
    erw [Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]
    exact iterF_square R r hr f i)

lemma iterTowerMap_app {C : Type*} [Category C] (R : C ⥤ C) (r : ∀ Z : C, Z ⟶ R.obj Z)
    (hr : ∀ {Z Z' : C} (f : Z ⟶ Z'), r Z ≫ R.map f = f ≫ r Z') {Z Z' : C} (f : Z ⟶ Z') (i : ℕ) :
    (iterTowerMap R r hr f).app i = (iterF R i).map f := rfl

lemma rTower_eq (Z : SymmetricSpectrum) : rTower Z = iterTower (ihom F1C) rMap Z := rfl

/-- The map of towers `R^• f`. -/
noncomputable def rTowerMap {Z Z' : SymmetricSpectrum} (f : Z ⟶ Z') : rTower Z ⟶ rTower Z' :=
  iterTowerMap (ihom F1C) rMap rMap_natural f

/-- `R^∞ f`. -/
noncomputable def RInfMap {Z Z' : SymmetricSpectrum} (f : Z ⟶ Z') : RInf Z ⟶ RInf Z' :=
  colimMap (rTowerMap f)

lemma rInfι_natural {Z Z' : SymmetricSpectrum} (f : Z ⟶ Z') :
    rInfι Z ≫ RInfMap f = f ≫ rInfι Z' := by
  exact ι_colimMap (rTowerMap f) 0

end StableAdams.ConnectiveComplexKTheory.SymStab
