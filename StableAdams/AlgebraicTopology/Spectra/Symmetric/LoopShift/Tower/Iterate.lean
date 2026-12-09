module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Unit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.LevelKan
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `R^∞` tower: iterates of `R = F_𝕊(F_1C, -)`

* `iterF R i` (generic): `R^0 = 𝟭`, `R^{i+1} = R ⋙ R^i`, so `R^{i+1} Z = R^i (R Z)`.
* `iterF_obj_mem`, `iterF_map_mem` (generic): a property of objects preserved by `R`, and a class of
  maps between such objects preserved by `R`, are preserved by every `R^i`.
* `rTrans i Z := R^i(r_Z) : R^i Z ⟶ R^{i+1} Z`, the tower `rTower Z : ℕ ⥤ SymmetricSpectrum`,
  its colimit `RInf Z` and the coprojection `rInfι Z : Z ⟶ R^∞ Z`.
* `nat_functor_map_mem` (generic): a class of maps closed under identities and composition holds
  for every map of an `ℕ`-diagram once it holds for the successor maps; `rTower_map_succ`: the
  successor maps of `rTower Z` are the transitions `rTrans Z i`.
* `Rpow_isLevelKan`, `Rpow_levelW`: every `R^i` preserves level-Kan spectra and level weak maps
  between level-Kan spectra.
-/

open CategoryTheory MonoidalCategory Limits MonoidalClosed

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

section Generic

variable {C : Type*} [Category C]

/-- The iterates `R^i`, with `R^{i+1} = R ⋙ R^i`. -/
def iterF (R : C ⥤ C) : ℕ → (C ⥤ C)
  | 0 => 𝟭 C
  | i + 1 => R ⋙ iterF R i

lemma iterF_obj_mem (R : C ⥤ C) (P : C → Prop) (hP : ∀ X, P X → P (R.obj X)) :
    ∀ (i : ℕ) (X : C), P X → P ((iterF R i).obj X)
  | 0, _, h => h
  | i + 1, X, h => iterF_obj_mem R P hP i (R.obj X) (hP X h)

lemma iterF_map_mem (R : C ⥤ C) (P : C → Prop) (W : ∀ {X Y : C}, (X ⟶ Y) → Prop)
    (hP : ∀ X, P X → P (R.obj X))
    (hW : ∀ {X Y : C} (f : X ⟶ Y), P X → P Y → W f → W (R.map f)) :
    ∀ (i : ℕ) {X Y : C} (f : X ⟶ Y), P X → P Y → W f → W ((iterF R i).map f)
  | 0, _, _, _, _, _, h => h
  | i + 1, X, Y, f, hX, hY, h =>
    iterF_map_mem R P W hP hW i (R.map f) (hP X hX) (hP Y hY) (hW f hX hY h)

/-- A class of maps closed under identities and composition holds for every map of a functor
`ℕ ⥤ C` once it holds for the successor maps (generic). -/
lemma nat_functor_map_mem (F : ℕ ⥤ C) (W : ∀ {X Y : C}, (X ⟶ Y) → Prop)
    (hid : ∀ X : C, W (𝟙 X)) (hcomp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), W f → W g → W (f ≫ g))
    (hsucc : ∀ n : ℕ, W (F.map (homOfLE (Nat.le_succ n)))) (i : ℕ) :
    ∀ (j : ℕ) (h : i ≤ j), W (F.map (homOfLE h)) := by
  intro j h
  induction j, h using Nat.le_induction with
  | base => rw [show homOfLE (le_refl i) = 𝟙 i from rfl, F.map_id]; exact hid _
  | succ j hij ih =>
    rw [show homOfLE (hij.trans (Nat.le_succ j)) = homOfLE hij ≫ homOfLE (Nat.le_succ j) from rfl,
      F.map_comp]
    exact hcomp _ _ ih (hsucc j)

end Generic

/-- `R^i = F_𝕊(F_1C, -)^i`. -/
noncomputable abbrev Rpow (i : ℕ) : SymmetricSpectrum ⥤ SymmetricSpectrum := iterF (ihom F1C) i

/-- The transition `R^i(r_Z) : R^i Z ⟶ R^{i+1} Z`. -/
noncomputable def rTrans (Z : SymmetricSpectrum) (i : ℕ) :
    (Rpow i).obj Z ⟶ (Rpow (i + 1)).obj Z :=
  (Rpow i).map (rMap Z)

/-- The tower `Z → R Z → R² Z → ⋯`. -/
noncomputable def rTower (Z : SymmetricSpectrum) : ℕ ⥤ SymmetricSpectrum :=
  Functor.ofSequence (rTrans Z)

/-- `R^∞ Z = colim_i R^i Z`. -/
noncomputable def RInf (Z : SymmetricSpectrum) : SymmetricSpectrum := colimit (rTower Z)

/-- The coprojection `Z = R^0 Z ⟶ R^∞ Z`. -/
noncomputable def rInfι (Z : SymmetricSpectrum) : Z ⟶ RInf Z := colimit.ι (rTower Z) 0

theorem Rpow_isLevelKan (i : ℕ) {E : SymmetricSpectrum} (hE : IsLevelKan E) :
    IsLevelKan ((Rpow i).obj E) :=
  iterF_obj_mem (ihom F1C) IsLevelKan (fun _ h => R_isLevelKan h) i E hE

/-- `R^i` preserves level weak maps between level-Kan spectra. -/
theorem Rpow_levelW (i : ℕ) {E F : SymmetricSpectrum} (q : E ⟶ F) (hE : IsLevelKan E)
    (hF : IsLevelKan F) (hq : levelW q) : levelW ((Rpow i).map q) :=
  iterF_map_mem (ihom F1C) IsLevelKan (fun f => levelW f) (fun _ h => R_isLevelKan h)
    (fun f hX hY h => R_levelW f hX hY h) i q hE hF hq

/-- The tower maps are the transitions. -/
lemma rTower_map_succ (Z : SymmetricSpectrum) (i : ℕ) :
    (rTower Z).map (homOfLE (Nat.le_succ i)) = rTrans Z i :=
  Functor.ofSequence_map_homOfLE_succ _ i

end StableAdams.ConnectiveComplexKTheory.SymStab
