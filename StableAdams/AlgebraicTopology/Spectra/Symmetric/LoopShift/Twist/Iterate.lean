module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Twist.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.Iterate
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The iterated twist: `r_{R^i Z}` against `R^i(r_Z)`

* `cmpR i Z : R (R^i Z) ≅ R^{i+1} Z` (`cmpR 0 = 𝟙`, `cmpR (i+1) Z = cmpR i (R Z)`; all components are
  identities of definitionally equal objects, no casts), natural in `Z` (`cmpR_natural`);
* `twistPow i Z : R^{i+1} Z ≅ R^{i+1} Z` (`twistPow 0 = 𝟙`,
  `twistPow (i+1) Z = R^i(twist Z) ≫ twistPow i (R Z)`);
* **`rMap_Rpow_eq`**: `r_{R^i Z} ≫ cmpR i Z = R^i(r_Z) ≫ twistPow i Z`: the transition `r` of the
  iterate and the iterated transition of the `R^∞` tower differ by the automorphism `twistPow i Z`
  (`rMap_R_eq` iterated).
-/

open CategoryTheory MonoidalCategory MonoidalClosed

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.RTwistIter

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab.RTwist

/-- `R (R^i Z) ≅ R^{i+1} Z`. -/
def cmpR : ∀ (i : ℕ) (Z : SymmetricSpectrum),
    (ihom F1C).obj ((Rpow i).obj Z) ≅ (Rpow (i + 1)).obj Z
  | 0, _ => Iso.refl _
  | i + 1, Z => cmpR i ((ihom F1C).obj Z)

/-- The iterated twist automorphism of `R^{i+1} Z`. -/
def twistPow : ∀ (i : ℕ) (Z : SymmetricSpectrum), (Rpow (i + 1)).obj Z ≅ (Rpow (i + 1)).obj Z
  | 0, _ => Iso.refl _
  | i + 1, Z => (Rpow i).mapIso (twist Z) ≪≫ twistPow i ((ihom F1C).obj Z)

private lemma rG_nat {D : Type*} [Category D] [MonoidalCategory D] [MonoidalClosed D] {A : D}
    (g : A ⟶ 𝟙_ D) {Z Z' : D} (f : Z ⟶ Z') :
    f ≫ RTwistGen.rG g Z' = RTwistGen.rG g Z ≫ (ihom A).map f := by
  rw [RTwistGen.rG, RTwistGen.rG, ← Category.assoc, IhomComp.unitHom_natural, Category.assoc,
    (pre g).naturality, Category.assoc]

/-- Naturality of `r`. -/
lemma rMap_nat {Z Z' : SymmetricSpectrum} (f : Z ⟶ Z') :
    f ≫ rMap Z' = rMap Z ≫ (ihom F1C).map f := by
  rw [rMap_eq_rG, rMap_eq_rG]
  exact rG_nat lam0' f

lemma cmpR_zero (Z : SymmetricSpectrum) : (cmpR 0 Z).hom = 𝟙 _ := rfl

lemma cmpR_succ (i : ℕ) (Z : SymmetricSpectrum) : (cmpR (i + 1) Z).hom = (cmpR i ((ihom F1C).obj Z)).hom :=
  rfl

theorem cmpR_natural (i : ℕ) : ∀ {Z Z' : SymmetricSpectrum} (f : Z ⟶ Z'),
    (ihom F1C).map ((Rpow i).map f) ≫ (cmpR i Z').hom = (cmpR i Z).hom ≫ (Rpow (i + 1)).map f := by
  induction i with
  | zero =>
    intro Z Z' f
    rw [cmpR_zero, cmpR_zero]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ i ih =>
    intro Z Z' f
    rw [cmpR_succ, cmpR_succ]
    exact ih ((ihom F1C).map f)

lemma twistPow_zero (Z : SymmetricSpectrum) : (twistPow 0 Z).hom = 𝟙 _ := rfl

lemma twistPow_succ (i : ℕ) (Z : SymmetricSpectrum) :
    (twistPow (i + 1) Z).hom = (Rpow i).map (twist Z).hom ≫ (twistPow i ((ihom F1C).obj Z)).hom := rfl

/-- **`r_{R^i Z} ≫ cmpR i Z = R^i(r_Z) ≫ twistPow i Z`.** -/
theorem rMap_Rpow_eq (i : ℕ) : ∀ (Z : SymmetricSpectrum),
    rMap ((Rpow i).obj Z) ≫ (cmpR i Z).hom = (Rpow i).map (rMap Z) ≫ (twistPow i Z).hom := by
  induction i with
  | zero =>
    intro Z
    rw [cmpR_zero, twistPow_zero]
    exact (Category.comp_id _).trans
      ((Functor.id_map (rMap Z)).symm.trans (Category.comp_id _).symm)
  | succ i ih =>
    intro Z
    rw [cmpR_succ, twistPow_succ]
    refine (ih ((ihom F1C).obj Z)).trans ?_
    have h : (Rpow i).map (rMap ((ihom F1C).obj Z)) =
        (Rpow i).map ((ihom F1C).map (rMap Z)) ≫ (Rpow i).map (twist Z).hom := by
      rw [rMap_R_eq, Functor.map_comp]
    exact (congrArg (· ≫ (twistPow i ((ihom F1C).obj Z)).hom) h).trans (Category.assoc _ _ _)

end StableAdams.ConnectiveComplexKTheory.SymStab.RTwistIter
