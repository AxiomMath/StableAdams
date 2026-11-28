module

public import StableAdams.CategoryTheory.Monoidal.Closed.InternalHomTensor
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Levels
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.PushoutProductGenerators
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Monoidal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.ShiftDown
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Factorization
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The transition `r_Z : Z ⟶ R Z` is level weak on injective-fibrant `Ω`-spectra

`λ₀' := λ_0 ≫ (F_0S⁰ ≅ 𝕊) : F_1C ⟶ 𝕊` and `r_Z := (Z ≅ [𝕊, Z]) ≫ pre λ₀' : Z ⟶ R Z = F_𝕊(F_1C, Z)`.

* `pre_comp_eq`: `[X, r_Z] ≫ φ = pre ((λ₀' ▷ X) ≫ λ_X)` (generic `IhomComp.phi_pre`, `phi_unit`);
* `shiftLam_WOmega`: `(λ₀' ▷ F_nS⁰) ≫ λ_ ∈ W_Ω` (`lamWhisker_WOmega`);
* **`rMap_levelW`**: for every injective-fibrant level-Kan `Ω`-spectrum `Z`, `r_Z` is a level weak
  equivalence,
  via `Map(F_nS⁰, -) ≅ (-)_n` (`freeMapIso`) and the unit isomorphism.
-/

open CategoryTheory MonoidalCategory Limits MonoidalClosed MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open IhomComp

/-- `λ₀' : F_1C ⟶ 𝕊`. -/
noncomputable def lam0' : F1C ⟶ 𝟙_ SymmetricSpectrum := lam 0 ≫ freeZeroUnitIso.hom

/-- `r_Z : Z ⟶ F_𝕊(F_1C, Z)`. -/
noncomputable def rMap (Z : SymmetricSpectrum) : Z ⟶ (ihom F1C).obj Z :=
  unitHom Z ≫ (pre lam0').app Z

theorem pre_comp_eq (X Z : SymmetricSpectrum) :
    (ihom X).map (rMap Z) ≫ phi F1C X Z = (pre ((lam0' ▷ X) ≫ (λ_ X).hom)).app Z := by
  rw [rMap, Functor.map_comp, Category.assoc, phi_pre, ← Category.assoc, phi_unit, pre_map,
    NatTrans.comp_app]

theorem shiftLam_WOmega (n : ℕ) : WOmega ((lam0' ▷ Wa n) ≫ (λ_ (Wa n)).hom) := by
  rw [lam0', comp_whiskerRight]
  exact WOmega.comp_mem _ _ (WOmega.comp_mem _ _ (lamWhisker_WOmega 0 n)
    (WOmega.of_iso (whiskerRightIso freeZeroUnitIso (Wa n)))) (WOmega.of_iso _)

/-- `R [g, Z] = R (pre g)` for the parametrized mapping bifunctor (generic). -/
lemma mapR_map_app {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalClosed C]
    (R : C ⥤ D) {A B : C} (g : A ⟶ B) (Z : C) :
    ((StableAdams.SectionedFibrationClassification.SymSp.ParamAdj.mapR R).map g.op).app Z = R.map ((pre g).app Z) := rfl

theorem MapG_eq_mapR : MapG = StableAdams.SectionedFibrationClassification.SymSp.ParamAdj.mapR (evSpectrum 0) := rfl

/-- Transport of weakness along an equality of mapping bifunctors (generic). -/
lemma weak_of_bifunctor_eq {C : Type*} [Category C] {F G : Cᵒᵖ ⥤ C ⥤ PointedSSet.{0}} (e : F = G)
    {A B : C} (g : A ⟶ B) (Z : C)
    (h : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((F.map g.op).app Z).right) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((G.map g.op).app Z).right := by
  subst e; exact h

/-- `W_Ω` gives weakness of `ev_0 (pre g)` into injective-fibrant level-Kan `Ω`-spectra. -/
lemma weak_pre_of_WOmega {A B : SymmetricSpectrum} {g : A ⟶ B} (hg : WOmega g)
    (Z : SymmetricSpectrum) (hZ : IsInjectiveFibrant Z) (hK : IsLevelKan Z) (hΩ : IsOmegaSpectrum Z) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((evSpectrum 0).map ((pre g).app Z)).right := by
  have h := weak_of_bifunctor_eq MapG_eq_mapR g Z (hg Z hZ hK hΩ)
  rwa [mapR_map_app] at h

open StableAdams.GammaSpaceHomotopyTheory.SSetW in
/-- **`r_Z` is a level weak equivalence** for injective-fibrant level-Kan `Ω`-spectra `Z`. -/
theorem rMap_levelW (Z : SymmetricSpectrum) (hZ : IsInjectiveFibrant Z) (hK : IsLevelKan Z)
    (hΩ : IsOmegaSpectrum Z) : levelW (rMap Z) := fun n => by
  -- `Map(F_nS⁰, r_Z)` is weak
  have h1 := weak_pre_of_WOmega (shiftLam_WOmega n) Z hZ hK hΩ
  have e1 := congrArg (fun φ => ((evSpectrum 0).map φ).right) (pre_comp_eq (Wa n) Z)
  simp only [Functor.map_comp, Under.comp_right] at e1
  rw [← e1] at h1
  have hφ : IsIso ((evSpectrum 0).map (phi F1C (Wa n) Z)).right :=
    (CategoryTheory.Under.forget _).map_isIso ((evSpectrum 0).map (phi F1C (Wa n) Z))
  have h2 := IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_of_isIso ((evSpectrum 0).map (phi F1C (Wa n) Z)).right) h1
  -- transport along `Map(F_nS⁰, -) ≅ ev_n ⋙ [S⁰, -]`
  have e2 := congrArg Under.Hom.right ((freeMapIso n (𝟙_ PointedSSet.{0})).hom.naturality (rMap Z))
  simp only [Functor.comp_map, Under.comp_right] at e2
  have hA : IsIso ((freeMapIso n (𝟙_ PointedSSet.{0})).hom.app Z).right :=
    (CategoryTheory.Under.forget _).map_isIso ((freeMapIso n (𝟙_ PointedSSet.{0})).hom.app Z)
  have hB : IsIso ((freeMapIso n (𝟙_ PointedSSet.{0})).hom.app ((ihom F1C).obj Z)).right :=
    (CategoryTheory.Under.forget _).map_isIso
      ((freeMapIso n (𝟙_ PointedSSet.{0})).hom.app ((ihom F1C).obj Z))
  have h2' : IsWeakEquivalence
      ((spMap ((freeSpectrum n).obj (𝟙_ PointedSSet.{0}))).map (rMap Z)).right := h2
  have h3 := h2'.comp (isWeakEquivalence_of_isIso
    ((freeMapIso n (𝟙_ PointedSSet.{0})).hom.app ((ihom F1C).obj Z)).right)
  rw [e2] at h3
  have h4 := IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_of_isIso ((freeMapIso n (𝟙_ PointedSSet.{0})).hom.app Z).right) h3
  -- transport along the unit isomorphism `X ≅ [S⁰, X]`
  have e3 := congrArg Under.Hom.right (unitHom_natural ((evSpectrum n).map (rMap Z)))
  simp only [Under.comp_right] at e3
  have hU : IsIso (unitHom ((evSpectrum n).obj Z)).right :=
    (CategoryTheory.Under.forget _).map_isIso (unitHom ((evSpectrum n).obj Z))
  have hU' : IsIso (unitHom ((evSpectrum n).obj ((ihom F1C).obj Z))).right :=
    (CategoryTheory.Under.forget _).map_isIso (unitHom ((evSpectrum n).obj ((ihom F1C).obj Z)))
  have h5 := (isWeakEquivalence_of_isIso (unitHom ((evSpectrum n).obj Z)).right).comp h4
  rw [← e3] at h5
  exact IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_of_isIso (unitHom ((evSpectrum n).obj ((ihom F1C).obj Z))).right) h5

end StableAdams.ConnectiveComplexKTheory.SymStab
