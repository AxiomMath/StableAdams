module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Generator.DerivedCoequalizer
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.HomotopyCategoryMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Scalar action of a conjugated operation on stable homotopy groups

Kitchloo, Remark 24 and Theorem 5.12.

If a self-map `ψ` of a spectrum acts on its `n`-th stable homotopy group by an integer `c`, then
for every isomorphism `e` in the stable homotopy category the conjugate `hoConjugate ψ e` acts on
the `n`-th stable homotopy group of the target by the same integer.  Consequently the stable
calibration of the Adams operation on the underlined `ku_(p)` does not depend on the source
comparison and reduces to a statement about the constructed operation on its own model.
-/

open CategoryTheory Limits Simplicial MonoidalCategory Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialDerivedCoequalizer StableAdams.FreeSequentialSpectra
open StableAdams.SequentialMappingCone.SequentialCone

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

theorem stableHomotopyGroupHoMap_id (n : ℤ) (E : Spectrum.{1}) :
    stableHomotopyGroupHoMap n (𝟙 (stableQ.obj E)) = 𝟙 (E.stableHomotopyGroup n) := by
  exact (congrArg (fun t => (stableGroupHoFac n).inv.app E ≫ t ≫ (stableGroupHoFac n).hom.app E)
    ((stableGroupHo n).map_id (stableQ.obj E))).trans
    ((congrArg ((stableGroupHoFac n).inv.app E ≫ ·) (Category.id_comp _)).trans
      (Iso.inv_hom_id_app _ _))

/-- An isomorphism in the stable homotopy category acts invertibly on stable homotopy groups. -/
theorem stableHomotopyGroupHoMap_iso_inv_hom (n : ℤ) {E F : Spectrum.{1}}
    (e : stableQ.obj E ≅ stableQ.obj F) (x : F.stableHomotopyGroup n) :
    stableHomotopyGroupHoMap n e.hom (stableHomotopyGroupHoMap n e.inv x) = x := by
  have h := (stableHomotopyGroupHoMap_comp n e.inv e.hom).symm.trans
    ((congrArg (stableHomotopyGroupHoMap n) e.inv_hom_id).trans (stableHomotopyGroupHoMap_id n F))
  exact ConcreteCategory.congr_hom h x

variable {R : Stable.{1}} (ψ : R ⟶ R) {S : Spectrum.{1}}
  (e : Ho.obj (R : Spectrum.{1}) ≅ Ho.obj S)

/-- **Conjugation preserves scalar action on stable homotopy groups.** -/
theorem hoConjugate_stableGroup_zsmul (n : ℤ) (c : ℤ)
    (h : ∀ y : (R : Spectrum.{1}).stableHomotopyGroup n,
      stableHomotopyGroupHoMap n (Ho.map (ψ : (R : Spectrum.{1}) ⟶ R)) y = c • y)
    (x : S.stableHomotopyGroup n) :
    stableHomotopyGroupHoMap n (hoConjugate ψ e) x = c • x := by
  have hc : stableHomotopyGroupHoMap n (hoConjugate ψ e) =
      stableHomotopyGroupHoMap n e.inv ≫ stableHomotopyGroupHoMap n (Ho.map (ψ : (R : Spectrum.{1}) ⟶ R)) ≫
        stableHomotopyGroupHoMap n e.hom :=
    (stableHomotopyGroupHoMap_comp n e.inv (Ho.map (ψ : (R : Spectrum.{1}) ⟶ R) ≫ e.hom)).trans
      (congrArg (stableHomotopyGroupHoMap n e.inv ≫ ·)
        (stableHomotopyGroupHoMap_comp n (Ho.map (ψ : (R : Spectrum.{1}) ⟶ R)) e.hom))
  have hx := ConcreteCategory.congr_hom hc x
  refine hx.trans ?_
  change stableHomotopyGroupHoMap n e.hom
    (stableHomotopyGroupHoMap n (Ho.map (ψ : (R : Spectrum.{1}) ⟶ R)) (stableHomotopyGroupHoMap n e.inv x)) = c • x
  rw [h, map_zsmul]
  exact congrArg (c • ·) (stableHomotopyGroupHoMap_iso_inv_hom n e x)

end StableAdams.PLocalStableAdamsConjecture
