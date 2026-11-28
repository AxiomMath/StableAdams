module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.DerivedCoequalizer
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Strict invariant maps on the spectral-derived Segal cylinder

A strictly invariant Γ-map gives a literal map from the functorial cofibrant
spectral coequalizer. The localized comparison carries it to the original Γ
invariant extension, with the whole interval constant. Provenance: fracture-adams.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra StableAdams.HomotopyCoequalizerCylinder
open WalkingParallelPair WalkingParallelPairHom
noncomputable section
universe u v w
set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

variable {B C : GammaSpace.{u}} (f : B ⟶ B) (j : B ⟶ C) (hj : f ≫ j = j)

local notation "X" => parallelPair (C := StableAdams.SequentialDerivedCoequalizer.Stable)
  (𝟙 B.nabla) (GammaSpace.nablaMap f)
local notation "R" => StableAdams.SequentialDerivedCoequalizer.replacementFunctor.obj X
local notation "r" => StableAdams.SequentialDerivedCoequalizer.augmentation.app X

include hj in
/-- The augmentation and the original invariant map form the actual coequalizing cocone. -/
theorem endomorphismDerivedInvariant_cocone :
    (R).map left ≫ ((r).app one ≫ GammaSpace.nablaMap j) =
      (R).map right ≫ ((r).app one ≫ GammaSpace.nablaMap j) := by
  have hl : (R).map left ≫ (r).app one = (r).app zero ≫ 𝟙 B.nabla :=
    (r).naturality left
  have hr : (R).map right ≫ (r).app one = (r).app zero ≫ GammaSpace.nablaMap f :=
    (r).naturality right
  calc
    (R).map left ≫ ((r).app one ≫ GammaSpace.nablaMap j) =
        ((R).map left ≫ (r).app one) ≫ GammaSpace.nablaMap j :=
      (Category.assoc _ _ _).symm
    _ = ((r).app zero ≫ 𝟙 B.nabla) ≫ GammaSpace.nablaMap j :=
      congrArg (· ≫ GammaSpace.nablaMap j) hl
    _ = (r).app zero ≫ GammaSpace.nablaMap j :=
      (Category.assoc _ _ _).trans (congrArg ((r).app zero ≫ ·) (Category.id_comp _))
    _ = (r).app zero ≫ (GammaSpace.nablaMap f ≫ GammaSpace.nablaMap j) :=
      congrArg ((r).app zero ≫ ·) (nabla_invariant f j hj).symm
    _ = ((r).app zero ≫ GammaSpace.nablaMap f) ≫ GammaSpace.nablaMap j :=
      (Category.assoc _ _ _).symm
    _ = ((R).map right ≫ (r).app one) ≫ GammaSpace.nablaMap j :=
      congrArg (· ≫ GammaSpace.nablaMap j) hr.symm
    _ = (R).map right ≫ ((r).app one ≫ GammaSpace.nablaMap j) :=
      Category.assoc _ _ _

/-- The map from the actual functorial spectral-derived coequalizer, induced by strict invariance. -/
def endomorphismDerivedInvariant : StableAdams.SequentialDerivedCoequalizer.derivedFunctor.obj X ⟶ C.nabla :=
  coequalizer.desc ((r).app one ≫ GammaSpace.nablaMap j)
    (endomorphismDerivedInvariant_cocone f j hj)

/-- The literal derived coequalizer projection is followed by the augmentation and original map. -/
theorem endomorphismDerivedInvariant_base :
    coequalizer.π ((R).map left) ((R).map right) ≫
        endomorphismDerivedInvariant f j hj = (r).app one ≫ GammaSpace.nablaMap j :=
  coequalizer.π_desc _ _

/-- The entire replacement interval is constant after the actual derived invariant map. -/
theorem endomorphismDerivedInvariant_interval :
    (intervalProjection ((R).obj zero) ≫ (R).map left ≫
        coequalizer.π ((R).map left) ((R).map right)) ≫
        endomorphismDerivedInvariant f j hj =
      intervalProjection ((R).obj zero) ≫ (r).app zero ≫ GammaSpace.nablaMap j := by
  have hl : (R).map left ≫ (r).app one = (r).app zero ≫ 𝟙 B.nabla :=
    (r).naturality left
  have hb : (R).map left ≫ ((r).app one ≫ GammaSpace.nablaMap j) =
      (r).app zero ≫ GammaSpace.nablaMap j :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ GammaSpace.nablaMap j) hl).trans
        ((Category.assoc _ _ _).trans
          (congrArg ((r).app zero ≫ ·) (Category.id_comp _))))
  calc
    _ = intervalProjection ((R).obj zero) ≫
        ((R).map left ≫ (coequalizer.π ((R).map left) ((R).map right) ≫
          endomorphismDerivedInvariant f j hj)) :=
      (Category.assoc _ _ _).trans
        (congrArg (intervalProjection ((R).obj zero) ≫ ·) (Category.assoc _ _ _))
    _ = intervalProjection ((R).obj zero) ≫
        ((R).map left ≫ ((r).app one ≫ GammaSpace.nablaMap j)) :=
      congrArg (fun t => intervalProjection ((R).obj zero) ≫ (R).map left ≫ t)
        (endomorphismDerivedInvariant_base f j hj)
    _ = _ := congrArg (intervalProjection ((R).obj zero) ≫ ·) hb

/-- Collapse and augmentation give the same whole-cylinder invariant map before localization. -/
theorem endomorphismDerivedInvariant_cylinder :
    StableAdams.SequentialDerivedCoequalizer.collapsedCylinder.app X ≫ endomorphismDerivedInvariant f j hj =
      StableAdams.SequentialDerivedCoequalizer.augmentedCylinder.app X ≫
        ClosedMappingTorus.spectrumInvariantExtension (GammaSpace.nablaMap f)
          (GammaSpace.nablaMap j) (nabla_invariant f j hj) := by
  let s := ClosedMappingTorus.spectrumInvariantExtension (GammaSpace.nablaMap f)
    (GammaSpace.nablaMap j) (nabla_invariant f j hj)
  have hb : base ((R).map left) ((R).map right) ≫
      (StableAdams.SequentialDerivedCoequalizer.collapsedCylinder.app X ≫ endomorphismDerivedInvariant f j hj) =
      (r).app one ≫ GammaSpace.nablaMap j :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ endomorphismDerivedInvariant f j hj)
        (StableAdams.SequentialDerivedCoequalizer.collapsedCylinder_structure X)).trans
          (endomorphismDerivedInvariant_base f j hj))
  have hb' : base ((R).map left) ((R).map right) ≫
      (StableAdams.SequentialDerivedCoequalizer.augmentedCylinder.app X ≫ s) =
      (r).app one ≫ GammaSpace.nablaMap j :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ s) (StableAdams.SequentialDerivedCoequalizer.augmentedCylinder_structure X)).trans
        ((Category.assoc _ _ _).trans
          (congrArg ((r).app one ≫ ·)
            (ClosedMappingTorus.spectrumInvariantExtension_base _ _ _))))
  have hi : homotopy ((R).map left) ((R).map right) ≫
      (StableAdams.SequentialDerivedCoequalizer.collapsedCylinder.app X ≫ endomorphismDerivedInvariant f j hj) =
      intervalProjection ((R).obj zero) ≫ (r).app zero ≫ GammaSpace.nablaMap j :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ endomorphismDerivedInvariant f j hj)
        (StableAdams.SequentialDerivedCoequalizer.collapsedCylinder_interval X)).trans
          (endomorphismDerivedInvariant_interval f j hj))
  have hi' : homotopy ((R).map left) ((R).map right) ≫
      (StableAdams.SequentialDerivedCoequalizer.augmentedCylinder.app X ≫ s) =
      intervalProjection ((R).obj zero) ≫ (r).app zero ≫ GammaSpace.nablaMap j := by
    calc
      _ = (Spectrum.tensorMapLeft ((r).app zero) interval ≫
          homotopy (𝟙 B.nabla) (GammaSpace.nablaMap f)) ≫ s :=
        (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ s) (StableAdams.SequentialDerivedCoequalizer.augmentedCylinder_interval X))
      _ = Spectrum.tensorMapLeft ((r).app zero) interval ≫
          (intervalProjection B.nabla ≫ GammaSpace.nablaMap j) :=
        (Category.assoc _ _ _).trans
          (congrArg (Spectrum.tensorMapLeft ((r).app zero) interval ≫ ·)
            (ClosedMappingTorus.spectrumInvariantExtension_interval _ _ _))
      _ = (intervalProjection ((R).obj zero) ≫ (r).app zero) ≫ GammaSpace.nablaMap j :=
        (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ GammaSpace.nablaMap j) (projection_naturality ((r).app zero)))
      _ = _ := Category.assoc _ _ _
  apply pushout.hom_ext (C := Spectrum.{u})
  · exact hb.trans hb'.symm
  · exact hi.trans hi'.symm

variable {D : Type v} [Category.{w} D] (L : Spectrum.{u} ⥤ D)
  [L.IsLocalization RelativeCategoryHammocks.stableWeakEquivalences]

/-- The localized spectral-cylinder comparison carries the actual derived invariant map to the original one. -/
theorem endomorphismDerivedInvariant_spectral :
    (StableAdams.SequentialDerivedCoequalizer.derivedIso X L).hom ≫
        L.map (endomorphismDerivedInvariant f j hj) =
      L.map (ClosedMappingTorus.spectrumInvariantExtension (GammaSpace.nablaMap f)
        (GammaSpace.nablaMap j) (nabla_invariant f j hj)) := by
  let e := Localization.isoOfHom L RelativeCategoryHammocks.stableWeakEquivalences
    (StableAdams.SequentialDerivedCoequalizer.augmentedCylinder.app X)
    (StableAdams.SequentialDerivedCoequalizer.augmentedCylinder_weak X)
  apply (cancel_epi e.hom).1
  change L.map (StableAdams.SequentialDerivedCoequalizer.augmentedCylinder.app X) ≫ _ =
    L.map (StableAdams.SequentialDerivedCoequalizer.augmentedCylinder.app X) ≫ _
  calc
    _ = (L.map (StableAdams.SequentialDerivedCoequalizer.augmentedCylinder.app X) ≫
        (StableAdams.SequentialDerivedCoequalizer.derivedIso X L).hom) ≫
          L.map (endomorphismDerivedInvariant f j hj) := (Category.assoc _ _ _).symm
    _ = L.map (StableAdams.SequentialDerivedCoequalizer.collapsedCylinder.app X) ≫
        L.map (endomorphismDerivedInvariant f j hj) :=
      congrArg (· ≫ L.map (endomorphismDerivedInvariant f j hj))
        (StableAdams.SequentialDerivedCoequalizer.augmentation_derivedIso X L)
    _ = L.map (StableAdams.SequentialDerivedCoequalizer.collapsedCylinder.app X ≫
        endomorphismDerivedInvariant f j hj) := (L.map_comp _ _).symm
    _ = L.map (StableAdams.SequentialDerivedCoequalizer.augmentedCylinder.app X ≫
        ClosedMappingTorus.spectrumInvariantExtension (GammaSpace.nablaMap f)
          (GammaSpace.nablaMap j) (nabla_invariant f j hj)) :=
      congrArg L.map (endomorphismDerivedInvariant_cylinder f j hj)
    _ = _ := L.map_comp _ _

/-- The actual localized Γ comparison retains its original strictly invariant extension. -/
theorem endomorphismDerivedInvariant_compare :
    (endomorphismDerivedIso f L).hom ≫ L.map (endomorphismDerivedInvariant f j hj) =
      L.map (GammaSpace.nablaMap (gammaInvariantExtension f j hj)) := by
  let e := L.mapIso (asIso (endomorphismComparison f))
  apply (cancel_epi e.hom).1
  change L.map (endomorphismComparison f) ≫ _ = L.map (endomorphismComparison f) ≫ _
  have hh : L.map (endomorphismComparison f) ≫ (endomorphismDerivedIso f L).hom =
      (StableAdams.SequentialDerivedCoequalizer.derivedIso X L).hom := by
    change (L.mapIso (asIso (endomorphismComparison f))).hom ≫
      ((L.mapIso (asIso (endomorphismComparison f))).inv ≫ _) = _
    exact Iso.hom_inv_id_assoc _ _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ L.map (endomorphismDerivedInvariant f j hj)) hh).trans
      ((endomorphismDerivedInvariant_spectral f j hj L).trans
        ((congrArg L.map (comparison_invariantExtension f j hj).symm).trans
          (L.map_comp _ _))))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
