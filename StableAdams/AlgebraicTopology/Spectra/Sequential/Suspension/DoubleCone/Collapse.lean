module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingCone.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.LongExactSequence
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.ModelCategory
import Mathlib.Algebra.Category.Grp.Zero
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory

universe u

noncomputable section

namespace StableAdams.SequentialMappingCone.OrderedStableSuspension

open SequentialCone

abbrev left (E : Spectrum.{u}) : cone E ⟶ doubleCone E :=
  pushout.inl (inclusion E) (inclusion E)

abbrev right (E : Spectrum.{u}) : cone E ⟶ doubleCone E :=
  pushout.inr (inclusion E) (inclusion E)

theorem doubleCone_isPushout (E : Spectrum.{u}) :
    IsPushout (inclusion E) (inclusion E) (left E) (right E) :=
  IsPushout.of_hasPushout _ _

@[reassoc (attr := simp)] theorem left_collapse (E : Spectrum.{u}) :
    left E ≫ doubleConeCollapse E =
      Spectrum.toZero (cone E) ≫ Spectrum.fromZero (suspension E) :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)] theorem right_collapse (E : Spectrum.{u}) :
    right E ≫ doubleConeCollapse E = quotient E :=
  pushout.inr_desc _ _ _

theorem collapse_isPushout (E : Spectrum.{u}) :
    IsPushout (Spectrum.toZero (cone E)) (left E)
      (Spectrum.fromZero (suspension E)) (doubleConeCollapse E) := by
  have outer : IsPushout (inclusion E ≫ Spectrum.toZero (cone E)) (inclusion E)
      (Spectrum.fromZero (suspension E)) (right E ≫ doubleConeCollapse E) := by
    rw [Spectrum.toZero_ext (inclusion E ≫ Spectrum.toZero (cone E)), right_collapse]
    exact (IsPushout.of_isColimit (suspensionPushoutIsColimit E)).flip
  exact outer.of_left (left_collapse E).symm (doubleCone_isPushout E)

instance left_level_mono (E : Spectrum.{u}) (n : ℕ) : Mono ((left E).f n) := by
  have h := StablePushoutMayerVietoris.isPushout_level (doubleCone_isPushout E) n
  rw [← h.inl_isoPushout_inv]
  infer_instance

instance left_underlying_mono (E : Spectrum.{u}) (n : ℕ) :
    Mono (PtSSet.toSSet.map ((left E).f n)) := inferInstance

theorem collapse_stable_weak (E : Spectrum.{u}) :
    Spectrum.IsStableWeakEquivalence (doubleConeCollapse E) :=
  StablePushoutMayerVietoris.sequentialStableMonoPushoutExcision (left E) (Spectrum.toZero (cone E))
    (Spectrum.fromZero (suspension E)) (doubleConeCollapse E) (collapse_isPushout E)
    (RelativeCategoryHammocks.levelWeak_le_stableWeak (cone_level_weak E))

instance collapse_stable_isIso (E : Spectrum.{u}) (q : ℤ) :
    IsIso (Spectrum.stableHomotopyGroupMap (doubleConeCollapse E) q) := collapse_stable_weak E q

def delta (E : Spectrum.{u}) (q : ℤ) :
    (doubleCone E).stableHomotopyGroup q ⟶ E.stableHomotopyGroup (q - 1) :=
  StablePushoutMayerVietoris.deltaP (doubleCone_isPushout E) q

theorem delta_bijective (E : Spectrum.{u}) (q : ℤ) : Function.Bijective (delta E q) := by
  have h := StablePushoutMayerVietoris.sequentialStablePushoutMayerVietoris (doubleCone_isPushout E) q
  have hz : Subsingleton ((cone E).stableHomotopyGroup q) :=
    AddCommGrpCat.isZero_iff_subsingleton.mp (cone_stable_groups_zero E q)
  have hz' : Subsingleton ((cone E).stableHomotopyGroup (q - 1)) :=
    AddCommGrpCat.isZero_iff_subsingleton.mp (cone_stable_groups_zero E (q - 1))
  constructor
  · intro x y hxy
    have h0 : delta E q (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨z, hz⟩ := (h.2.1 (x - y)).1 h0
    have ze : z = 0 := Subsingleton.elim _ _
    rw [ze, map_zero] at hz
    exact sub_eq_zero.mp hz.symm
  · intro x
    exact (h.2.2.1 x).1 (Subsingleton.elim _ _)

instance delta_isIso (E : Spectrum.{u}) (q : ℤ) : IsIso (delta E q) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (delta_bijective E q)

def sIso (E : Spectrum.{u}) (q : ℤ) :
    E.stableHomotopyGroup (q - 1) ≅ (suspension E).stableHomotopyGroup q :=
  (asIso (delta E q)).symm ≪≫ asIso (Spectrum.stableHomotopyGroupMap (doubleConeCollapse E) q)

theorem sIso_inv (E : Spectrum.{u}) (q : ℤ) :
    (sIso E q).inv =
      inv (Spectrum.stableHomotopyGroupMap (doubleConeCollapse E) q) ≫
        StablePushoutMayerVietoris.deltaP (doubleCone_isPushout E) q := rfl

end StableAdams.SequentialMappingCone.OrderedStableSuspension
