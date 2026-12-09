module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingCone.Functoriality
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.LongExactSequence
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory

set_option backward.isDefEq.respectTransparency false

universe u

noncomputable section

namespace StableAdams.SequentialMappingCone.DerivedCofiber

open Spectrum SequentialCone

abbrev coneLeft (f : Arrow Spectrum.{u}) : f.right ⟶ mappingCone f.hom :=
  pushout.inl f.hom (inclusion f.left)

abbrev coneRight (f : Arrow Spectrum.{u}) : cone f.left ⟶ mappingCone f.hom :=
  pushout.inr f.hom (inclusion f.left)

theorem mappingCone_isPushout (f : Arrow Spectrum.{u}) :
    IsPushout (inclusion f.left) f.hom (coneRight f) (coneLeft f) :=
  (IsPushout.of_hasPushout _ _).flip

variable (f : Arrow Spectrum.{u}) [∀ n, Mono (PtSSet.toSSet.map (f.hom.f n))]

def boundary (q : ℤ) :
    (mappingCone f.hom).stableHomotopyGroup q ⟶ f.left.stableHomotopyGroup (q - 1) :=
  StablePushoutMayerVietoris.deltaP (mappingCone_isPushout f) q

theorem exact_at_target (q : ℤ) :
    Function.Exact (stableHomotopyGroupMap f.hom q) (stableHomotopyGroupMap (coneLeft f) q) := by
  letI : Subsingleton ((cone f.left).stableHomotopyGroup q) :=
    AddCommGrpCat.isZero_iff_subsingleton.mp (cone_stable_groups_zero f.left q)
  have h := (StablePushoutMayerVietoris.sequentialStablePushoutMayerVietoris (mappingCone_isPushout f) q).1
  intro b
  constructor
  · intro hb
    have hb' : StablePushoutMayerVietoris.psiSeq (coneRight f) (coneLeft f) q (b, 0) = 0 := by
      change stableHomotopyGroupMap (coneLeft f) q b + stableHomotopyGroupMap (coneRight f) q 0 = 0
      rw [hb, map_zero, add_zero]
    obtain ⟨a, ha⟩ := (h (b, 0)).1 hb'
    exact ⟨a, congrArg Prod.fst ha⟩
  · rintro ⟨a, rfl⟩
    have ha : StablePushoutMayerVietoris.phiSeq f.hom (inclusion f.left) q a = (stableHomotopyGroupMap f.hom q a, 0) :=
      Prod.ext rfl (Subsingleton.elim _ _)
    have hh := (h (stableHomotopyGroupMap f.hom q a, 0)).2 ⟨a, ha⟩
    change stableHomotopyGroupMap (coneLeft f) q (stableHomotopyGroupMap f.hom q a) +
      stableHomotopyGroupMap (coneRight f) q 0 = 0 at hh
    simpa only [map_zero, add_zero] using hh

theorem exact_at_cone (q : ℤ) :
    Function.Exact (stableHomotopyGroupMap (coneLeft f) q) (boundary f q) := by
  letI : Subsingleton ((cone f.left).stableHomotopyGroup q) :=
    AddCommGrpCat.isZero_iff_subsingleton.mp (cone_stable_groups_zero f.left q)
  have h := (StablePushoutMayerVietoris.sequentialStablePushoutMayerVietoris (mappingCone_isPushout f) q).2.1
  intro z
  constructor
  · intro hz
    obtain ⟨⟨b, c⟩, hbc⟩ := (h z).1 hz
    change stableHomotopyGroupMap (coneLeft f) q b + stableHomotopyGroupMap (coneRight f) q c = z at hbc
    have hc : c = 0 := Subsingleton.elim _ _
    rw [hc, map_zero, add_zero] at hbc
    exact ⟨b, hbc⟩
  · rintro ⟨b, rfl⟩
    apply (h _).2
    refine ⟨(b, 0), ?_⟩
    change stableHomotopyGroupMap (coneLeft f) q b + stableHomotopyGroupMap (coneRight f) q 0 = _
    rw [map_zero, add_zero]

theorem exact_at_source (q : ℤ) :
    Function.Exact (boundary f q) (stableHomotopyGroupMap f.hom (q - 1)) := by
  letI : Subsingleton ((cone f.left).stableHomotopyGroup (q - 1)) :=
    AddCommGrpCat.isZero_iff_subsingleton.mp (cone_stable_groups_zero f.left (q - 1))
  have h := (StablePushoutMayerVietoris.sequentialStablePushoutMayerVietoris (mappingCone_isPushout f) q).2.2.1
  intro a
  constructor
  · intro ha
    apply (h a).1
    exact Prod.ext ha (Subsingleton.elim _ _)
  · intro ha
    exact congrArg Prod.fst ((h a).2 ha)

variable {f}

theorem boundary_natural {g : Arrow Spectrum.{u}}
    [∀ n, Mono (PtSSet.toSSet.map (g.hom.f n))] (h : f ⟶ g) (q : ℤ) :
    stableHomotopyGroupMap (coneMap h) q ≫ boundary g q = boundary f q ≫ stableHomotopyGroupMap h.left (q - 1) := by
  have hn := (StablePushoutMayerVietoris.sequentialStablePushoutMayerVietoris (mappingCone_isPushout f) q).2.2.2.2
    (mappingCone_isPushout g) h.left h.right (coneFunctor.map h.left) (coneMap h)
    h.w.symm (inclusion_natural h.left).symm (coneMap_inr h) (coneMap_inl h)
  ext x
  exact hn.2.2 x

theorem coneMap_stable_weak {g : Arrow Spectrum.{u}}
    [∀ n, Mono (PtSSet.toSSet.map (g.hom.f n))] (h : f ⟶ g)
    (hl : IsStableWeakEquivalence h.left) (hr : IsStableWeakEquivalence h.right) :
    IsStableWeakEquivalence (coneMap h) := by
  rw [RelativeCategoryHammocks.isStableWeakEquivalence_iff_bijective] at hl hr ⊢
  have ni (q : ℤ) (a : f.left.stableHomotopyGroup q) :
      stableHomotopyGroupMap h.right q (stableHomotopyGroupMap f.hom q a) =
        stableHomotopyGroupMap g.hom q (stableHomotopyGroupMap h.left q a) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← stableHomotopyGroupMap_comp, ← stableHomotopyGroupMap_comp, h.w]
  have ng (q : ℤ) (b : f.right.stableHomotopyGroup q) :
      stableHomotopyGroupMap (coneMap h) q (stableHomotopyGroupMap (coneLeft f) q b) =
        stableHomotopyGroupMap (coneLeft g) q (stableHomotopyGroupMap h.right q b) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← stableHomotopyGroupMap_comp, ← stableHomotopyGroupMap_comp, coneMap_inl]
  have nd (q : ℤ) (z : (mappingCone f.hom).stableHomotopyGroup q) :
      boundary g q (stableHomotopyGroupMap (coneMap h) q z) =
        stableHomotopyGroupMap h.left (q - 1) (boundary f q z) :=
    ConcreteCategory.congr_hom (boundary_natural h q) z
  intro q
  constructor
  · intro x y hxy
    have hz : stableHomotopyGroupMap (coneMap h) q (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hd : boundary f q (x - y) = 0 := (hl (q - 1)).1 (by
      rw [← nd, hz, map_zero, map_zero])
    obtain ⟨b, hb⟩ := (exact_at_cone f q (x - y)).1 hd
    have hgb : stableHomotopyGroupMap (coneLeft g) q (stableHomotopyGroupMap h.right q b) = 0 := by
      rw [← ng, hb, hz]
    obtain ⟨a', ha'⟩ := (exact_at_target g q _).1 hgb
    obtain ⟨a, rfl⟩ := (hl q).2 a'
    have hab : stableHomotopyGroupMap f.hom q a = b := (hr q).1 ((ni q a).trans ha')
    have hzero := (exact_at_target f q b).2 ⟨a, hab⟩
    exact sub_eq_zero.mp (hb.symm.trans hzero)
  · intro z'
    obtain ⟨a, ha⟩ := (hl (q - 1)).2 (boundary g q z')
    have hi : stableHomotopyGroupMap f.hom (q - 1) a = 0 := (hr (q - 1)).1 (by
      rw [ni, ha, map_zero]
      exact (exact_at_source g q _).2 ⟨z', rfl⟩)
    obtain ⟨z, hz⟩ := (exact_at_source f q a).1 hi
    have hd : boundary g q (z' - stableHomotopyGroupMap (coneMap h) q z) = 0 := by
      rw [map_sub, nd, hz, ha, sub_self]
    obtain ⟨b', hb'⟩ := (exact_at_cone g q _).1 hd
    obtain ⟨b, rfl⟩ := (hr q).2 b'
    refine ⟨z + stableHomotopyGroupMap (coneLeft f) q b, ?_⟩
    rw [map_add, ng, hb']
    abel

end StableAdams.SequentialMappingCone.DerivedCofiber
