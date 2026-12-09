module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.KanHomotopyGroup
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
public import StableAdams.Topology.Homotopy.HomotopyGroup.LoopMapWeakEquivalence
public import StableAdams.AlgebraicTopology.BarConstruction.SimplicialMonoid.UniverseOne.LocalizationTelescope
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.FoldAction.Basic
public import Mathlib

@[expose] public section

/-!
# The eventual conditions of a bijective map of sequential colimits

**`loc_of_bijective_colim`**: the converse of `bijective_colim_of_loc`. For a map `α : F ⟶ G` of
`ℕ`-sequences of modules inducing a bijective map of their colimits, every element of `G k` becomes
an `α`-image after a transition, and two elements of `F k` with equal `α`-images become equal after
a transition.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift

namespace StableAdams.McDuffSegalGroupCompletion

/-! ### Eventual conditions from a bijection of colimits -/

section PartB

/-- **Converse of `bijective_colim_of_loc`.** -/
theorem loc_of_bijective_colim {F G : ℕ ⥤ ModuleCat.{1} (ULift.{1} ℤ)} (α : F ⟶ G)
    {cF : Cocone F} {cG : Cocone G} (hF : IsColimit cF) (hG : IsColimit cG) (h : cF.pt ⟶ cG.pt)
    (hh : ∀ k, cF.ι.app k ≫ h = α.app k ≫ cG.ι.app k) (hb : Function.Bijective h) :
    (∀ k (y : G.obj k), ∃ m, ∃ hkm : k ≤ m, ∃ x : F.obj m, G.map (homOfLE hkm) y = α.app m x) ∧
      (∀ k (x x' : F.obj k), α.app k x = α.app k x' →
        ∃ m, ∃ hkm : k ≤ m, F.map (homOfLE hkm) x = F.map (homOfLE hkm) x') := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{1} (ULift.{1} ℤ))) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  have hh' : ∀ k (x : F.obj k), h (cF.ι.app k x) = cG.ι.app k (α.app k x) := fun k x => by
    rw [← ConcreteCategory.comp_apply, hh, ConcreteCategory.comp_apply]
  refine ⟨fun k y => ?_, fun k x x' hxx => ?_⟩
  · obtain ⟨w, hw⟩ := hb.2 (cG.ι.app k y)
    obtain ⟨m₀, x₀, rfl⟩ := Concrete.isColimit_exists_rep F hF w
    rw [hh'] at hw
    obtain ⟨m, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq G hG _ _ hw.symm
    have hkm : k ≤ m := leOfHom f
    refine ⟨m, hkm, F.map g x₀, ?_⟩
    have n1 := ConcreteCategory.congr_hom (α.naturality g) x₀
    simp only [ConcreteCategory.comp_apply] at n1
    rw [Subsingleton.elim (homOfLE hkm) f, hfg, n1]
  · have h1 : cF.ι.app k x = cF.ι.app k x' := hb.1 (by rw [hh', hh', hxx])
    obtain ⟨m, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq F hF _ _ h1
    have hkm : k ≤ m := leOfHom f
    refine ⟨m, hkm, ?_⟩
    rw [Subsingleton.elim (homOfLE hkm) f, hfg, Subsingleton.elim g f]

open IntegralBar ActionBar

variable {D E : ℕ ⥤ PtSSet.{1}} (α : D ⟶ E)

end PartB

end StableAdams.McDuffSegalGroupCompletion
