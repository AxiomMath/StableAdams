module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.ModelCategory.CosimplicialFrame.LatchingMono
public import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Auxiliary lemmas on flags and latching objects

Flags in a subsingleton order are unique (`flag_subsingleton`), and so are prism pairs
`WPair 0 q`. A map of
`SimplexCategory` whose values lie in the image of an injective map factors through it
(`factor_thru_mono`), and the objects `LatchMono.LObj n` are injective maps (`latch_inj`).
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

namespace PinchedKan

open SSet StableAdams.GammaSpaceHomotopyTheory Pinched Frame

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

instance flag_subsingleton {α : Type*} [LinearOrder α] [Subsingleton α] (q : ℕ) : Subsingleton (Flag α q) :=
  ⟨fun F G => by
    have hr : F.r = G.r := Subsingleton.elim _ _
    refine Pinched.Flag.ext' (funext fun t => Finset.ext fun x => ?_)
    obtain rfl : x = F.r := Subsingleton.elim _ _
    exact ⟨fun _ => hr ▸ G.r_mem t, fun _ => F.r_mem t⟩⟩

instance (q : ℕ) : Subsingleton (WPair 0 q) :=
  ⟨fun a b => WPair.ext' (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

variable (K : SSet.{0})

/-! ### Factorization through monomorphisms of `SimplexCategory` -/

lemma factor_thru_mono {A B C : SimplexCategory} (m : B ⟶ C) (hm : Function.Injective m.toOrderHom) (p : A ⟶ C)
    (h : ∀ t, ∃ s, m.toOrderHom s = p.toOrderHom t) : ∃ g : A ⟶ B, g ≫ m = p := by
  choose g hg using h
  have hsm := m.toOrderHom.monotone.strictMono_of_injective hm
  refine ⟨SimplexCategory.Hom.mk ⟨g, fun t t' htt => hsm.le_iff_le.1 ?_⟩, ?_⟩
  · rw [hg, hg]; exact p.toOrderHom.monotone htt
  · ext t : 3; exact hg t

lemma latch_inj {n : ℕ} (a : LatchMono.LObj n) : Function.Injective a.hom.toOrderHom :=
  SimplexCategory.mono_iff_injective.1 a.dir

end PinchedKan

end StableAdams.SectionedFibrationClassification
