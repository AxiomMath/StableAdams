module

public import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# Coherent mapping spaces and the fixed pinched and prism resolutions

For hom simplicial sets in `SSet.{0}`, the universe-generic models `SpU`, `WU` of `Sⁿ₊`, `Wⁿ` are
identified, as cosimplicial objects and compatibly with `ρ`, with the fixed models `S₊ = SPlus` and
`W = WF` of the conventions. Consequently `Map^R_{N_hc C}(x, y) ≅ R_{S₊} C(x, y)` and
`Map_{N_hc C}(x, y) ≅ R_W C(x, y)` for the fixed resolutions, the right pinch is `ρ*`, and both
identifications are natural in enriched functors.
-/

open CategoryTheory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace CoherentMapRes

universe u

open SSet Pinched

/-! ### The fixed and universe-generic models -/

section ImageLemmas

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ] {q : ℕ}

lemma image_image_id (f : α →o β) (g : β →o α) (hgf : ∀ a, g (f a) = a) (F : Flag α q) : (F.image f).image g = F := by
  rw [Flag.image_comp]
  have : g.comp f = OrderHom.id := OrderHom.ext _ _ (funext hgf)
  rw [this, Flag.image_id]

lemma image_image_comm {β' : Type*} [LinearOrder β'] (f : α →o β) (g : β →o γ) (f' : α →o β') (g' : β' →o γ)
    (h : ∀ a, g (f a) = g' (f' a)) (F : Flag α q) : (F.image f).image g = (F.image f').image g' := by
  rw [Flag.image_comp, Flag.image_comp]
  have : g.comp f = g'.comp f' := OrderHom.ext _ _ (funext h)
  rw [this]

end ImageLemmas

/-! ### The fixed right-Hom objects -/

lemma inv_comp_of {C : Type*} [Category C] {A B C' D : C} (e1 : A ≅ B) (e2 : C' ≅ D) (f : A ⟶ C') (g : B ⟶ D)
    (h : f ≫ e2.hom = e1.hom ≫ g) : e1.inv ≫ f = g ≫ e2.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end CoherentMapRes

end StableAdams.SectionedFibrationClassification
