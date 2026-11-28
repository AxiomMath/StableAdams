module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.IsLimit
public import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Topology.Category.TopCat.Limits.Basic

@[expose] public section

/-!
# Closed embeddings into directed colimits in `TopCat`

`Tau.isClosedEmbedding_ι_of_isColimit`: if all transition maps of a directed diagram in `TopCat`
are closed embeddings, so are the maps to its colimit.

Adapted from Tau Ceti (Apache 2.0, The Tau Ceti contributors), revision `da4d8dc`.
-/

open CategoryTheory Limits MorphismProperty Topology
  unitInterval

universe w u v

namespace StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel



/-! ### Closed embeddings in `TopCat` -/

namespace Tau

/-- Adapted from `TauCeti.TopCat.injective_ι_of_isColimit`. -/
theorem injective_ι_of_isColimit {J : Type w} [Preorder J] [IsDirectedOrder J]
    {F : J ⥤ TopCat.{u}} (hF : ∀ ⦃i j : J⦄ (hij : i ≤ j), Function.Injective (F.map (homOfLE hij)))
    {c : Cocone F} (hc : IsColimit c) (i : J) : Function.Injective (c.ι.app i) := fun x y h ↦ by
  have : Nonempty J := ⟨i⟩
  obtain ⟨k, g, hk⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff' (isColimitOfPreserves (forget TopCat) hc) x y).1 h
  exact hF (leOfHom g) hk

/-- Adapted from `TauCeti.TopCat.isClosedEmbedding_ι_of_isColimit`: if all transition maps of a
directed diagram in `TopCat` are closed embeddings, so are the maps to its colimit. -/
theorem isClosedEmbedding_ι_of_isColimit {J : Type w} [Preorder J] [IsDirectedOrder J]
    {F : J ⥤ TopCat.{u}}
    (hF : ∀ ⦃i j : J⦄ (hij : i ≤ j), IsClosedEmbedding (F.map (homOfLE hij)))
    {c : Cocone F} (hc : IsColimit c) (i : J) : IsClosedEmbedding (c.ι.app i) := by
  have hinj := injective_ι_of_isColimit (fun _ _ hij ↦ (hF hij).injective) hc
  refine .of_continuous_injective_isClosedMap (c.ι.app i).hom.continuous (hinj i) fun Z hZ ↦ ?_
  rw [TopCat.isClosed_iff_of_isColimit _ hc]
  intro k
  obtain ⟨m, him, hkm⟩ := exists_ge_ge i k
  have hpre : c.ι.app k ⁻¹' (c.ι.app i '' Z) =
      F.map (homOfLE hkm) ⁻¹' (F.map (homOfLE him) '' Z) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, ← c.w (homOfLE him), ← c.w (homOfLE hkm),
      ConcreteCategory.comp_apply, (hinj m).eq_iff]
  rw [hpre]
  exact ((hF him).isClosedMap _ hZ).preimage (F.map _).hom.continuous



variable {A E B : TopCat.{u}}

end Tau



end StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel
