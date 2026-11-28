module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.SimplexProduct
import Mathlib.CategoryTheory.Limits.Presheaf
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The coordinate map `|K × M| → |K| × |M|` is bijective

A natural transformation between colimit-preserving functors `SSet ⥤ Type` that is an
isomorphism on every standard simplex is an isomorphism, since every simplicial set is the colimit
of its simplices. The underlying set of `|K × M|` preserves colimits in `M` (products of
simplicial sets and realization are left adjoints), as does `|K| × |M|` (products of types are
left adjoints). The prism comparison then gives bijectivity of the coordinate map for all `K, M`.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace ProdSimplex

/-- Density: a natural transformation between colimit-preserving functors from simplicial sets
to types which is an isomorphism on standard simplices is an isomorphism. -/
lemma isIso_of_isIso_stdSimplex {F G : SSet.{u} ⥤ Type u} [PreservesColimitsOfSize.{0, u} F]
    [PreservesColimitsOfSize.{0, u} G] (α : F ⟶ G)
    (h : ∀ n : SimplexCategory, IsIso (α.app (SSet.stdSimplex.obj n))) (K : SSet.{u}) :
    IsIso (α.app K) := by
  let c := Presheaf.coconeOfRepresentable.{u} K
  let hc : IsColimit c := Presheaf.colimitOfRepresentable.{u} K
  let hF := isColimitOfPreserves F hc
  let hG := isColimitOfPreserves G hc
  let w : Presheaf.functorToRepresentables.{u} K ⋙ F ≅
      Presheaf.functorToRepresentables.{u} K ⋙ G :=
    NatIso.ofComponents (fun j => @asIso _ _ _ _ (α.app (SSet.stdSimplex.obj j.unop.1.unop))
      (h j.unop.1.unop)) (fun f => α.naturality _)
  have : α.app K = (hF.coconePointsIsoOfNatIso hG w).hom := by
    apply hF.hom_ext
    intro j
    have := IsColimit.comp_coconePointsIsoOfNatIso_hom hF hG w j
    refine Eq.trans ?_ this.symm
    change F.map (c.ι.app j) ≫ α.app K = α.app (SSet.stdSimplex.obj j.unop.1.unop) ≫
      G.map (c.ι.app j)
    exact (α.naturality (c.ι.app j))
  rw [this]
  exact Iso.isIso_hom _

/-- The underlying-set functor of realization. -/
noncomputable abbrev R : SSet.{u} ⥤ Type u := SSet.toTop ⋙ forget TopCat

/-- The coordinate maps as a natural transformation in the second variable. -/
noncomputable def coordNat (K : SSet.{u}) : tensorLeft K ⋙ R ⟶ R ⋙ tensorLeft (R.obj K) where
  app M := TypeCat.ofHom (coord K M)
  naturality M M' f := by
    ext z
    change coord K M' (SSet.toTop.map (K ◁ f) z) =
      (z |> SSet.toTop.map (CartesianMonoidalCategory.fst K M),
        SSet.toTop.map f (SSet.toTop.map (CartesianMonoidalCategory.snd K M) z))
    unfold coord
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    simp

/-- Bijectivity in the second variable propagates from standard simplices to all `M`. -/
lemma coord_bijective_of_stdSimplex (K : SSet.{u})
    (h : ∀ q : ℕ, Function.Bijective (coord K (Δ[q] : SSet.{u}))) (M : SSet.{u}) :
    Function.Bijective (coord K M) := by
  have := isIso_of_isIso_stdSimplex (coordNat K) (fun n => by
    obtain ⟨q⟩ := n
    exact (isIso_iff_bijective _).2 (h q)) M
  exact (isIso_iff_bijective _).1 this

/-- The coordinate maps commute with the symmetry. -/
lemma coord_braiding (K M : SSet.{u}) (z : |K ⊗ M|) :
    coord M K (SSet.toTop.map (β_ K M).hom z) = (coord K M z).swap := by
  unfold coord
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp]
  simp

lemma coord_bijective_swap {K M : SSet.{u}} (h : Function.Bijective (coord K M)) :
    Function.Bijective (coord M K) := by
  have e : coord M K = Prod.swap ∘ coord K M ∘ (SSet.toTop.map (β_ M K).hom) := by
    funext z
    have := coord_braiding K M (SSet.toTop.map (β_ M K).hom z)
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, SymmetricCategory.symmetry,
      CategoryTheory.Functor.map_id] at this
    simp only [Function.comp_apply]
    rw [← this]
    rfl
  rw [e]
  refine Prod.swap_bijective.comp (h.comp ?_)
  exact (TopCat.homeoOfIso (SSet.toTop.mapIso (β_ M K))).bijective

/-- **The coordinate map `|K × M| → |K| × |M|` is a bijection** for all simplicial sets. -/
theorem coord_bijective_all (K M : SSet.{u}) : Function.Bijective (coord K M) := by
  have h1 : ∀ p : ℕ, ∀ M : SSet.{u}, Function.Bijective (coord (Δ[p] : SSet.{u}) M) :=
    fun p => coord_bijective_of_stdSimplex _ fun q => coord_bijective
  have h2 : ∀ M : SSet.{u}, ∀ p : ℕ, Function.Bijective (coord M (Δ[p] : SSet.{u})) :=
    fun M p => coord_bijective_swap (h1 p M)
  exact coord_bijective_of_stdSimplex K (h2 K) M

end ProdSimplex

end StableAdams.GammaSpaceHomotopyTheory
