module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PointedSingular.MappingSpaceInverse
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial Topology

namespace StableAdams.SectionedFibrationClassification.PointedSingularMapping

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.ProdSimplex
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevel StableAdams.SectionedFibrationClassification.RealizedFreeZeroCounit

variable (K : PointedSSet.{0}) (B : PtCGWH.{0})

noncomputable def inverseElem {n : ℕ}
    (φ : ((ihom K).obj (sing B)).right.obj (op ⦋n⦌)) :
    (sing ((ihom (realObj K)).obj B)).right.obj (op ⦋n⦌) :=
  ((TopCat.of ((ihom (realObj K)).obj B)).toSSetObjEquivSet _).symm (inverseSimplex K B φ)

theorem mapping_inverse {n : ℕ}
    (φ : ((ihom K).obj (sing B)).right.obj (op ⦋n⦌)) :
    (mapping K B).right.app _ (inverseElem K B φ) = φ := by
  apply PointedSSet.ihom_obj_right_ext
  intro m f a
  obtain ⟨⟨m⟩⟩ := m
  apply ((TopCat.of B).toSSetObjEquivSet _).injective
  ext t
  rw [mapping_apply]
  change PtCGWH.ev (inverseSimplex K B φ (stdSimplex.map f.unop.toOrderHom t))
    (simplex a t) = _
  rw [inverseSimplex_apply, famFun_simplex]
  simp only [Quiver.Hom.op_unop]

theorem inverse_mapping {n : ℕ}
    (g : (sing ((ihom (realObj K)).obj B)).right.obj (op ⦋n⦌)) :
    inverseElem K B ((mapping K B).right.app _ g) = g := by
  apply ((TopCat.of ((ihom (realObj K)).obj B)).toSSetObjEquivSet _).injective
  change inverseSimplex K B ((mapping K B).right.app _ g) =
    ((TopCat.of ((ihom (realObj K)).obj B)).toSSetObjEquivSet _ g)
  ext t
  apply PtCGWH.mapStar_hom_ext
  intro a
  erw [inverseSimplex_apply]
  change famReal K B ((mapping K B).right.app _ g)
    ((productHomeoOfCompact K.right (Δ[n] : SSet)).symm (a, stdSimplexHomeo n t)) = _
  obtain ⟨k, p, u, hp⟩ := exists_simplex
    ((productHomeoOfCompact K.right (Δ[n] : SSet)).symm (a, stdSimplexHomeo n t))
  rw [← hp, famReal_simplex, mapping_apply]
  have hc := congrArg (coord K.right (Δ[n] : SSet)) hp
  rw [coord_simplex, ← coordEquiv_apply, productHomeoOfCompact_symm_apply,
    Equiv.apply_symm_apply] at hc
  have h1 : simplex p.1 u = a := congrArg Prod.fst hc
  have h2 : stdSimplex.map (SSet.stdSimplex.objEquiv p.2).toOrderHom u = t := by
    apply (stdSimplexHomeo n).injective
    exact (simplex_stdSimplex p.2 u).symm.trans (congrArg Prod.snd hc)
  simp only [Quiver.Hom.unop_op]
  erw [h1, h2]

theorem mapping_bijective (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((mapping K B).right.app n) := by
  obtain ⟨⟨n⟩⟩ := n
  exact ⟨Function.LeftInverse.injective (inverse_mapping K B),
    Function.RightInverse.surjective (mapping_inverse K B)⟩

instance : IsIso (mapping K B).right := by
  have : ∀ n, IsIso ((mapping K B).right.app n) := fun n =>
    (CategoryTheory.isIso_iff_bijective _).2 (mapping_bijective K B n)
  exact NatIso.isIso_of_isIso_app _

noncomputable def mappingIso :
    sing ((ihom (realObj K)).obj B) ≅ (ihom K).obj (sing B) :=
  Under.isoMk (asIso (mapping K B).right) (Under.w (mapping K B))

end StableAdams.SectionedFibrationClassification.PointedSingularMapping
