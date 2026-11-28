module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PointedSingular.MappingSpace
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularCubicalEquiv
public import StableAdams.Topology.Compactness.CompactlyGenerated.CompactHausdorff
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial Topology

namespace StableAdams.SectionedFibrationClassification.PointedSingularMapping

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.ProdSimplex
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.ArithmeticFractureSquare.CompactTest
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevel StableAdams.SectionedFibrationClassification.RealizedFreeZeroCounit

variable (K : PointedSSet.{0}) (B : PtCGWH.{0})

noncomputable def famMap {n : ℕ}
    (φ : ((ihom K).obj (sing B)).right.obj (op ⦋n⦌)) :
    K.right ⊗ (Δ[n] : SSet) ⟶ TopCat.toSSet.obj (TopCat.of B) where
  app k := ↾fun p =>
    (φ : (PointedSSet.basedMaps K (sing B)).obj _).1.app k
      (SSet.stdSimplex.objEquiv p.2).op p.1
  naturality k l θ := by
    apply ConcreteCategory.hom_ext
    intro p
    exact ConcreteCategory.congr_hom
      ((φ : (PointedSSet.basedMaps K (sing B)).obj _).1.naturality θ
        (SSet.stdSimplex.objEquiv p.2).op) p.1

noncomputable def famReal {n : ℕ}
    (φ : ((ihom K).obj (sing B)).right.obj (op ⦋n⦌)) :
    |K.right ⊗ (Δ[n] : SSet)| ⟶ TopCat.of B :=
  (sSetTopAdj.homEquiv _ _).symm (famMap K B φ)

theorem famReal_simplex {n k : ℕ}
    (φ : ((ihom K).obj (sing B)).right.obj (op ⦋n⦌))
    (p : (K.right ⊗ (Δ[n] : SSet)).obj (op ⦋k⦌))
    (t : stdSimplex ℝ (Fin (k + 1))) :
    famReal K B φ (simplex p t) =
      ((TopCat.of B).toSSetObjEquivSet _
        ((φ : (PointedSSet.basedMaps K (sing B)).obj _).1.app _
          (SSet.stdSimplex.objEquiv p.2).op p.1)) t := by
  have h := PtSSet.adjunct_apply (famReal K B φ) p t
  rw [famReal, Equiv.apply_symm_apply] at h
  exact h.symm

noncomputable def famFun {n : ℕ}
    (φ : ((ihom K).obj (sing B)).right.obj (op ⦋n⦌)) :
    C(|K.right| × stdSimplex ℝ (Fin (n + 1)), B) :=
  ⟨fun p => famReal K B φ ((productHomeoOfCompact K.right (Δ[n] : SSet)).symm
    (p.1, stdSimplexHomeo n p.2)),
    (famReal K B φ).hom.continuous.comp
      ((productHomeoOfCompact _ _).symm.continuous.comp
        (continuous_fst.prodMk ((stdSimplexHomeo n).continuous.comp continuous_snd)))⟩

theorem famFun_simplex {n k : ℕ}
    (φ : ((ihom K).obj (sing B)).right.obj (op ⦋n⦌))
    (a : K.right.obj (op ⦋k⦌)) (α : ⦋k⦌ ⟶ ⦋n⦌)
    (t : stdSimplex ℝ (Fin (k + 1))) :
    famFun K B φ (simplex a t, stdSimplex.map α.toOrderHom t) =
      ((TopCat.of B).toSSetObjEquivSet _
        ((φ : (PointedSSet.basedMaps K (sing B)).obj _).1.app _ α.op a)) t := by
  have h : (productHomeoOfCompact K.right (Δ[n] : SSet)).symm
      (simplex a t, stdSimplexHomeo n (stdSimplex.map α.toOrderHom t)) =
        simplex (a, SSet.stdSimplex.objEquiv.symm α) t := by
    rw [productHomeoOfCompact_symm_apply, Equiv.symm_apply_eq, coordEquiv_apply]
    erw [coord_simplex]
    exact Prod.ext rfl (simplex_stdSimplex _ _).symm
  change famReal K B φ _ = _
  rw [h]
  erw [famReal_simplex]
  rfl

theorem famFun_point {n : ℕ}
    (φ : ((ihom K).obj (sing B)).right.obj (op ⦋n⦌))
    (t : stdSimplex ℝ (Fin (n + 1))) :
    famFun K B φ (base K, t) = B.pt := by
  have h := famFun_simplex K B φ (K.point (op ⦋n⦌)) (𝟙 ⦋n⦌) t
  rw [simplex_point] at h
  have ht : stdSimplex.map (𝟙 _ : ⦋n⦌ ⟶ ⦋n⦌).toOrderHom t = t := stdSimplex.map_id_apply t
  rw [ht] at h
  erw [PointedSSet.basedMaps_app_point] at h
  exact h

noncomputable def inverseSimplex {n : ℕ}
    (φ : ((ihom K).obj (sing B)).right.obj (op ⦋n⦌)) :
    C(stdSimplex ℝ (Fin (n + 1)), (ihom (realObj K)).obj B) := by
  letI : UCompactlyGeneratedSpace.{0} (stdSimplex ℝ (Fin (n + 1))) :=
    SingEnr.ucg_of_compact_t2 _
  letI : IsGeneratedBy tests.{0} (stdSimplex ℝ (Fin (n + 1))) := PtCGWH.isGeneratedBy_of_ucg _
  exact pointedFamilyEquiv (base K) B.pt
    ⟨⟨fun p => famFun K B φ (WithGeneratedByTopology.equiv p),
      (famFun K B φ).continuous.comp WithGeneratedByTopology.continuous_equiv⟩,
      fun t => famFun_point K B φ t⟩

theorem inverseSimplex_apply {n : ℕ}
    (φ : ((ihom K).obj (sing B)).right.obj (op ⦋n⦌))
    (t : stdSimplex ℝ (Fin (n + 1))) (a : |K.right|) :
    PtCGWH.ev (inverseSimplex K B φ t) a = famFun K B φ (a, t) := rfl

end StableAdams.SectionedFibrationClassification.PointedSingularMapping
