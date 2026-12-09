module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.FiberVanishing
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.UnderlyingKanComplex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the bottom row of the simplicial Serre spectral sequence

For a commutative square of Kan fibrations `p : X ⟶ Y`, `p' : X' ⟶ Y'` of simplicial sets, with
maps `φ : X ⟶ X'` and `g : Y ⟶ Y'`:

* `bottomRow_natural`: the bottom-row maps `E²_{m,0} ⟶ H_m` of `p` and of `p'` intertwine the map
  of second pages induced by the square with `g_* : H_m(Y; R) ⟶ H_m(Y'; R)`;
* `surjective_Emap_one_diag`: if every fibre of `p` and of `p'` has `H_0 = R`, the map of second
  pages on the bottom row `E²_{m,0}` is onto as soon as `g` is onto on `H_m`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.SerreSS StableAdams.ArithmeticFractureSquare.SimplicialFiltration

local notation "UM" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

variable (R : Type u) [CommRing R]

/-! ### The bottom row -/

section Bottom

variable {X Y X' Y' : SSet.{u}} (p : X ⟶ Y) [Fibration p] (p' : X' ⟶ Y') [Fibration p']
  (φ : X ⟶ X') (g : Y ⟶ Y') (w : φ ≫ p' = p ≫ g)

lemma cycle_of_mem_Zr_id {m : ℕ} {y : (Y.normalizedChainComplex (ModuleCat.of R R)).X m}
    (hy : y ∈ Zr (baseFiltration (𝟙 Y) R) (1 + 1) (m : ℤ) m) :
    dO (Y.normalizedChainComplex (ModuleCat.of R R)) m y = 0 := by
  have h := hy.2
  rcases m with _ | m
  · exact dO_zero _ y
  · rw [SetLike.mem_coe, Submodule.mem_comap] at h
    change _ ∈ filtration (𝟙 Y) R _ _ at h
    rw [filtration_id_eq_bot R (by push_cast; omega)] at h
    exact h

omit [Fibration p] [Fibration p'] in
lemma bottomRow_natural (m : ℕ)
    (e : E (baseFiltration p R) 1 (m : ℤ) m) :
    (projHom R p').bottomRowMap (baseFiltration_firstQuadrant _ R) (rowConcentrated_id R) m
        ((baseFilteredHom R p p' φ g w).Emap 1 m m e) =
      hcMap (normalizedChainComplexMap g (ModuleCat.of R R)) m
        ((projHom R p).bottomRowMap (baseFiltration_firstQuadrant _ R) (rowConcentrated_id R) m e) := by
  obtain ⟨x, hx, rfl⟩ := mkE_surjective _ e
  rw [FilteredHom.bottomRowMap, LinearMap.comp_apply, FilteredHom.Emap_mkE, FilteredHom.Emap_mkE,
    FilteredHom.bottomRowMap, LinearMap.comp_apply, FilteredHom.Emap_mkE]
  have hy := (projHom R p).mem_Zr hx
  have hy' := (projHom R p').mem_Zr ((baseFilteredHom R p p' φ g w).mem_Zr hx)
  have hc := cycle_of_mem_Zr_id R hy
  have hc' := cycle_of_mem_Zr_id R hy'
  have e1 := rowEquiv_mkE (baseFiltration_firstQuadrant (𝟙 Y) R) (rowConcentrated_id R) _ hy.1 hc
  have e2 := rowEquiv_mkE (baseFiltration_firstQuadrant (𝟙 Y') R) (rowConcentrated_id R) _ hy'.1 hc'
  change (rowEquiv _ _ m) (mkE _ _ hy') = hcMap _ m ((rowEquiv _ _ m) (mkE _ _ hy))
  rw [e1, e2, hcMap_hcls]
  have hchain : ((projHom R p').φ.f m).hom (((baseFilteredHom R p p' φ g w).φ.f m).hom x) =
      ((normalizedChainComplexMap g (ModuleCat.of R R)).f m).hom (((projHom R p).φ.f m).hom x) := by
    change ((normalizedChainComplexMap φ (ModuleCat.of R R) ≫
        normalizedChainComplexMap p' (ModuleCat.of R R)).f m).hom x =
      ((normalizedChainComplexMap p (ModuleCat.of R R) ≫
        normalizedChainComplexMap g (ModuleCat.of R R)).f m).hom x
    rw [← normalizedChainComplexMap_comp', ← normalizedChainComplexMap_comp', w]
  unfold hcls
  congr 1
  exact Subtype.ext hchain

/-- **Bottom-row surjectivity**: for fibrations with connected fibres, `E²_{m,0}(p) ⟶ E²_{m,0}(p')`
is onto when the base map is onto on `H_m`. -/
theorem surjective_Emap_one_diag (hF : ∀ y, IsIso (εN R (fibre p y : SSet.{u})))
    (hF' : ∀ y', IsIso (εN R (fibre p' y' : SSet.{u}))) (m : ℕ)
    (hg : Function.Surjective (hcMap (normalizedChainComplexMap g (ModuleCat.of R R)) m)) :
    Function.Surjective ((baseFilteredHom R p p' φ g w).Emap 1 m m) := by
  intro e'
  have hb := projBottomRow_bijective R p hF m
  have hb' := projBottomRow_bijective R p' hF' m
  obtain ⟨h, hh⟩ := hg ((projHom R p').bottomRowMap (baseFiltration_firstQuadrant _ R)
    (rowConcentrated_id R) m e')
  obtain ⟨e, rfl⟩ := hb.2 h
  refine ⟨e, hb'.1 ?_⟩
  rw [bottomRow_natural R p p' φ g w m e, hh]

end Bottom

end StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence
