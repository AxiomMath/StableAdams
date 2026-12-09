module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.SingularNerve
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Bisimplicial.LevelwiseSingular
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton.Stages
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.Basic
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Latching.WellPointedMonoidBar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The singular-diagonal comparison and bar applications

* **`singular_diagonal_comparison`**: for a simplicial CGWH space `Z` whose categorical latching
  maps have the ordinary HEP (`IsProperSimplicialSpace`), the actual natural forward map
  `q_Z : L_b diag(R_b Z) → Q(Z)`, `[σ, t] ↦ [σ(t), t]`, is a weak homotopy equivalence; it factors
  as the double-coend homeomorphism `d` followed by `E_Z = Q(ε) ∘ (Q W ≅ T K)⁻¹`, and `Q(Z)` is the
  CGWH realization (`Q Z` is CGWH and `Q_k Z ≃ₜ Q Z`). Naturality: `qZ_natural`.
* **Bars of a well-pointed monoid** (unit inclusion closed HEP): the singular bar is
  `StableAdams.SectionedFibrationClassification.ContArrowCat.singNerve` (`singNerve_eq_diag`), and
  `actionBar_comparison` is the comparison for the action-category bar `B(X, G, *)`.
* **Naturality** for equivariant maps and monoid homomorphisms: `barFunctor` (an internal functor
  of two-sided categories, with coordinates `ofLevel₂_barFunctor`).
-/

noncomputable section

open CategoryTheory Opposite Topology Set Simplicial StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CompactTest
open StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero

universe u

namespace StableAdams.SimplicialSpaceRealization

namespace BarSingular

open BarLatch

/-! ### The general comparison -/

section General

variable {Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} (hZ : IsCGWHSimplicial Z)

variable (hP : IsProperSimplicialSpace Z)

include hZ hP in
/-- **The singular-diagonal comparison.** -/
theorem singular_diagonal_comparison :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (qZ Z) ∧
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (EZ Z) ∧
    (∀ {n : ℕ} (σ : (diag.obj (singBis Z)) _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))),
      qZ Z (simplex σ t) =
        mk ⦋n⦌ ((Z.obj (op ⦋n⦌)).toSSetObjEquivSet (op ⦋n⦌) σ t)
          ((SimplexCategory.toTopSet ⦋n⦌).symm t : Δ.{u} ⦋n⦌)) ∧
    (∀ x, qZ Z x = EZ Z (dHomeo (singBis Z) x)) ∧
    IsCGWH (Q Z) ∧ Nonempty (Qk Z ≃ₜ Q Z) :=
  ⟨isWeak_qZ hZ hP, isWeak_EZ hZ hP, fun σ t => qZ_simplex σ t, fun _ => rfl, cgwh_Q hZ hP,
    ⟨qkHomeo hZ hP⟩⟩

end General

/-! ### Internal functors of two-sided categories -/

section Functor

variable {X G Y X' G' Y' : Type u} [TopologicalSpace X] [TopologicalSpace G] [TopologicalSpace Y]
  [Monoid G] [TopologicalSpace X'] [TopologicalSpace G'] [TopologicalSpace Y'] [Monoid G']
  (α : ContRightAction X G) (β : ContLeftAction G Y)
  (α' : ContRightAction X' G') (β' : ContLeftAction G' Y')

theorem continuous_kspace_map {P P' : Type u} [TopologicalSpace P] [TopologicalSpace P']
    {f : P → P'} (hf : Continuous f) :
    Continuous fun p : KSpace P => (show KSpace P' from f (show P from p)) :=
  (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace P) P' _).1 (hf.comp continuous_kspace_val)

/-- **The internal functor of an equivariant map along a monoid homomorphism.** -/
def barFunctor (fX : C(X, X')) (fG : G →* G') (hfG : Continuous fG) (fY : C(Y, Y'))
    (hX : ∀ x g, fX (α.act x g) = α'.act (fX x) (fG g))
    (hY : ∀ g y, fY (β.act g y) = β'.act (fG g) (fY y)) :
    ContArrowFunctor (α.twoSidedCat β) (α'.twoSidedCat β') where
  obMap o := show X' × Y' from (fX (show X × Y from o).1, fY (show X × Y from o).2)
  morMap m := show X' × (G' × Y') from
    (fX (show X × (G × Y) from m).1, fG (show X × (G × Y) from m).2.1,
      fY (show X × (G × Y) from m).2.2)
  continuous_obMap := continuous_kspace_map (fX.continuous.prodMap fY.continuous)
  continuous_morMap := continuous_kspace_map
    (fX.continuous.prodMap (hfG.prodMap fY.continuous))
  src_morMap m := by
    change ((fX (show X × (G × Y) from m).1, β'.act (fG _) (fY _)) : X' × Y') = (fX _, fY (β.act _ _))
    rw [hY]
    rfl
  tgt_morMap m := by
    change ((α'.act (fX (show X × (G × Y) from m).1) (fG _), fY _) : X' × Y') = (fX (α.act _ _), fY _)
    rw [hX]
    rfl
  morMap_ident o := by
    change ((fX (show X × Y from o).1, fG 1, fY (show X × Y from o).2) : X' × (G' × Y')) =
      (fX _, 1, fY _)
    rw [map_one]
  morMap_comp f g h := by
    change ((fX (show X × (G × Y) from f).1, fG (_ * _), fY _) : X' × (G' × Y')) =
      (fX _, fG _ * fG _, fY _)
    rw [map_mul]
    rfl

variable (fX : C(X, X')) (fG : G →* G') (hfG : Continuous fG) (fY : C(Y, Y'))
  (hX : ∀ x g, fX (α.act x g) = α'.act (fX x) (fG g))
  (hY : ∀ g y, fY (β.act g y) = β'.act (fG g) (fY y))

/-- **Coordinates of the induced bar map**: `(x, g, y) ↦ (f x, f ∘ g, f y)`. -/
theorem ofLevel₂_barFunctor {n : ℕ} (F : (α.twoSidedCat β).Level n) :
    α'.ofLevel₂ β' ((barFunctor α β α' β' fX fG hfG fY hX hY).levelMap n F) =
      (fX (α.ofLevel₂ β F).1, fun i => fG ((α.ofLevel₂ β F).2.1 i), fY (α.ofLevel₂ β F).2.2) := rfl

end Functor

/-! ### Bars of a well-pointed monoid -/

section Bars

variable {X G Y : Type u} [TopologicalSpace X] [TopologicalSpace G] [TopologicalSpace Y] [Monoid G]
  (α : ContRightAction X G) (β : ContLeftAction G Y)

/-- **The singular bar is the diagonal of `R_b` of the bar.** -/
theorem singNerve_eq_diag (C : ContArrowCat.{u}) : C.singNerve = diag.obj (singBis C.internalNerve) :=
  rfl

variable (hu : IsClosedHEP.{u} ({1} : Set G))

include hu in
/-- The comparison for the action-category bar `B(X, G, *)`. -/
theorem actionBar_comparison :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (qZ α.actionCat.internalNerve) :=
  isWeak_qZ (isCGWHSimplicial_nerve _) (isProper_actionBar α hu)

end Bars

end BarSingular

end StableAdams.SimplicialSpaceRealization
