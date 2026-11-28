module

public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import all Mathlib.AlgebraicTopology.TopologicalSimplex
import all Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import all Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import all Mathlib.Analysis.Convex.StdSimplex
import all Mathlib.AlgebraicTopology.SingularSet
import all TauCeti.Topology.PathSpace.Moore
import all Mathlib.Basic.Real.Basic
import all Mathlib.Geometry.Convex.ConvexSpace.Topology
import all Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
import all Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
import all Mathlib.CategoryTheory.Iso
import all Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realized singular maps preserve ordinary homotopies

For arbitrary topological spaces `X Y : TopCat.{u}` (no compact generation assumed) and an
ordinary homotopy `H : f₀ ≃ f₁`, this file builds

* the simplicial cylinder map `cylMap H : Sing X ⊗ Δ[1] ⟶ Sing Y`, the composite
  `Sing X ⊗ Δ[1] → Sing X ⊗ Sing I → Sing (X × I) → Sing Y` of `1 × ρ` (`ρ = toSSetObjI`, the
  adjunct of `|Δ[1]| ≅ I`), the product comparison of `Sing` and `Sing H`, with
  `ι₀ ≫ cylMap H = Sing f₀` and `ι₁ ≫ cylMap H = Sing f₁`;
* the ordinary homotopy `realHomotopy H : |Sing f₀| ≃ |Sing f₁|`, read off from `|cylMap H|`
  through the ordinary-product homeomorphism `|Sing X ⊗ Δ[1]| ≃ₜ |Sing X| × |Δ[1]|` and
  `|Δ[1]| ≅ I`; the ordinary-product homeomorphism has the same underlying coordinate map as the
  CGWH comparison `cgwhProductHomeo`, and kification of `|Sing X| × |Δ[1]|` is the identity
  (`kSpaceHomeo`).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.KanQuillen

universe u

namespace StableAdams.ArithmeticFractureSquare.SingRealHomotopy

/-! ### Comparison with the CGWH product homeomorphism -/

/-- The ordinary-product homeomorphism and the CGWH comparison have the same coordinate map. -/
lemma productHomeoOfCompact_eq_cgwh (K : SSet.{u}) (z : |K ⊗ Δ[1]|) :
    productHomeoOfCompact K Δ[1] z = (cgwhProductHomeo K Δ[1] z : |K| × |(Δ[1] : SSet.{u})|) :=
  rfl

/-! ### The interval -/

/-- The ordinary interval as `|Δ[1]|`, through Mathlib's `|Δ[1]| ≅ TopCat.I`. -/
noncomputable def intervalHomeo : unitInterval ≃ₜ |(Δ[1] : SSet.{u})| :=
  TopCat.I.homeomorph.symm.trans (TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI.{u}.symm)

lemma toTopObjIsoI_endPt_zero :
    SSet.stdSimplex.toTopObjIsoI.{u}.hom (endPt 0) = 0 := by
  unfold endPt
  rw [← SSet.stdSimplex.δ_one_eq_const]
  change ((SSet.toTop.map (SSet.stdSimplex.δ 1)) ≫ SSet.stdSimplex.toTopObjIsoI.hom) _ = _
  apply TopCat.I.ext
  change stdSimplexHomeomorphUnitInterval (⦋1⦌.toTopHomeoSet
      ((SSet.toTop.{u}.map (SSet.stdSimplex.δ 1)) _)) = TopCat.I.homeomorph.{u} 0
  rw [TopCat.I.homeomorph_zero.{u}, ← stdSimplexHomeomorphUnitInterval_zero]
  congr 1
  refine (SimplexCategory.toTopHomeoSet_naturality_apply _ _).trans ?_
  rw [Subsingleton.elim (⦋0⦌.toTopHomeoSet _) (stdSimplex.vertex 0), stdSimplex.map_vertex]
  rfl

lemma toTopObjIsoI_endPt_one :
    SSet.stdSimplex.toTopObjIsoI.{u}.hom (endPt 1) = 1 := by
  unfold endPt
  rw [← SSet.stdSimplex.δ_zero_eq_const]
  change ((SSet.toTop.map (SSet.stdSimplex.δ 0)) ≫ SSet.stdSimplex.toTopObjIsoI.hom) _ = _
  apply TopCat.I.ext
  change stdSimplexHomeomorphUnitInterval (⦋1⦌.toTopHomeoSet
      ((SSet.toTop.{u}.map (SSet.stdSimplex.δ 0)) _)) = TopCat.I.homeomorph.{u} 1
  rw [TopCat.I.homeomorph_one.{u}, ← stdSimplexHomeomorphUnitInterval_one]
  congr 1
  refine (SimplexCategory.toTopHomeoSet_naturality_apply _ _).trans ?_
  rw [Subsingleton.elim (⦋0⦌.toTopHomeoSet _) (stdSimplex.vertex 0), stdSimplex.map_vertex]
  rfl

lemma intervalHomeo_zero : intervalHomeo.{u} 0 = endPt 0 := by
  change SSet.stdSimplex.toTopObjIsoI.{u}.inv (TopCat.I.homeomorph.symm 0) = _
  rw [show TopCat.I.homeomorph.{u}.symm 0 = (0 : TopCat.I.{u}) from rfl,
    ← toTopObjIsoI_endPt_zero]
  exact ConcreteCategory.congr_hom SSet.stdSimplex.toTopObjIsoI.hom_inv_id _

lemma intervalHomeo_one : intervalHomeo.{u} 1 = endPt 1 := by
  change SSet.stdSimplex.toTopObjIsoI.{u}.inv (TopCat.I.homeomorph.symm 1) = _
  rw [show TopCat.I.homeomorph.{u}.symm 1 = (1 : TopCat.I.{u}) from rfl,
    ← toTopObjIsoI_endPt_one]
  exact ConcreteCategory.congr_hom SSet.stdSimplex.toTopObjIsoI.hom_inv_id _

/-! ### The simplicial cylinder map -/

variable {X Y : TopCat.{u}} {f₀ f₁ : X ⟶ Y}

/-- The homotopy as a morphism `X ⊗ I ⟶ Y` of `TopCat` (ordinary product). -/
def homotopyHom (H : ContinuousMap.Homotopy f₀.hom f₁.hom) : X ⊗ TopCat.I.{u} ⟶ Y :=
  TopCat.ofHom ⟨fun p => H (TopCat.I.homeomorph p.2, p.1),
    H.continuous.comp ((TopCat.I.homeomorph.continuous.comp continuous_snd).prodMk
      continuous_fst)⟩

lemma ι₀_homotopyHom (H : ContinuousMap.Homotopy f₀.hom f₁.hom) :
    TopCat.ι₀ ≫ homotopyHom H = f₀ := by
  ext x
  change H (TopCat.I.homeomorph.{u} 0, x) = f₀ x
  rw [TopCat.I.homeomorph_zero.{u}]
  exact H.apply_zero x

lemma ι₁_homotopyHom (H : ContinuousMap.Homotopy f₀.hom f₁.hom) :
    TopCat.ι₁ ≫ homotopyHom H = f₁ := by
  ext x
  change H (TopCat.I.homeomorph.{u} 1, x) = f₁ x
  rw [TopCat.I.homeomorph_one.{u}]
  exact H.apply_one x

/-- The simplicial cylinder map `Sing X ⊗ Δ[1] → Sing X ⊗ Sing I → Sing (X × I) → Sing Y`. -/
noncomputable def cylMap (H : ContinuousMap.Homotopy f₀.hom f₁.hom) :
    TopCat.toSSet.obj X ⊗ Δ[1] ⟶ TopCat.toSSet.obj Y :=
  TopCat.toSSet.obj X ◁ SSet.stdSimplex.toSSetObjI ≫
    Functor.LaxMonoidal.μ TopCat.toSSet X TopCat.I ≫ TopCat.toSSet.map (homotopyHom H)

theorem ι₀_cylMap (H : ContinuousMap.Homotopy f₀.hom f₁.hom) :
    SSet.ι₀ ≫ cylMap H = TopCat.toSSet.map f₀ := by
  rw [cylMap, SSet.stdSimplex.ι₀_whiskerLeft_toSSetObjI_μ_assoc, ← Functor.map_comp,
    ι₀_homotopyHom]

theorem ι₁_cylMap (H : ContinuousMap.Homotopy f₀.hom f₁.hom) :
    SSet.ι₁ ≫ cylMap H = TopCat.toSSet.map f₁ := by
  rw [cylMap, SSet.stdSimplex.ι₁_whiskerLeft_toSSetObjI_μ_assoc, ← Functor.map_comp,
    ι₁_homotopyHom]

/-! ### The realized ordinary homotopy -/

/-- `(productHomeoOfCompact).symm (x, endPt i)` is the realized end inclusion. -/
lemma productHomeo_symm_endPt (K : SSet.{u}) (i : Fin 2) (x : |K|) :
    (productHomeoOfCompact K Δ[1]).symm (x, endPt i) =
      SSet.toTop.map (lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm i))) x := by
  rw [Homeomorph.symm_apply_eq, productHomeo_toTop_lift]

/-- **The ordinary homotopy `|Sing f₀| ≃ |Sing f₁|`** obtained by realizing the cylinder map. -/
noncomputable def realHomotopy (H : ContinuousMap.Homotopy f₀.hom f₁.hom) :
    ContinuousMap.Homotopy (SSet.toTop.map (TopCat.toSSet.map f₀)).hom
      (SSet.toTop.map (TopCat.toSSet.map f₁)).hom where
  toFun p := SSet.toTop.map (cylMap H)
    ((productHomeoOfCompact (TopCat.toSSet.obj X) Δ[1]).symm (p.2, intervalHomeo p.1))
  continuous_toFun := (SSet.toTop.map (cylMap H)).hom.continuous.comp
    ((productHomeoOfCompact _ _).symm.continuous.comp
      (continuous_snd.prodMk (intervalHomeo.continuous.comp continuous_fst)))
  map_zero_left x := by
    change SSet.toTop.map (cylMap H) ((productHomeoOfCompact _ Δ[1]).symm
      (x, intervalHomeo 0)) = _
    rw [intervalHomeo_zero, productHomeo_symm_endPt, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp]
    exact congrArg (fun g => (SSet.toTop.map g) x) (ι₀_cylMap H)
  map_one_left x := by
    change SSet.toTop.map (cylMap H) ((productHomeoOfCompact _ Δ[1]).symm
      (x, intervalHomeo 1)) = _
    rw [intervalHomeo_one, productHomeo_symm_endPt, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp]
    exact congrArg (fun g => (SSet.toTop.map g) x) (ι₁_cylMap H)

/-- Formula for the realized homotopy. -/
lemma realHomotopy_apply (H : ContinuousMap.Homotopy f₀.hom f₁.hom) (t : unitInterval)
    (z : |TopCat.toSSet.obj X|) :
    realHomotopy H (t, z) = SSet.toTop.map (cylMap H)
      ((productHomeoOfCompact (TopCat.toSSet.obj X) Δ[1]).symm (z, intervalHomeo t)) :=
  rfl

end StableAdams.ArithmeticFractureSquare.SingRealHomotopy
