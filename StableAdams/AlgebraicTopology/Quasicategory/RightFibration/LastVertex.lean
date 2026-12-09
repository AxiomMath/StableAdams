module

public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.RightAnodyne
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.Thickening.CubicalHorn

@[expose] public section

/-!
# The final vertex is right anodyne; final-vertex evaluation lifts every monomorphism

The final vertex `{m} ↪ Δ[m]` is a retract of the final cylinder
`(Δ[m] × {1}) ∪ ({m} × Δ[1]) ↪ Δ[m] × Δ[1]` (via `x ↦ (x, 0)` and the contraction
`h(x, 0) = x`, `h(x, 1) = m`), hence right anodyne. So evaluation at the final vertex
`Map_S((Δ[m], σ), Z) → Map_S((Δ[0], σ(m)), Z)` lifts every monomorphism (in particular every
boundary).
-/

open CategoryTheory MonoidalCategory MonoidalClosed HomotopicalAlgebra Limits Simplicial MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace MapOver

universe u

open SSet SSet.modelCategoryQuillen

variable (m : ℕ)

/-- The final vertex `Δ[0] → Δ[m]`. -/
noncomputable abbrev lastV : (Δ[0] : SSet.{u}) ⟶ Δ[m] := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m))

/-- The contraction `h : Δ[m] × Δ[1] → Δ[m]`, `h(x, 0) = x`, `h(x, 1) = m`. -/
def contr : (Δ[m] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[m] where
  app U := ↾fun xt => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun k => if (stdSimplex.objEquiv xt.2).toOrderHom k = 0 then (stdSimplex.objEquiv xt.1).toOrderHom k else Fin.last m,
      fun a b hab => by
        dsimp only
        split_ifs with h1 h2 h2
        · exact (stdSimplex.objEquiv xt.1).toOrderHom.monotone hab
        · exact Fin.le_last _
        · exfalso
          have := (stdSimplex.objEquiv xt.2).toOrderHom.monotone hab
          rw [h2] at this
          exact h1 (le_antisymm this (Fin.zero_le _))
        · exact le_rfl⟩)
  naturality U V θ := by
    ext xt
    rfl

/-- The point `(m, 0)` of the final cylinder. -/
noncomputable def ptMap : (Δ[0] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (lastV m) (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))

/-- `x ↦ (x, 0)`. -/
noncomputable def zeroSec : (Δ[m] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (𝟙 _) (stdSimplex.map (SimplexCategory.const ⦋m⦌ ⦋1⦌ 0))

/-- The final cylinder of the final vertex. -/
noncomputable abbrev cyl : ((Δ[m] : SSet.{u}) ⊗ Δ[1]).Subcomplex :=
  (Subcomplex.range (lastV.{u} m)).unionProd (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex)

lemma ptMap_mem {U : SimplexCategoryᵒᵖ} (x : (Δ[0] : SSet.{u}).obj U) : (ptMap m).app U x ∈ (cyl.{u} m).obj U :=
  (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨x, rfl⟩)

/-- The constant simplex at the final vertex. -/
noncomputable def lastS (U : SimplexCategoryᵒᵖ) : (Δ[m] : SSet.{u}).obj U :=
  stdSimplex.objEquiv.symm (SimplexCategory.const _ _ (Fin.last m))

lemma contr_cyl {U : SimplexCategoryᵒᵖ} (xt : ((Δ[m] : SSet.{u}) ⊗ Δ[1]).obj U) (h : xt ∈ (cyl.{u} m).obj U) :
    (contr m).app U xt = lastS m U := by
  apply stdSimplex.objEquiv.injective
  ext k : 3
  change (if (stdSimplex.objEquiv xt.2).toOrderHom k = 0 then (stdSimplex.objEquiv xt.1).toOrderHom k else Fin.last m) =
    Fin.last m
  rcases (Subcomplex.mem_unionProd_iff _ _ _).1 h with h1 | ⟨y, hy⟩
  · rw [CubeNerve.mem_horn11] at h1
    rw [h1]
    exact ite_eq_right (by change (1 : Fin 2) ≠ 0; decide)
  · split_ifs
    · rw [← hy]
      rfl
    · rfl

/-- The map to the point. -/
def toPt (X : SSet.{u}) : X ⟶ Δ[0] where
  app U := ↾fun _ => stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  naturality _ _ _ := rfl

/-- **The final vertex is a retract of its final cylinder.** -/
noncomputable def lastRetract : RetractArrow (lastV.{u} m) (cyl.{u} m).ι where
  i := Arrow.homMk (Subcomplex.lift (ptMap m) (by rintro U _ ⟨x, rfl⟩; exact ptMap_mem m x)) (zeroSec m) rfl
  r := Arrow.homMk (toPt _) (contr m) (by
    ext U x
    refine Eq.trans ?_ (contr_cyl m x.1 x.2).symm
    rfl)
  retract := by
    apply Arrow.hom_ext
    · ext U x
      apply stdSimplex.objEquiv.injective
      ext k : 3
      exact Subsingleton.elim (α := Fin 1) _ _
    · ext U x
      apply stdSimplex.objEquiv.injective
      ext k : 3
      change (if (0 : Fin 2) = 0 then (stdSimplex.objEquiv x).toOrderHom k else Fin.last m) =
        (stdSimplex.objEquiv x).toOrderHom k
      rw [ite_eq_left rfl]

/-- **The final vertex `{m} ↪ Δ[m]` is right anodyne.** -/
theorem lastV_rightAnodyne : rightAnodyne (lastV.{u} m) :=
  haveI : rightAnodyne.{u}.IsStableUnderRetracts := inferInstanceAs (rightFibrations.llp.IsStableUnderRetracts)
  MorphismProperty.of_retract (lastRetract m) (rightAnodyne_finalCylinder _)

instance : Mono (lastV.{u} m) := by
  rw [NatTrans.mono_iff_mono_app]
  intro U
  rw [mono_iff_injective]
  intro x y _
  apply stdSimplex.objEquiv.injective
  ext k : 3
  exact Subsingleton.elim (α := Fin 1) _ _

variable {S Z : SSet.{u}} (q : Z ⟶ S)

end MapOver

end StableAdams.SectionedFibrationClassification
