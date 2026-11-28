module

public import Mathlib.CategoryTheory.Presentable.Finite
public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Cell.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The free diagram functor `F_b` and its left adjointness

`F_b K (c) = B(b, c) × K` is left adjoint to evaluation at `b`: a natural map `F_b K → G` is determined by its
values `(1_b, x) ↦ G(b)`. Hence `F_b K` is finitely presentable when `K` is finite.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace CommaRect

open SSet

variable {B : Type u} [SmallCategory B] (b : B)

/-- **`F_b : sSet → Fun(B, sSet)`.** -/
def FbFun : SSet.{u} ⥤ (B ⥤ SSet.{u}) where
  obj K := Fb b K
  map j := FbMap b j
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The transpose of `α : F_b K → G`: `x ↦ α_b (1_b, x)`. -/
def fbTr {K : SSet.{u}} {G : B ⥤ SSet.{u}} (α : Fb b K ⟶ G) : K ⟶ G.obj b where
  app U := ↾fun x => (α.app b).app U (𝟙 b, x)
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun x =>
    NatTrans.naturality_apply (α.app b) θ ((𝟙 b, x) : ((Fb b K).obj b).obj U)

/-- The inverse transpose: `(γ, x) ↦ G(γ) (φ x)`. -/
def fbTrInv {K : SSet.{u}} {G : B ⥤ SSet.{u}} (φ : K ⟶ G.obj b) : Fb b K ⟶ G where
  app c :=
    { app := fun U => ↾fun q => (G.map q.1).app U (φ.app U q.2)
      naturality := fun U V θ => ConcreteCategory.hom_ext _ _ fun q => by
        rcases q with ⟨γ, x⟩
        change (G.map γ).app V (φ.app V (K.map θ x)) = (G.obj c).map θ ((G.map γ).app U (φ.app U x))
        rw [NatTrans.naturality_apply φ, NatTrans.naturality_apply (G.map γ)] }
  naturality c c' g := NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun q => by
    rcases q with ⟨γ, x⟩
    change (G.map (γ ≫ g)).app U (φ.app U x) = (G.map g).app U ((G.map γ).app U (φ.app U x))
    rw [G.map_comp]
    rfl)

lemma fbTr_inv {K : SSet.{u}} {G : B ⥤ SSet.{u}} (α : Fb b K ⟶ G) : fbTrInv b (fbTr b α) = α := by
  refine NatTrans.ext (funext fun c => NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun q => ?_))
  rcases q with ⟨γ, x⟩
  change (G.map γ).app U ((α.app b).app U (𝟙 b, x)) = (α.app c).app U (γ, x)
  have := congrArg (fun F => F.app U (𝟙 b, x)) (α.naturality γ)
  refine this.symm.trans ?_
  change (α.app c).app U (𝟙 b ≫ γ, x) = (α.app c).app U (γ, x)
  rw [Category.id_comp]

lemma fbInv_tr {K : SSet.{u}} {G : B ⥤ SSet.{u}} (φ : K ⟶ G.obj b) : fbTr b (fbTrInv b φ) = φ := by
  ext U x
  change (G.map (𝟙 b)).app U (φ.app U x) = φ.app U x
  rw [G.map_id]
  rfl

/-- **`F_b ⊣ ev_b`.** -/
noncomputable def fbAdj : FbFun b ⊣ (evaluation B SSet.{u}).obj b :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun K G =>
        { toFun := fbTr b
          invFun := fbTrInv b
          left_inv := fbTr_inv b
          right_inv := fbInv_tr b }
      homEquiv_naturality_left_symm := fun {K K' G} j φ => by
        refine NatTrans.ext (funext fun c => NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun q => ?_))
        rcases q with ⟨γ, x⟩
        rfl
      homEquiv_naturality_right := fun {K G G'} α β => by
        ext U x
        rfl }

instance (K : SSet.{u}) [K.Finite] : IsFinitelyPresentable.{u} (Fb b K) := by
  have := Cardinal.fact_isRegular_aleph0.{u}
  have : ((evaluation B SSet.{u}).obj b).IsCardinalAccessible Cardinal.aleph0.{u} := inferInstance
  exact (fbAdj b).isCardinalPresentable_leftAdjoint_obj Cardinal.aleph0.{u} K

end CommaRect

end StableAdams.SectionedFibrationClassification
