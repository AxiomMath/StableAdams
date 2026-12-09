module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.LiftingProperty
public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Tower.FiberSquare
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps into the mapping spaces `Map(A, Y)`

For the mapping space `mapS A Y` (`r`-simplices `Δ[r] ⊗ A ⟶ Y`) of the Tot-tower fibre square,
maps `K ⟶ Map(A, Y)` correspond to maps `K ⊗ A ⟶ Y` (`mapSHomEquiv`), naturally in `K`
(`fromMapS_comp_left`), and the two components of `totStageRight` become restriction along
`K ◁ ∂Δ[n].ι` and postcomposition with the matching map.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKCoefficient StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization
  StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy SSet

section Adjunction

variable {K A Y : SSet.{u}}

/-- A map `K ⟶ Map(A, Y)` gives `K ⊗ A ⟶ Y`. -/
def fromMapS (ψ : K ⟶ mapS A Y) : K ⊗ A ⟶ Y where
  app k := TypeCat.ofHom fun z => ((ψ.app k z.1 : SSet.stdSimplex.obj k.unop ⊗ A ⟶ Y)).app k
    (idSimp k, z.2)
  naturality k k' θ := by
    refine TypeCat.homEquiv.injective (funext fun z => ?_)
    change ((ψ.app k' (K.map θ z.1) : SSet.stdSimplex.obj k'.unop ⊗ A ⟶ Y)).app k'
        (idSimp k', A.map θ z.2) =
      Y.map θ (((ψ.app k z.1 : SSet.stdSimplex.obj k.unop ⊗ A ⟶ Y)).app k (idSimp k, z.2))
    have hψ : ψ.app k' (K.map θ z.1) = (mapS A Y).map θ (ψ.app k z.1) :=
      congrArg (fun g => g z.1) (congrArg TypeCat.Hom.hom (ψ.naturality θ))
    rw [hψ]
    exact congrArg (fun g => g (idSimp k, z.2))
      (congrArg TypeCat.Hom.hom
        (((ψ.app k z.1 : SSet.stdSimplex.obj k.unop ⊗ A ⟶ Y)).naturality θ))

/-- A map `K ⊗ A ⟶ Y` gives `K ⟶ Map(A, Y)`. -/
def toMapS (φ : K ⊗ A ⟶ Y) : K ⟶ mapS A Y where
  app r := TypeCat.ofHom fun σ => (yonedaEquiv.symm σ ▷ A ≫ φ : SSet.stdSimplex.obj r.unop ⊗ A ⟶ Y)
  naturality r r' f := by
    refine TypeCat.homEquiv.injective (funext fun σ => ?_)
    change yonedaEquiv.symm (K.map f σ) ▷ A ≫ φ =
      SSet.stdSimplex.map f.unop ▷ A ≫ yonedaEquiv.symm σ ▷ A ≫ φ
    have e : yonedaEquiv.symm (K.map f σ) = SSet.stdSimplex.map f.unop ≫ yonedaEquiv.symm σ :=
      (yonedaEquiv_symm_naturality_left f.unop σ).symm
    rw [e, comp_whiskerRight, Category.assoc]

lemma fromMapS_app (ψ : K ⟶ mapS A Y) (k : SimplexCategoryᵒᵖ) (z : (K ⊗ A).obj k) :
    (fromMapS ψ).app k z =
      ((ψ.app k z.1 : SSet.stdSimplex.obj k.unop ⊗ A ⟶ Y)).app k (idSimp k, z.2) := rfl

theorem toMapS_fromMapS (ψ : K ⟶ mapS A Y) : toMapS (fromMapS ψ) = ψ := by
  ext r σ : 4
  change yonedaEquiv.symm σ ▷ A ≫ fromMapS ψ = (ψ.app r σ : _ ⟶ Y)
  ext k z
  change ((ψ.app k (K.map (SSet.stdSimplex.objEquiv z.1).op σ) :
      SSet.stdSimplex.obj k.unop ⊗ A ⟶ Y)).app k (idSimp k, z.2) =
    ((ψ.app r σ : SSet.stdSimplex.obj r.unop ⊗ A ⟶ Y)).app k z
  have hψ : ψ.app k (K.map (SSet.stdSimplex.objEquiv z.1).op σ) =
      (mapS A Y).map (SSet.stdSimplex.objEquiv z.1).op (ψ.app r σ) :=
    ConcreteCategory.congr_hom (ψ.naturality (SSet.stdSimplex.objEquiv z.1).op) σ
  rw [hψ]
  change ((ψ.app r σ : SSet.stdSimplex.obj r.unop ⊗ A ⟶ Y)).app k
      ((SSet.stdSimplex.map (SSet.stdSimplex.objEquiv z.1)).app k (idSimp k), z.2) = _
  rw [← SSet.stdSimplex.objEquiv_symm_comp, Category.id_comp, Equiv.symm_apply_apply]
  rfl

theorem fromMapS_toMapS (φ : K ⊗ A ⟶ Y) : fromMapS (toMapS φ) = φ := by
  ext k z
  change φ.app k ((yonedaEquiv.symm z.1).app k (idSimp.{u} k), z.2) = φ.app k z
  congr 1
  refine Prod.ext ?_ rfl
  change K.map (SSet.stdSimplex.objEquiv.{u} (idSimp.{u} k)).op z.1 = z.1
  simp [idSimp]

/-- **`(K ⟶ Map(A, Y)) ≃ (K ⊗ A ⟶ Y)`.** -/
def mapSHomEquiv (K A Y : SSet.{u}) : (K ⟶ mapS A Y) ≃ (K ⊗ A ⟶ Y) where
  toFun := fromMapS
  invFun := toMapS
  left_inv := toMapS_fromMapS
  right_inv := fromMapS_toMapS

lemma fromMapS_comp_left {K' : SSet.{u}} (f : K' ⟶ K) (ψ : K ⟶ mapS A Y) :
    fromMapS (f ≫ ψ) = f ▷ A ≫ fromMapS ψ := rfl

lemma fromMapS_injective : Function.Injective (fromMapS : (K ⟶ mapS A Y) → _) :=
  (mapSHomEquiv K A Y).injective

end Adjunction

/-! ### The components of `totStageRight` -/

section Stage

variable (Z : CosimplicialObject SSet.{u}) (n : ℕ) {K : SSet.{u}}

lemma fromMapS_totStageRight_fst (ψ : K ⟶ mapS Δ[n] (Z.obj ⦋n⦌)) :
    fromMapS (ψ ≫ totStageRight Z n ≫ fst _ _) =
      K ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ fromMapS ψ := by
  ext k z
  change ((ψ.app k z.1 : SSet.stdSimplex.obj k.unop ⊗ Δ[n] ⟶ _)).app k
      (idSimp k, (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι.app k z.2) = _
  rfl

lemma fromMapS_totStageRight_snd (ψ : K ⟶ mapS Δ[n] (Z.obj ⦋n⦌)) :
    fromMapS (ψ ≫ totStageRight Z n ≫ snd _ _) =
      fromMapS ψ ≫ matchMapAt reedy Z (deg_eq n).le := by
  ext k z
  rfl

end Stage

end StableAdams.ArithmeticFractureSquare.BKCompleteness
