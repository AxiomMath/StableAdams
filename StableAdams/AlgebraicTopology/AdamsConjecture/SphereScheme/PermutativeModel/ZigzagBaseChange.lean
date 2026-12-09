module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.NormalizerModelBaseChange
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.ZigzagToDGL
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.DGLModelBaseChange
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The integral base change commutes with the zigzag functors
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

namespace SplitSimplicial

universe v u

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C] {B B' : C} {b : B' ⟶ B}
  {K' L' : SplitSimplicial B'} {K L : SplitSimplicial B}

/-- Smash powers of morphisms commute with base change, if the morphisms do. -/
theorem BC.smashPowHom_bc (F : BC K' K b) (G : BC L' L b) (φ' : Hom K' L') (φ : Hom K L)
    (h : ∀ s, (φ'.app s).hom ≫ coprod.map b (G.φ s) = coprod.map b (F.φ s) ≫ (φ.app s).hom) :
    ∀ (m : ℕ) (s : SimplexCategory), ((smashPowHom φ' m).app s).hom ≫ coprod.map b ((G.pow m).φ s) =
      coprod.map b ((F.pow m).φ s) ≫ ((smashPowHom φ m).app s).hom
  | 0, s => h s
  | m + 1, s =>
    smashMap_bc b ((F.pow m).φ s) (F.φ s) ((F.pow m).over s) (F.over s) ((G.pow m).φ s) (G.φ s)
      ((G.pow m).over s) (G.over s) (BC.smashPowHom_bc F G φ' φ h m s) (h s)

end SplitSimplicial

open SplitSimplicial

variable {B B' : Scheme.{0}} (b : B' ⟶ B)

/-- Comparison maps: the smash powers
`z^{∧(m+1)} : E^{m+1} ⟶ S^{m+1}` commute with base change. -/
theorem zPow_bc (m : ℕ) (s : SimplexCategory) :
    ((zPow B' m).app s).hom ≫ coprod.map b ((bcSn b m).φ s) =
      coprod.map b ((bcE b m).φ s) ≫ ((zPow B m).app s).hom :=
  BC.smashPowHom_bc (bcDsplit b 1) (bcSsplit b) (zHom B') (zHom B) (fun s => zHom_bc b s) m s

/-- The base changes of
`(E, N)` and `(S, N)` commute with the zigzag functor `z`. -/
theorem bcZ_comm : (bcEN b).CommHom (bcSN b) (sphereZHom B') (sphereZHom B) where
  fX i s := by
    cases i with
    | zero => exact ((sphereSN B).toGradedPermCat.X_zero s).hom_ext _ _
    | succ m =>
      ext1
      exact zPow_bc b m s.unop
  fG i := by
    cases i with
    | zero => exact (sphereSN B).toGradedPermCat.G_zero.hom_ext _ _
    | succ n =>
      ext1
      exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The base changes of
`(E, N)` and `(D, GL)` commute with the zigzag functor `τ̃`. -/
theorem bcTau_comm : (bcEN b).CommHom (bcDGL b) (sphereTauHom (B := B')) (sphereTauHom (B := B)) where
  fX i s := by
    cases i with
    | zero => exact ((sphereDGL B).toGradedPermCat.X_zero s).hom_ext _ _
    | succ m =>
      ext1
      exact iterTau_bc b m s.unop
  fG i := by
    cases i with
    | zero => exact (sphereDGL B).toGradedPermCat.G_zero.hom_ext _ _
    | succ n =>
      ext1
      exact (monoInc_bc b (n + 1)).symm

end StableAdams.AlgebraicPermutativeCategories
