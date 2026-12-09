module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ConstantSymmetry
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.NormalizerModel
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The sphere systems have symmetry labels constant on grades
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

namespace PosPermData

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (P : PosPermData C)

/-- The constant labels in all grades, from constant positive-rank labels. -/
noncomputable def constLab (c : ∀ i j, 𝟙_ C ⟶ P.G (i + 1 + (j + 1))) : ∀ i j, 𝟙_ C ⟶ P.gG (i + j)
  | 0, _ => η
  | _ + 1, 0 => η
  | i + 1, j + 1 => c i j

/-- Constant positive-rank symmetry labels make the symmetry labels constant on grades. -/
noncomputable def constSymm (c : ∀ i j, 𝟙_ C ⟶ P.G (i + 1 + (j + 1)))
    (hc : ∀ i j sd {T : C} (w : T ⟶ (P.X (i + 1)).obj sd ⊗ (P.X (j + 1)).obj sd),
      w ≫ P.sig (i + 1) (j + 1) sd = toUnit T ≫ c i j) : ConstSymm P.toGraded where
  s := P.constLab c
  sig_eq i j sd T w := by
    match i, j with
    | 0, j => exact (P.gsig_zero_left j sd w).trans (Hom.one_def (X := T)).symm
    | i + 1, 0 => exact (P.gsig_zero_right (i + 1) sd w).trans (Hom.one_def (X := T)).symm
    | i + 1, j + 1 => exact hc i j sd w

end PosPermData

variable (B : Scheme.{0})

/-- `(Dʲ, GLⱼ)` has constant symmetry labels (block-swap
permutation matrices). -/
noncomputable def constSymm_DGL : ConstSymm (sphereDGL B).toGradedPermCat :=
  (DModel.posData B).constSymm (fun i j => permPt (blockSwap (i + 1) (j + 1)))
    fun _ _ _ _ w => DModel.comp_sig w

/-- `(Eʲ, Nⱼ)` has constant symmetry labels (block-swap
permutation sections of the normalizers). -/
noncomputable def constSymm_EN : ConstSymm (sphereEN B).toGradedPermCat :=
  (NModel.posData (sphereSplitD B 1) (DAct1 B)).constSymm
    (fun i j => NModel.permPtN B (blockSwap (i + 1) (j + 1))) fun i j sd T w =>
      NModel.comp_sigN (B := B) (K := sphereSplitD B 1) (i := i + 1) (j := j + 1) (s := sd) (T := T) w

/-- `(Sʲ, Nⱼ)` has constant symmetry labels. -/
noncomputable def constSymm_SN : ConstSymm (sphereSN B).toGradedPermCat :=
  (NModel.posData (sphereSplitS B) (SAct B)).constSymm
    (fun i j => NModel.permPtN B (blockSwap (i + 1) (j + 1))) fun i j sd T w =>
      NModel.comp_sigN (B := B) (K := sphereSplitS B) (i := i + 1) (j := j + 1) (s := sd) (T := T) w

end StableAdams.AlgebraicPermutativeCategories
