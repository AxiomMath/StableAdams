module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.FieldPoints.RigidNerve
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Field points of the block sums and block-swap symmetries of the actual `(S, N)` system

* `blockN`: the model block sum of normalizers (monomial matrices `(σ ⊕ τ, (a ∘ σ) ++ (b ∘ τ))`), compatible with
  every `normalizerMap` (`blockN_map`, in particular Teichmüller and Frobenius) and with `torInv`;
* `ofNorm_NBlock`: the block map `NBlock : N_i × N_j → N_{i+j}` on the points of any connected test
  object is `blockN` (via `NBlock_monoInc`, `glBlock_points`, `blockMat_monoMat`);
* `Gpts_tG`: the `tG` of the `(S, N)` system on `F`-points is the model block sum (positive ranks);
* `sig_pts`: the block-swap symmetry `sig` on `F`-points is the constant model element `(1, blockSwap)`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve


/-! ### The model block sum of normalizers -/

section block

variable {A : Type} [CommGroup A] {i j : ℕ}

/-- **The model block sum** `N_i × N_j → N_{i+j}`: monomial matrices `(σ, a ∘ σ) ⊕ (τ, b ∘ τ) = (σ ⊕ τ, (a ∘ σ) ++ (b ∘ τ))`. -/
def blockN (x : Normalizer i A) (y : Normalizer j A) : Normalizer (i + j) A :=
  ⟨Fin.append (x.left ∘ x.right) (y.left ∘ y.right) ∘ (Equiv.Perm.blockSum₂ x.right y.right).symm,
    Equiv.Perm.blockSum₂ x.right y.right⟩

lemma blockN_left_comp (x : Normalizer i A) (y : Normalizer j A) :
    (blockN x y).left ∘ (blockN x y).right = Fin.append (x.left ∘ x.right) (y.left ∘ y.right) := by
  funext k
  simp [blockN]

omit [CommGroup A] in
lemma append_map {B : Type} (f : A → B) (a : Fin i → A) (b : Fin j → A) :
    f ∘ Fin.append a b = Fin.append (f ∘ a) (f ∘ b) := by
  funext k
  refine Fin.addCases (fun r => ?_) (fun r => ?_) k <;> simp

/-- The block sum commutes with `normalizerMap`. -/
lemma blockN_map {B : Type} [CommGroup B] (f : A →* B) (x : Normalizer i A) (y : Normalizer j A) :
    normalizerMap f (blockN x y) = blockN (normalizerMap f x) (normalizerMap f y) := by
  refine SemidirectProduct.ext ?_ rfl
  change f ∘ (Fin.append (x.left ∘ x.right) (y.left ∘ y.right) ∘ _) = _
  rw [← Function.comp_assoc, append_map]
  rfl

lemma torInv_blockN (x : Normalizer i A) (y : Normalizer j A) :
    torInv (blockN x y) = blockN (torInv x) (torInv y) :=
  blockN_map (invMonoidHom : A →* A) x y

end block

variable (F : Type) [Field F]

/-- **The block map `N_i × N_j → N_{i+j}` on `T`-points of a connected test object is the model block sum.** -/
theorem ofNorm_NBlock {B : Scheme.{0}} (T : Over B) {i j : ℕ} (x : Normalizer i Γ(T.left, ⊤)ˣ)
    (y : Normalizer j Γ(T.left, ⊤)ˣ) :
    lift (ofNorm T x) (ofNorm T y) ≫ NBlock = ofNorm T (blockN x y) := by
  refine (cancel_mono monoInc).mp ((glEquiv T).injective ?_)
  rw [Category.assoc, NBlock_monoInc, ← Category.assoc, lift_map, glBlock_points, glEquiv_ofNorm,
    glEquiv_ofNorm, glEquiv_ofNorm, blockN_left_comp]
  apply Units.ext
  change blockMat (monoMat _ _) (monoMat _ _) = monoMat _ _
  rw [blockMat_monoMat]
  congr 1
  funext k
  refine Fin.addCases (fun r => ?_) (fun r => ?_) k <;> simp

/-- **The `tG` of the `(S, N)` system on `F`-points is the model block sum** (positive ranks). -/
theorem Gpts_tG (m k : ℕ) (x : Normalizer (m + 1) Fˣ) (y : Normalizer (k + 1) Fˣ) :
    lift (Gpts F (m + 1) x) (Gpts F (k + 1) y) ≫ PZ.tG (m + 1) (k + 1) = Gpts F (m + 1 + (k + 1)) (blockN x y) := by
  change lift (ofNorm (TF F) _) (ofNorm (TF F) _) ≫ NBlock = ofNorm (TF F) _
  rw [ofNorm_NBlock]
  congr 1
  change blockN (normalizerMap (gammaUnits F).symm.toMonoidHom (torInv x))
      (normalizerMap (gammaUnits F).symm.toMonoidHom (torInv y)) =
    normalizerMap (gammaUnits F).symm.toMonoidHom (torInv (blockN x y))
  rw [torInv_blockN, blockN_map]

/-- **The block-swap symmetry `sig` on `F`-points is the model element `(1, blockSwap)`** (positive ranks). -/
theorem sig_pts (m k : ℕ) (s : SimplexCategoryᵒᵖ) (x : TF F ⟶ (PZ.X (m + 1)).obj s)
    (y : TF F ⟶ (PZ.X (k + 1)).obj s) :
    lift x y ≫ PZ.sig (m + 1) (k + 1) s =
      Gpts F (m + 1 + (k + 1)) ⟨1, blockSwap (m + 1) (k + 1)⟩ := by
  have hs : PZ.sig (m + 1) (k + 1) s =
      toUnit _ ≫ NModel.permPtN ZB (blockSwap (m + 1) (k + 1)) := rfl
  have e1 : lift x y ≫ toUnit ((PZ.X (m + 1)).obj s ⊗ (PZ.X (k + 1)).obj s) ≫
      NModel.permPtN ZB (blockSwap (m + 1) (k + 1)) = toUnit (TF F) ≫ NModel.permPtN ZB (blockSwap (m + 1) (k + 1)) := by
    rw [← Category.assoc, toUnit_unique (lift x y ≫ toUnit _) (toUnit (TF F))]
  have e2 : toUnit (TF F) ≫ NModel.permPtN ZB (blockSwap (m + 1) (k + 1)) =
      ofNorm (TF F) (normalizerMap (gammaUnits F).symm.toMonoidHom
        (torInv (⟨1, blockSwap (m + 1) (k + 1)⟩ : Normalizer (m + 1 + (k + 1)) Fˣ))) := by
    rw [NModel.permPtN, ofNorm, ← Category.assoc]
    congr 1
    apply (torEquiv (TF F)).injective
    rw [Equiv.apply_symm_apply, torOne, torEquiv_comp, Equiv.apply_symm_apply]
    funext k'
    simp [torInv]
  rw [hs]
  exact e1.trans e2

/-- The block sum is Teichmüller-equivariant (any group homomorphism of units). -/
theorem normalizerMap_blockN {A B : Type} [CommGroup A] [CommGroup B] (f : A →* B) {i j : ℕ}
    (x : Normalizer i A) (y : Normalizer j A) :
    normalizerMap f (blockN x y) = blockN (normalizerMap f x) (normalizerMap f y) :=
  blockN_map f x y

end StableAdams.ArithmeticFractureSquare.PointNerve
