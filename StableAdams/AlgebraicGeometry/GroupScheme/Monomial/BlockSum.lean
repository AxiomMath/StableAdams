module

public import StableAdams.AlgebraicGeometry.GroupScheme.GeneralLinear.BlockSum
public import StableAdams.AlgebraicGeometry.GroupScheme.Monomial.GroupLaw
public import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Shuffle
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Block concatenation of monomial groups
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
  CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories
variable {R : Type*} [CommRing R] {i j : ℕ}

/-- Block concatenation of permutations: the block sum `σ ⊕ τ` (`blockPerm_eq`). -/
def blockPerm (σ : Equiv.Perm (Fin i)) (τ : Equiv.Perm (Fin j)) : Equiv.Perm (Fin (i + j)) :=
  Equiv.Perm.blockSum₂ σ τ

lemma blockPerm_eq (σ : Equiv.Perm (Fin i)) (τ : Equiv.Perm (Fin j)) :
    blockPerm σ τ = Equiv.Perm.blockSum₂ σ τ := rfl

@[simp] lemma blockPerm_castAdd (σ : Equiv.Perm (Fin i)) (τ : Equiv.Perm (Fin j)) (r : Fin i) :
    blockPerm σ τ (Fin.castAdd j r) = Fin.castAdd j (σ r) :=
  Equiv.Perm.blockSum₂_castAdd σ τ r

@[simp] lemma blockPerm_natAdd (σ : Equiv.Perm (Fin i)) (τ : Equiv.Perm (Fin j)) (r : Fin j) :
    blockPerm σ τ (Fin.natAdd i r) = Fin.natAdd i (τ r) :=
  Equiv.Perm.blockSum₂_natAdd σ τ r

lemma blockMat_monoMat (σ : Equiv.Perm (Fin i)) (τ : Equiv.Perm (Fin j)) (t : Fin i → R)
    (u : Fin j → R) :
    blockMat (monoMat σ t) (monoMat τ u) = monoMat (blockPerm σ τ) (Fin.append t u) := by
  ext a b
  refine Fin.addCases (fun r => ?_) (fun r => ?_) a <;>
    refine Fin.addCases (fun s => ?_) (fun s => ?_) b <;>
    simp [blockMat, monoMat]
  all_goals
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}} {i j : ℕ}

/-- Torus concatenation `T_i ×_B T_j ⟶ T_{i+j}`. -/
noncomputable def torConcat : TorOver B i ⊗ TorOver B j ⟶ TorOver B (i + j) :=
  (torEquiv _).symm (Fin.append (torEquiv _ (fst _ _)) (torEquiv _ (snd _ _)))

/-- The decomposition `∐_{(σ, τ)} T_i ×_B T_j ≅ N_i ×_B N_j`. -/
noncomputable def NDec2 : (∐ fun _ : Equiv.Perm (Fin i) × Equiv.Perm (Fin j) =>
    (TorOver B i ⊗ TorOver B j).left) ⟶ (NOver B i ⊗ NOver B j).left :=
  Sigma.desc fun p => (NιOver p.1 ⊗ₘ NιOver p.2).left

instance : IsIso (NDec2 (B := B) (i := i) (j := j)) :=
  FinitaryPreExtensive.isIso_sigmaDesc_map (fun _ : Equiv.Perm (Fin i) => torStr B i)
    (fun _ : Equiv.Perm (Fin j) => torStr B j)

lemma ι_NDec2 (p : Equiv.Perm (Fin i) × Equiv.Perm (Fin j)) :
    Sigma.ι _ p ≫ NDec2 = (NιOver (B := B) p.1 ⊗ₘ NιOver p.2).left :=
  Sigma.ι_desc _ _

/-- Block concatenation `N_i ×_B N_j ⟶ N_{i+j}`, `((σ, t), (τ, u)) ↦ (σ ⊕ τ, t ++ u)`. -/
noncomputable def NBlock : NOver B i ⊗ NOver B j ⟶ NOver B (i + j) :=
  Over.homMk (inv NDec2 ≫ Sigma.desc fun p => (torConcat ≫ NιOver (blockPerm p.1 p.2)).left) (by
    rw [← cancel_epi NDec2]
    apply Sigma.hom_ext
    rintro ⟨σ, τ⟩
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    rw [← Category.assoc (Sigma.ι _ _) (Sigma.desc _), Sigma.ι_desc,
      ← Category.assoc (Sigma.ι _ _) NDec2, ι_NDec2,
      Over.w (torConcat ≫ NιOver (blockPerm σ τ)), Over.w (NιOver σ ⊗ₘ NιOver τ)])

lemma tensor_NBlock (σ : Equiv.Perm (Fin i)) (τ : Equiv.Perm (Fin j)) :
    (NιOver (B := B) σ ⊗ₘ NιOver τ) ≫ NBlock = torConcat ≫ NιOver (blockPerm σ τ) := by
  ext1
  rw [Over.comp_left, ← ι_NDec2 (σ, τ)]
  change (Sigma.ι _ (σ, τ) ≫ NDec2) ≫ inv NDec2 ≫ _ = _
  rw [Category.assoc, IsIso.hom_inv_id_assoc, Sigma.ι_desc]

lemma coe_append {R : Type*} [CommRing R] (t : Fin i → Rˣ) (u : Fin j → Rˣ) :
    (fun k => ((Fin.append t u k : Rˣ) : R)) = Fin.append (fun k => (t k : R)) (fun k => u k) := by
  funext k
  refine Fin.addCases (fun r => ?_) (fun r => ?_) k <;> simp

/-- Block concatenation commutes with the monomial inclusions. -/
lemma NBlock_monoInc :
    NBlock ≫ monoInc = (monoInc ⊗ₘ monoInc) ≫ (glBlock : GLn B i ⊗ GLn B j ⟶ _) := by
  ext1
  rw [← cancel_epi NDec2]
  apply Sigma.hom_ext
  rintro ⟨σ, τ⟩
  rw [← Category.assoc, ι_NDec2, ← Over.comp_left, ← Category.assoc (Sigma.ι _ (σ, τ)) NDec2,
    ι_NDec2, ← Over.comp_left]
  congr 1
  rw [← Category.assoc, tensor_NBlock, Category.assoc, NιOver_monoInc, ← Category.assoc,
    tensorHom_comp_tensorHom, NιOver_monoInc, NιOver_monoInc]
  apply (glEquiv _).injective
  rw [monoComp_points, ← lift_fst_comp_snd_comp, glBlock_points, monoComp_points, monoComp_points,
    torConcat, Equiv.apply_symm_apply]
  apply Units.ext
  change monoMat _ _ = blockMat (monoMat _ _) (monoMat _ _)
  rw [blockMat_monoMat, coe_append]

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}} {i j n : ℕ}

lemma mul_comp_monoInc {T : Over B} (a b : T ⟶ NOver B n) :
    (a * b) ≫ monoInc = (a ≫ monoInc) * (b ≫ monoInc) := by
  change (lift a b ≫ μ) ≫ monoInc = lift (a ≫ monoInc) (b ≫ monoInc) ≫ μ
  rw [Category.assoc, IsMonHom.mul_hom, ← Category.assoc, lift_map]

/-- Block concatenation of `N` is a group morphism on points. -/
lemma NBlock_mul {T : Over B} (g g' : T ⟶ NOver B i) (h h' : T ⟶ NOver B j) :
    lift (g * g') (h * h') ≫ NBlock = (lift g h ≫ NBlock) * (lift g' h' ≫ NBlock) := by
  apply (cancel_mono monoInc).mp
  rw [mul_comp_monoInc, Category.assoc, Category.assoc, Category.assoc, NBlock_monoInc,
    ← Category.assoc, lift_map, ← Category.assoc (lift g h), lift_map,
    ← Category.assoc (lift g' h'), lift_map, mul_comp_monoInc, mul_comp_monoInc]
  exact glBlock_mul _ _ _ _

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}} {n : ℕ}

lemma one_comp_monoInc {T : Over B} : (1 : T ⟶ NOver B n) ≫ monoInc = 1 := by
  change (toUnit T ≫ η) ≫ monoInc = toUnit T ≫ η
  rw [Category.assoc, IsMonHom.one_hom]

end StableAdams.AlgebraicPermutativeCategories
