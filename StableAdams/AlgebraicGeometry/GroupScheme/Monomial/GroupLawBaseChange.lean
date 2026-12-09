module

public import StableAdams.AlgebraicGeometry.GroupScheme.Monomial.BlockSum
public import StableAdams.AlgebraicGeometry.GroupScheme.Monomial.BaseChange
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base change of the group laws of `G_n` and `N_n`
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
  CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

variable {B B' T : Scheme.{0}} (b : B' ⟶ B) (n : ℕ)

/-- The inverse of `G_n` on schemes. -/
noncomputable abbrev glI (B : Scheme.{0}) (n : ℕ) : (GLn B n).left ⟶ (GLn B n).left :=
  (GrpObj.inv : GLn B n ⟶ GLn B n).left

lemma NOne_monoInc_left :
    (NOne (B := B) (n := n)).left ≫ (monoInc (B := B) (n := n)).left = glE B n :=
  congrArg CommaMorphism.left (NOne_monoInc (B := B) (n := n))

/-- The unit of `N_n` commutes with base change. -/
lemma NOne_bc : (NOne (B := B') (n := n)).left ≫ bcN b n = b ≫ (NOne (B := B) (n := n)).left := by
  rw [← cancel_mono (monoInc (B := B) (n := n)).left, Category.assoc, monoInc_bc,
    ← Category.assoc, NOne_monoInc_left, glE_bc, Category.assoc, NOne_monoInc_left]

lemma tensor_monoInc_left :
    (monoInc (B := B) (n := n) ⊗ₘ monoInc).left =
      pullback.map (NStr B n) (NStr B n) (glStr B n) (glStr B n) (monoInc (B := B) (n := n)).left
        (monoInc (B := B) (n := n)).left (𝟙 B)
        (by rw [Category.comp_id]; exact (Over.w (monoInc (B := B) (n := n))).symm)
        (by rw [Category.comp_id]; exact (Over.w (monoInc (B := B) (n := n))).symm) := by
  apply pullback.hom_ext
  · erw [Over.tensorHom_left_fst]
  · erw [Over.tensorHom_left_snd]

lemma NMul_monoInc_left :
    NMulLeft (B := B) (n := n) ≫ (monoInc (B := B) (n := n)).left =
      pullback.map (NStr B n) (NStr B n) (glStr B n) (glStr B n) (monoInc (B := B) (n := n)).left
        (monoInc (B := B) (n := n)).left (𝟙 B)
        (by rw [Category.comp_id]; exact (Over.w (monoInc (B := B) (n := n))).symm)
        (by rw [Category.comp_id]; exact (Over.w (monoInc (B := B) (n := n))).symm) ≫ glM B n := by
  rw [← tensor_monoInc_left]
  exact congrArg CommaMorphism.left (NMul_monoInc (B := B) (n := n))

/-- The multiplication of `N_n` commutes with base
change. -/
lemma NMul_bc :
    NMulLeft (B := B') (n := n) ≫ bcN b n =
      pullback.map _ _ _ _ (bcN b n) (bcN b n) b (bcN_str b n).symm (bcN_str b n).symm ≫
        NMulLeft (B := B) (n := n) := by
  rw [← cancel_mono (monoInc (B := B) (n := n)).left, Category.assoc, monoInc_bc,
    ← Category.assoc, NMul_monoInc_left, Category.assoc, glM_bc, Category.assoc,
    NMul_monoInc_left, ← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Category.assoc, pbMap_fst, pbMap_fst_assoc, monoInc_bc]
  · simp only [Category.assoc, pbMap_snd, pbMap_snd_assoc, monoInc_bc]

section block

variable {i j : ℕ}

variable {b} in
lemma matOf_glBlock (u : T ⟶ (GLn B i).left) (v : T ⟶ (GLn B j).left)
    (h : u ≫ glStr B i = v ≫ glStr B j) :
    matOf (pullback.lift u v h ≫ glBlockS B i j ≫ (glOpens B (i + j)).ι) =
      blockMat (matOf (u ≫ (glOpens B i).ι)) (matOf (v ≫ (glOpens B j).ι)) := by
  have := glBlock_points (B := B) (i := i) (j := j) (T := Over.mk (u ≫ glStr B i))
    (Over.homMk u rfl) (Over.homMk v h.symm)
  have e := congrArg Units.val this
  simp only [matOf_glEquiv, Over.comp_left, Over.homMk_left, Over.lift_left, Category.assoc] at e
  exact e

variable (i j) in
/-- The block homomorphism of the general linear
groups commutes with base change. -/
lemma glBlock_bc :
    glBlockS B' i j ≫ bcGL b (i + j) =
      pullback.map _ _ _ _ (bcGL b i) (bcGL b j) b (bcGL_str b i).symm (bcGL_str b j).symm ≫
        glBlockS B i j := by
  have hpb : pullback.map _ _ _ _ (bcGL b i) (bcGL b j) b (bcGL_str b i).symm (bcGL_str b j).symm =
      pullback.lift (pullback.fst (glStr B' i) (glStr B' j) ≫ bcGL b i)
        (pullback.snd _ _ ≫ bcGL b j) (by
          rw [Category.assoc, Category.assoc, bcGL_str, bcGL_str, ← Category.assoc,
            pullback.condition, Category.assoc]) :=
    pullback.hom_ext (by simp only [pbMap_fst, pullback.lift_fst])
      (by simp only [pbMap_snd, pullback.lift_snd])
  rw [hpb]
  apply gl_ext
  · conv_lhs => rw [Category.assoc, bcGL_str, ← Category.assoc, glBlockS_str, Category.assoc]
    conv_rhs => rw [Category.assoc, glBlockS_str, pullback.lift_fst_assoc, Category.assoc, bcGL_str]
  · rw [Category.assoc, bcGL_ι, ← Category.assoc, matOf_bcMat, Category.assoc, matOf_glBlock]
    have ea : matOf ((pullback.fst (glStr B' i) (glStr B' j) ≫ bcGL b i) ≫ (glOpens B i).ι) =
        matOf (pullback.fst (glStr B' i) (glStr B' j) ≫ (glOpens B' i).ι) := by
      rw [Category.assoc, bcGL_ι, ← Category.assoc, matOf_bcMat]
    have eb : matOf ((pullback.snd (glStr B' i) (glStr B' j) ≫ bcGL b j) ≫ (glOpens B j).ι) =
        matOf (pullback.snd (glStr B' i) (glStr B' j) ≫ (glOpens B' j).ι) := by
      rw [Category.assoc, bcGL_ι, ← Category.assoc, matOf_bcMat]
    rw [ea, eb]
    have e1 := matOf_glBlock (B := B') (pullback.fst (glStr B' i) (glStr B' j)) (pullback.snd _ _)
      pullback.condition
    rw [pullback.lift_fst_snd, Category.id_comp] at e1
    exact e1

lemma tensor_monoInc_left₂ :
    (monoInc (B := B) (n := i) ⊗ₘ monoInc (B := B) (n := j)).left =
      pullback.map (NStr B i) (NStr B j) (glStr B i) (glStr B j) (monoInc (B := B) (n := i)).left
        (monoInc (B := B) (n := j)).left (𝟙 B)
        (by rw [Category.comp_id]; exact (Over.w (monoInc (B := B) (n := i))).symm)
        (by rw [Category.comp_id]; exact (Over.w (monoInc (B := B) (n := j))).symm) := by
  apply pullback.hom_ext
  · erw [Over.tensorHom_left_fst]
  · erw [Over.tensorHom_left_snd]

variable (i j) in
/-- The block homomorphism of the monomial groups
commutes with base change. -/
lemma NBlock_bc :
    (NBlock (B := B') (i := i) (j := j)).left ≫ bcN b (i + j) =
      pullback.map _ _ _ _ (bcN b i) (bcN b j) b (bcN_str b i).symm (bcN_str b j).symm ≫
        (NBlock (B := B) (i := i) (j := j)).left := by
  have hN : ∀ {B₀ : Scheme.{0}}, (NBlock (B := B₀) (i := i) (j := j)).left ≫
      (monoInc (B := B₀) (n := i + j)).left =
      pullback.map (NStr B₀ i) (NStr B₀ j) (glStr B₀ i) (glStr B₀ j) (monoInc (B := B₀) (n := i)).left
        (monoInc (B := B₀) (n := j)).left (𝟙 B₀)
        (by rw [Category.comp_id]; exact (Over.w (monoInc (B := B₀) (n := i))).symm)
        (by rw [Category.comp_id]; exact (Over.w (monoInc (B := B₀) (n := j))).symm) ≫
        glBlockS B₀ i j := fun {B₀} => by
    rw [← tensor_monoInc_left₂]
    exact congrArg CommaMorphism.left (NBlock_monoInc (B := B₀) (i := i) (j := j))
  rw [← cancel_mono (monoInc (B := B) (n := i + j)).left, Category.assoc, monoInc_bc,
    ← Category.assoc, hN, Category.assoc, glBlock_bc, Category.assoc, hN, ← Category.assoc,
    ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Category.assoc, pbMap_fst, pbMap_fst_assoc, monoInc_bc]
  · simp only [Category.assoc, pbMap_snd, pbMap_snd_assoc, monoInc_bc]

end block

end StableAdams.AlgebraicPermutativeCategories
