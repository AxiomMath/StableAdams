module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.WhiskeredPermutativeStructure
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.LabelTensorBlockSum
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ParameterResolution.SphereLeg
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLCoordinates
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The labels of the leg `b` in `GL(ℂ, 𝕊)`

* label identifications in `GL(ℂ, 𝕊)`: `glTI_eq_trInvN`, `glTI_permGL`, `flipFin_eq_blockSwap`,
  `permGL_symm_blockSwap`, `sigU_zero_left`, `sigU_zero_right`;
* `bGZ`: the labels of the leg `b` (transpose-inverse labels, `glTI ∘ glPtMulEquiv`; trivial in
  grade `0`), continuous by `continuous_bGZ`;
* `bGZ_tG`: they carry the label tensor to the block sum (`glPtMulEquiv_tGAn`, `glTI_blockGL`; unit
  laws when one grade is `0`);
* `bGZ_sig`: they carry the symmetry label `sigZ` to `sigU` (`phiZ_sigZ`).
-/

open Topology StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ForwardMay
  StableAdams.ConnectiveComplexKTheory.Graded CategoryTheory
open StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates Matrix StableAdams.PolarDeformationRetraction

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

/-! ### Label identifications in `GL(ℂ, 𝕊)` -/

theorem glTI_eq_trInvN {n : ℕ} (g : GL (Fin n) ℂ) : glTI n g = trInvN g := Units.ext rfl

theorem glTI_permGL {n : ℕ} (π : Fin n ≃ Fin n) : glTI n (permGL π) = permGL π := by
  apply Units.ext
  show (π.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℂ)ᵀ = π.toPEquiv.toMatrix
  rw [← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm, Equiv.symm_symm]

theorem flipFin_eq_blockSwap (a b : ℕ) : flipFin a b = blockSwap a b :=
  Equiv.ext fun c => Fin.ext (by
    rw [blockSwap_val]
    show flipN a b c = _
    unfold flipN
    split_ifs <;> omega)

theorem permGL_symm_blockSwap (a b : ℕ) : permGL (blockSwap a b).symm = sigU a b := by
  apply Units.ext
  show ((blockSwap a b).symm.toPEquiv.toMatrix : Matrix (Fin (a + b)) (Fin (a + b)) ℂ) =
    monomialMatrix (flipFin a b) 1
  ext r c
  rw [monomialMatrix_apply, flipFin_eq_blockSwap, PEquiv.toMatrix_apply]
  simp only [Equiv.toPEquiv_apply, Option.mem_def, Option.some_inj, Equiv.symm_apply_eq, Pi.one_apply]

theorem sigU_zero_left (j : ℕ) : sigU 0 j = 1 := by
  show permUnit (Fin (0 + j)) (flipFin 0 j) = 1
  rw [show flipFin 0 j = 1 from Equiv.ext fun c => Fin.ext (by
    show flipN 0 j c = c
    have := c.2
    unfold flipN
    split_ifs <;> omega), map_one]

theorem sigU_zero_right (i : ℕ) : sigU i 0 = 1 := by
  show permUnit (Fin (i + 0)) (flipFin i 0) = 1
  rw [show flipFin i 0 = 1 from Equiv.ext fun c => Fin.ext (by
    show flipN i 0 c = c
    unfold flipN
    split_ifs <;> omega), map_one]

/-! ### The labels of the leg `b` -/

/-- The labels of the leg `b`: transpose-inverse through `glPtMulEquiv`. -/
def bGZ : ∀ i, dDGL.G i →* MatrixUnits i
  | 0 => 1
  | M + 1 => (glTI (M + 1)).toMonoidHom.comp (phiZ M)

theorem continuous_bGZ : ∀ i, Continuous (bGZ i)
  | 0 => continuous_const
  | M + 1 => (continuous_glTI (M + 1)).comp (continuous_phiZ M)

lemma valG_bGZ_cast {a b : ℕ} (h : a = b) (g : dDGL.G a) : valG (bGZ b (h ▸ g)) = valG (bGZ a g) := by
  subst h; rfl

theorem bGZ_tG : ∀ i j (g : dDGL.G i) (h : dDGL.G j),
    bGZ (i + j) (dDGL.tG i j g h) = blockUnits i j (bGZ i g, bGZ j h)
  | 0, j, g, h => by
    apply valG_injective
    rw [valG_blockUnits]
    calc valG (bGZ (0 + j) (dDGL.tG 0 j g h))
        = valG (bGZ (0 + j) ((Nat.zero_add j).symm ▸ h)) :=
          congrArg (fun x => valG (bGZ (0 + j) x)) (dDGL.tG_unit_left j g h)
      _ = valG (bGZ j h) := valG_bGZ_cast _ _
      _ = blk 0 (valG (bGZ 0 g)) (valG (bGZ j h)) := by
        have hz : valG (bGZ 0 g) = fun _ _ => 0 := funext fun k => funext fun l => valG_zero_eq _ k l
        rw [hz, blk_zero_left]
  | M + 1, 0, g, h => by
    apply valG_injective
    have e : dDGL.tG (M + 1) 0 g h = g := dDGL.tG_unit_right (M + 1) g h
    rw [valG_blockUnits, e]
    have hz : valG (bGZ 0 h) = fun _ _ => 0 := funext fun k => funext fun l => valG_zero_eq _ k l
    rw [hz]
    funext k l
    simp only [Graded.blk]
    have hs := valG_supp (bGZ (M + 1) g)
    split_ifs with h1 h2 h2
    · rfl
    · exact hs k l (Or.inr (by omega))
    · exact hs k l (Or.inl (by omega))
    · exact hs k l (Or.inl (by omega))
  | M + 1, M' + 1, g, h => by
    show glTI (M + 1 + (M' + 1)) (glPtMulEquiv (M + 1 + (M' + 1)) (dDGL.tG (M + 1) (M' + 1) g h)) =
      blockUnits (M + 1) (M' + 1) (glTI (M + 1) (glPtMulEquiv (M + 1) g), glTI (M' + 1) (glPtMulEquiv (M' + 1) h))
    exact (congrArg (glTI (M + 1 + (M' + 1))) (glPtMulEquiv_tGAn M M' g h)).trans (glTI_blockGL _ _ _ _)

theorem bGZ_sig : ∀ i j (x : XZ i) (y : XZ j), bGZ (i + j) (sigZ i j x y) = sigU i j
  | 0, j, x, y => by rw [sigZ_unit_left, map_one, sigU_zero_left]
  | M + 1, 0, x, y => by rw [sigZ_unit_right, map_one, sigU_zero_right]
  | M + 1, M' + 1, x, y => by
    show glTI (M + 1 + (M' + 1)) (phiZ (M + 1 + M') (sigZ (M + 1) (M' + 1) x y)) = sigU (M + 1) (M' + 1)
    rw [phiZ_sigZ, glTI_permGL, permGL_symm_blockSwap]

end StableAdams.ArithmeticFractureSquare.Coherent
