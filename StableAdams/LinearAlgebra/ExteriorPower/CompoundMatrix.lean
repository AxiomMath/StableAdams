module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Exterior powers of complex matrices

For `k : ℕ` and a complex `a × b` matrix `A`, `extM k A` is the matrix of the `k`-th exterior power
`⋀ᵏ A : ⋀ᵏ ℂᵇ → ⋀ᵏ ℂᵃ` (`exteriorPower.map`) in the bases `e_s = e_{s₁} ∧ ⋯ ∧ e_{s_k}` indexed by the
`k`-subsets `s` (`Basis.exteriorPower`):

* `extM_mul`, `extM_one`: functoriality `⋀ᵏ(A B) = ⋀ᵏ A ⋀ᵏ B`, `⋀ᵏ 1 = 1` (this is the Cauchy–Binet formula);
* **`extM_apply`**: the entries are the `k × k` minors, `(⋀ᵏ A)_{s,t} = det A[s,t]`;
* `extM_conjTranspose`: `⋀ᵏ (Aᴴ) = (⋀ᵏ A)ᴴ`; `continuous_extM`;
* `extM_frame`, `extM_qMat`: an orthonormal frame `V` (`Vᴴ V = 1`) has orthonormal exterior power, and
  `⋀ᵏ (V Vᴴ) = ⋀ᵏ V (⋀ᵏ V)ᴴ`;
* `card_sub`: there are `n.choose k` subsets.
-/

noncomputable section

open Matrix Module

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams

variable (k : ℕ)

/-- The `k`-subsets of `Fin a`. -/
abbrev Sub (a : ℕ) : Type := Set.powersetCard (Fin a) k

/-- The basis `e_s` of `⋀ᵏ ℂᵃ`. -/
abbrev bas (a : ℕ) : Basis (Sub k a) ℂ (⋀[ℂ]^k (Fin a → ℂ)) := (Pi.basisFun ℂ (Fin a)).exteriorPower k

/-- **The `k`-th exterior power of a complex matrix**, in the bases `e_s`. -/
def extM {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℂ) : Matrix (Sub k a) (Sub k b) ℂ :=
  LinearMap.toMatrix (bas k b) (bas k a) (exteriorPower.map k (Matrix.toLin' A))

theorem extM_mul {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℂ) (B : Matrix (Fin b) (Fin c) ℂ) :
    extM k (A * B) = extM k A * extM k B := by
  unfold extM
  rw [Matrix.toLin'_mul, exteriorPower.map_comp, LinearMap.toMatrix_comp _ (bas k b)]

theorem extM_one (a : ℕ) : extM k (1 : Matrix (Fin a) (Fin a) ℂ) = 1 := by
  unfold extM
  rw [Matrix.toLin'_one, exteriorPower.map_id, LinearMap.toMatrix_id]

/-- The sorted enumeration of a `k`-subset. -/
abbrev ord {a : ℕ} (s : Sub k a) : Fin k → Fin a := Set.powersetCard.ofFinEmbEquiv.symm s

/-- **The entries of `⋀ᵏ A` are the `k × k` minors.** -/
theorem extM_apply {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℂ) (s : Sub k a) (t : Sub k b) :
    extM k A s t = (A.submatrix (ord k s) (ord k t)).det := by
  unfold extM
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti, exteriorPower.ιMultiDual_apply_ιMulti,
    ← Matrix.det_transpose]
  congr 1
  ext i j
  simp [Matrix.toLin'_apply, Matrix.mulVec, ord]

theorem extM_conjTranspose {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℂ) : extM k Aᴴ = (extM k A)ᴴ := by
  ext s t
  rw [extM_apply, conjTranspose_apply, extM_apply, ← Matrix.det_conjTranspose, conjTranspose_submatrix]

theorem continuous_extM {a b : ℕ} : Continuous (extM k : Matrix (Fin a) (Fin b) ℂ → _) := by
  have e : (extM k : Matrix (Fin a) (Fin b) ℂ → _) = fun A s t => (A.submatrix (ord k s) (ord k t)).det :=
    funext fun A => funext fun s => funext fun t => extM_apply k A s t
  rw [e]
  exact continuous_pi fun s => continuous_pi fun t =>
    (continuous_id.matrix_submatrix _ _).matrix_det

/-- An orthonormal frame has an orthonormal exterior power. -/
theorem extM_frame {a b : ℕ} {V : Matrix (Fin a) (Fin b) ℂ} (hV : Vᴴ * V = 1) :
    (extM k V)ᴴ * extM k V = 1 := by
  rw [← extM_conjTranspose, ← extM_mul, hV, extM_one]

theorem extM_qMat {a b : ℕ} (V : Matrix (Fin a) (Fin b) ℂ) : extM k (V * Vᴴ) = extM k V * (extM k V)ᴴ := by
  rw [extM_mul, extM_conjTranspose]

/-- **There are `n.choose k` subsets.** -/
theorem card_sub (n : ℕ) : Fintype.card (Sub k n) = n.choose k := by
  rw [Fintype.card_of_subtype (Finset.powersetCard k (Finset.univ : Finset (Fin n)))
    (fun s => by simp [Finset.mem_powersetCard]), Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams
