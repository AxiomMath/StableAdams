module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Block permutations

`Equiv.Perm.inflate Q n` moves whole blocks of sizes `n` by `Q`; `Equiv.Perm.blockSum n τ` and
`Equiv.Perm.blockSum₂ σ τ` act inside each block.
-/

namespace Equiv.Perm

/-! ### Inflation -/

/-- The **inflation** `Q^[n]` of a permutation `Q` of `k` blocks of sizes `n`: the block
permutation sending the `i`-th element of block `a` to the `i`-th element of block `Q a` (whose
sizes are `n ∘ Q⁻¹`). -/
def inflate {k : ℕ} (Q : Perm (Fin k)) (n : Fin k → ℕ) : Perm (Fin (∑ a, n a)) :=
  ((finCongr (Equiv.sum_comp Q.symm n)).symm.trans (finSigmaFinEquiv.symm.trans
    ((Equiv.sigmaCongrLeft (β := fun b => Fin (n b)) Q.symm).trans finSigmaFinEquiv))).symm

lemma inflate_symm_apply {k : ℕ} (Q : Perm (Fin k)) (n : Fin k → ℕ) (a : Fin k)
    (i : Fin (n (Q.symm a))) :
    (inflate Q n).symm (Fin.cast (Equiv.sum_comp Q.symm n)
        (finSigmaFinEquiv (⟨a, i⟩ : Σ a, Fin (n (Q.symm a))))) =
      finSigmaFinEquiv (⟨Q.symm a, i⟩ : Σ b, Fin (n b)) := by
  simp [inflate]

/-! ### Block sums -/

/-- The **block sum** `τ₀ ⊕ ⋯ ⊕ τ_{k-1}` of permutations of blocks of sizes `n`, acting inside
each block. -/
def blockSum {k : ℕ} (n : Fin k → ℕ) (τ : ∀ a, Perm (Fin (n a))) : Perm (Fin (∑ a, n a)) :=
  (finSigmaFinEquiv.symm.trans (Equiv.sigmaCongrRight τ)).trans finSigmaFinEquiv

@[simp] lemma blockSum_apply {k : ℕ} (n : Fin k → ℕ) (τ : ∀ a, Perm (Fin (n a))) (a : Fin k)
    (i : Fin (n a)) :
    blockSum n τ (finSigmaFinEquiv (⟨a, i⟩ : Σ a, Fin (n a))) =
      finSigmaFinEquiv (⟨a, τ a i⟩ : Σ a, Fin (n a)) := by
  simp [blockSum, Equiv.sigmaCongrRight]

lemma blockSum_symm_apply {k : ℕ} (n : Fin k → ℕ) (τ : ∀ a, Perm (Fin (n a))) (a : Fin k)
    (i : Fin (n a)) :
    (blockSum n τ).symm (finSigmaFinEquiv (⟨a, i⟩ : Σ a, Fin (n a))) =
      finSigmaFinEquiv (⟨a, (τ a).symm i⟩ : Σ a, Fin (n a)) := by
  simp [blockSum, Equiv.sigmaCongrRight]

/-- The block sum `σ ⊕ τ` of two permutations, on `Fin (i + j)`. -/
def blockSum₂ {i j : ℕ} (σ : Perm (Fin i)) (τ : Perm (Fin j)) : Perm (Fin (i + j)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr σ τ)

@[simp] lemma blockSum₂_castAdd {i j : ℕ} (σ : Perm (Fin i)) (τ : Perm (Fin j)) (r : Fin i) :
    blockSum₂ σ τ (Fin.castAdd j r) = Fin.castAdd j (σ r) := by
  simp [blockSum₂, Equiv.permCongr_apply]

@[simp] lemma blockSum₂_natAdd {i j : ℕ} (σ : Perm (Fin i)) (τ : Perm (Fin j)) (r : Fin j) :
    blockSum₂ σ τ (Fin.natAdd i r) = Fin.natAdd i (τ r) := by
  simp [blockSum₂, Equiv.permCongr_apply]

lemma val_blockSum₂ {i j : ℕ} (σ : Perm (Fin i)) (τ : Perm (Fin j)) (x : Fin (i + j)) :
    (blockSum₂ σ τ x : ℕ) =
      if h : (x : ℕ) < i then (σ ⟨x, h⟩ : ℕ) else i + τ ⟨x - i, by omega⟩ := by
  induction x using Fin.addCases with
  | left a => simp [a.2]
  | right b => simp

end Equiv.Perm
