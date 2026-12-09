module

import all TauCeti.Topology.Algebra.UnitaryGroup
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

set_option backward.privateInPublic true

/-!
# The first-column fiber of the special unitary group

A special unitary matrix fixing the first standard basis vector is the block
sum of the identity on that vector and a smaller special unitary matrix.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUFiberBlock

private abbrev SU (n : ℕ) := Matrix.specialUnitaryGroup (Fin n) ℂ

private def blockMatrix (n : ℕ) (h : SU n) :
    Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 1 0 0 h.1

private theorem blockMatrix_mem (n : ℕ) (h : SU n) :
    blockMatrix n h ∈ Matrix.specialUnitaryGroup (Fin 1 ⊕ Fin n) ℂ := by
  have hh := Matrix.mem_specialUnitaryGroup_iff.mp h.2
  have hu : h.1 * star h.1 = 1 := Matrix.mem_unitaryGroup_iff.mp hh.1
  have hb : blockMatrix n h * star (blockMatrix n h) = 1 := by
    calc
      _ = Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 (h.1 * star h.1) := by
        simp [blockMatrix, Matrix.star_eq_conjTranspose,
          Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
      _ = 1 := by rw [hu, Matrix.fromBlocks_one]
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr hb, ?_⟩
  simpa [blockMatrix, Matrix.det_fromBlocks_zero₂₁] using hh.2

private def embeddedMatrix (n : ℕ) (h : SU n) :
    Matrix (Fin (1+n)) (Fin (1+n)) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (blockMatrix n h)

private theorem embeddedMatrix_mem (n : ℕ) (h : SU n) :
    embeddedMatrix n h ∈ Matrix.specialUnitaryGroup (Fin (1+n)) ℂ := by
  have hb := Matrix.mem_specialUnitaryGroup_iff.mp (blockMatrix_mem n h)
  have hu : blockMatrix n h * star (blockMatrix n h) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hb.1
  have hs : embeddedMatrix n h * star (embeddedMatrix n h) = 1 := by
    calc
      _ = Matrix.reindex finSumFinEquiv finSumFinEquiv
          (blockMatrix n h * star (blockMatrix n h)) := by
            simp [embeddedMatrix, Matrix.star_eq_conjTranspose,
              Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
      _ = 1 := by rw [hu]; exact Matrix.submatrix_one_equiv _
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr hs, ?_⟩
  simpa [embeddedMatrix, Matrix.det_reindex_self] using hb.2

/-- Put a smaller special unitary matrix in the lower-right block. -/
def tailEmbed (n : ℕ) : SU n → SU (1+n) :=
  fun h => ⟨embeddedMatrix n h, embeddedMatrix_mem n h⟩

/-- A finite special unitary matrix fixes the first column. -/
def FixesFirstColumn (n : ℕ) (g : SU (1+n)) : Prop :=
  ∀ i : Fin (1+n), g.1 i 0 = (1 : Matrix (Fin (1+n)) (Fin (1+n)) ℂ) i 0

private def splitMatrix (n : ℕ) (g : SU (1+n)) :
    Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ :=
  Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm g.1

private theorem splitMatrix_mem (n : ℕ) (g : SU (1+n)) :
    splitMatrix n g ∈ Matrix.specialUnitaryGroup (Fin 1 ⊕ Fin n) ℂ := by
  have hg := Matrix.mem_specialUnitaryGroup_iff.mp g.2
  have hu : g.1 * star g.1 = 1 := Matrix.mem_unitaryGroup_iff.mp hg.1
  have hs : splitMatrix n g * star (splitMatrix n g) = 1 := by
    calc
      _ = Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
          (g.1 * star g.1) := by
            simp [splitMatrix, Matrix.star_eq_conjTranspose,
              Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
      _ = 1 := by rw [hu]; exact Matrix.submatrix_one_equiv _
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr hs, ?_⟩
  simpa [splitMatrix, Matrix.det_reindex_self] using hg.2

private theorem splitMatrix_firstColumn (n : ℕ) (g : SU (1+n))
    (hg : FixesFirstColumn n g) (i : Fin 1 ⊕ Fin n) :
    splitMatrix n g i (Sum.inl 0) =
      (1 : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) i (Sum.inl 0) := by
  have h0 : (finSumFinEquiv (Sum.inl (0 : Fin 1)) : Fin (1+n)) = 0 := rfl
  have heq : (finSumFinEquiv i = (0 : Fin (1+n))) ↔ i = Sum.inl (0 : Fin 1) := by
    constructor
    · intro hi
      exact finSumFinEquiv.injective (hi.trans h0.symm)
    · intro hi
      subst i
      exact h0
  have h := hg (finSumFinEquiv i)
  simpa only [splitMatrix, Matrix.reindex_apply, Equiv.symm_symm,
    h0, Matrix.submatrix_apply, Matrix.one_apply, heq] using h

private theorem splitMatrix_block (n : ℕ) (g : SU (1+n))
    (hg : FixesFirstColumn n g) :
    splitMatrix n g = Matrix.fromBlocks 1 0 0 (splitMatrix n g).toBlocks₂₂ := by
  let M := splitMatrix n g
  have hA : M.toBlocks₁₁ = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    fin_cases i
    fin_cases j
    simpa [M, Matrix.toBlocks₁₁] using splitMatrix_firstColumn n g hg (Sum.inl 0)
  have hC : M.toBlocks₂₁ = (0 : Matrix (Fin n) (Fin 1) ℂ) := by
    ext i j
    fin_cases j
    simpa [M, Matrix.toBlocks₂₁] using splitMatrix_firstColumn n g hg (Sum.inr i)
  have hpre : M = Matrix.fromBlocks 1 M.toBlocks₁₂ 0 M.toBlocks₂₂ := by
    calc
      M = Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂
            M.toBlocks₂₁ M.toBlocks₂₂ := (Matrix.fromBlocks_toBlocks M).symm
      _ = _ := by rw [hA, hC]
  have hu := (Matrix.mem_specialUnitaryGroup_iff.mp (splitMatrix_mem n g)).1
  have hs : star M * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
  rw [hpre] at hs
  have hB := congrArg Matrix.toBlocks₁₂ hs
  simp [Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply] at hB
  rw [hB] at hpre
  exact hpre

private theorem splitMatrix_tail_mem (n : ℕ) (g : SU (1+n))
    (hg : FixesFirstColumn n g) :
    (splitMatrix n g).toBlocks₂₂ ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
  let M := splitMatrix n g
  let D := M.toBlocks₂₂
  have hmem := Matrix.mem_specialUnitaryGroup_iff.mp (splitMatrix_mem n g)
  have hu : M * star M = 1 := Matrix.mem_unitaryGroup_iff.mp hmem.1
  have hdet : M.det = 1 := hmem.2
  have hblock : M = Matrix.fromBlocks 1 0 0 D := splitMatrix_block n g hg
  rw [hblock] at hu hdet
  have hDunit : D * star D = 1 := by
    have h := congrArg Matrix.toBlocks₂₂ hu
    have h22one : Matrix.toBlocks₂₂
        (1 : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) =
        (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      simp [Matrix.toBlocks₂₂, Matrix.one_apply]
    simpa [h22one, Matrix.star_eq_conjTranspose,
      Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply] using h
  have hDdet : D.det = 1 := by
    simpa [Matrix.det_fromBlocks_zero₂₁] using hdet
  exact Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff.mpr hDunit, hDdet⟩

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUFiberBlock

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUFiberBlock

/-- The exact special unitary subgroup fixing the first standard column. -/
abbrev FirstColumnFiber (n : ℕ) : Type :=
  {g : SU (1+n) // FixesFirstColumn n g}


private theorem tailEmbed_fixesFirstColumn (n : ℕ) (h : SU n) :
    FixesFirstColumn n (tailEmbed n h) := by
  intro i
  have hzero : (finSumFinEquiv.symm (0 : Fin (1+n))) =
      Sum.inl (0 : Fin 1) := rfl
  have hcast : Fin.castAdd n (0 : Fin 1) = (0 : Fin (1+n)) := rfl
  let j : Fin 1 ⊕ Fin n := finSumFinEquiv.symm i
  have hij : i = finSumFinEquiv j := (finSumFinEquiv.apply_symm_apply i).symm
  rw [hij]
  cases j with
  | inl j =>
      fin_cases j
      simp [tailEmbed, embeddedMatrix, blockMatrix, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.one_apply, hzero, hcast]
  | inr j =>
      have hne : (Fin.natAdd 1 j : Fin (1+n)) ≠ 0 := by
        intro heq
        have hx : (Sum.inr j : Fin 1 ⊕ Fin n) = Sum.inl 0 := by
          apply finSumFinEquiv.injective
          simpa [hcast] using heq
        cases hx
      simp [tailEmbed, embeddedMatrix, blockMatrix, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.one_apply, hzero, hne]

/-- The inclusion viewed as a map onto the fixed-column fiber. -/
def tailEmbedFiber (n : ℕ) : SU n → FirstColumnFiber n :=
  fun h => ⟨tailEmbed n h, tailEmbed_fixesFirstColumn n h⟩

/-- Extract the lower-right special unitary block from a fixed-column matrix. -/
def fiberTail (n : ℕ) (g : FirstColumnFiber n) : SU n :=
  ⟨(splitMatrix n g.1).toBlocks₂₂, splitMatrix_tail_mem n g.1 g.2⟩

private theorem tailEmbed_fiberTail (n : ℕ) (g : FirstColumnFiber n) :
    tailEmbedFiber n (fiberTail n g) = g := by
  apply Subtype.ext
  apply Subtype.ext
  have hb := splitMatrix_block n g.1 g.2
  change embeddedMatrix n (fiberTail n g) = g.1.1
  ext i j
  have h := congrArg (fun M : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ =>
    M (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) hb
  simpa [embeddedMatrix, fiberTail, blockMatrix, splitMatrix,
    Matrix.reindex_apply, Matrix.submatrix_apply] using h.symm

/-- Continuous inclusion of the lower-right special unitary block. -/
theorem continuous_tailEmbedFiber (n : ℕ) : Continuous (tailEmbedFiber n) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  classical
  simp only [embeddedMatrix,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  cases hi : finSumFinEquiv.symm i with
  | inl i =>
    cases hj : finSumFinEquiv.symm j with
    | inl j =>
      simpa [blockMatrix, Matrix.fromBlocks, hi, hj] using
        (continuous_const : Continuous (fun _ : SU n =>
          (1 : Matrix (Fin 1) (Fin 1) ℂ) i j))
    | inr j =>
      simpa [blockMatrix, Matrix.fromBlocks, hi, hj] using
        (continuous_const : Continuous (fun _ : SU n => (0 : ℂ)))
  | inr i =>
    cases hj : finSumFinEquiv.symm j with
    | inl j =>
      simpa [blockMatrix, Matrix.fromBlocks, hi, hj] using
        (continuous_const : Continuous (fun _ : SU n => (0 : ℂ)))
    | inr j =>
      have h₁ : Continuous (fun h : SU n =>
          (h.1 : Matrix (Fin n) (Fin n) ℂ) i) :=
        (continuous_apply i).comp continuous_subtype_val
      have h₂ : Continuous (fun h : SU n =>
          (h.1 : Matrix (Fin n) (Fin n) ℂ) i j) :=
        (continuous_apply j).comp h₁
      simpa [blockMatrix, Matrix.fromBlocks, hi, hj] using h₂

/-- Continuous extraction of the lower-right special unitary block. -/
theorem continuous_fiberTail (n : ℕ) : Continuous (fiberTail n) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun g : FirstColumnFiber n =>
    g.1.1 (finSumFinEquiv (Sum.inr i))
      (finSumFinEquiv (Sum.inr j)))
  have hval : Continuous (fun g : FirstColumnFiber n =>
      (g.1.1 : Matrix (Fin (1+n)) (Fin (1+n)) ℂ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact (continuous_apply (finSumFinEquiv (Sum.inr j))).comp
    ((continuous_apply (finSumFinEquiv (Sum.inr i))).comp hval)

/-- The block inclusion itself is continuous. -/
theorem continuous_tailEmbed (n : ℕ) : Continuous (tailEmbed n) := by
  simpa [tailEmbedFiber, Function.comp_def] using
    (continuous_subtype_val.comp (continuous_tailEmbedFiber n))

/-- The block inclusion preserves the identity. -/
@[simp]
theorem tailEmbed_one (n : ℕ) : tailEmbed n 1 = 1 := by
  apply Subtype.ext
  change Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
      (1 : Matrix (Fin n) (Fin n) ℂ)) = 1
  rw [Matrix.fromBlocks_one]
  exact Matrix.submatrix_one_equiv finSumFinEquiv.symm

/-- A fixed-column special unitary matrix is exactly a block inclusion. -/
theorem tailEmbed_fiberTail_eq (n : ℕ) (g : FirstColumnFiber n) :
    tailEmbed n (fiberTail n g) = g.1 :=
  congrArg Subtype.val (tailEmbed_fiberTail n g)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUFiberBlock
