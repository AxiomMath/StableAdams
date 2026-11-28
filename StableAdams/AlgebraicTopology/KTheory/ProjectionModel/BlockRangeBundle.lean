module

public import StableAdams.Topology.VectorBundle.Classification.Uniqueness
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open Matrix Topology Bundle
open StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ProjectionKZeroComparison

variable {X : Type} [TopologicalSpace X] {n m N M : ℕ}

def leftVector (w : Fin (N + M) → ℂ) : Fin N → ℂ := fun i ↦ w (Fin.castAdd M i)
def rightVector (w : Fin (N + M) → ℂ) : Fin M → ℂ := fun i ↦ w (Fin.natAdd N i)

theorem append_split (w : Fin (N + M) → ℂ) :
    Fin.append (leftVector w) (rightVector w) = w := by
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
    simp [leftVector, rightVector]

theorem left_append (a : Fin N → ℂ) (b : Fin M → ℂ) :
    leftVector (Fin.append a b) = a := by ext; simp [leftVector]
theorem right_append (a : Fin N → ℂ) (b : Fin M → ℂ) :
    rightVector (Fin.append a b) = b := by ext; simp [rightVector]

theorem block_mulVec (A : Matrix (Fin N) (Fin N) ℂ) (B : Matrix (Fin M) (Fin M) ℂ)
    (a : Fin N → ℂ) (b : Fin M → ℂ) :
    bsum A B *ᵥ Fin.append a b = Fin.append (A *ᵥ a) (B *ᵥ b) := by
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, bsum, Fin.natAdd_eq_addNat]

def blockGrass (f : C(X, Grass n N)) (g : C(X, Grass m M)) :
    C(X, Grass (n + m) (N + M)) :=
  ⟨fun x ↦ gsum (f x) (g x), continuous_gsum.comp (f.continuous.prodMk g.continuous)⟩

abbrev BlockPair (f : C(X, Grass n N)) (g : C(X, Grass m M)) :=
  {p : PbOf f × PbOf g // p.1.1.1 = p.2.1.1}

theorem blockPair_mem (f : C(X, Grass n N)) (g : C(X, Grass m M))
    (p : BlockPair f g) :
    (blockGrass f g p.1.1.1.1).1 *ᵥ Fin.append p.1.1.1.2 p.1.2.1.2 =
      Fin.append p.1.1.1.2 p.1.2.1.2 := by
  change bsum (f p.1.1.1.1).1 (g p.1.1.1.1).1 *ᵥ _ = _
  rw [block_mulVec, p.1.1.2]
  have h : (g p.1.1.1.1).1 *ᵥ p.1.2.1.2 = p.1.2.1.2 := by
    rw [p.2]
    exact p.1.2.2
  rw [h]

theorem block_decomp (f : C(X, Grass n N)) (g : C(X, Grass m M))
    (p : PbOf (blockGrass f g)) :
    (f p.1.1).1 *ᵥ leftVector p.1.2 = leftVector p.1.2 ∧
      (g p.1.1).1 *ᵥ rightVector p.1.2 = rightVector p.1.2 := by
  have h := p.2
  change bsum (f p.1.1).1 (g p.1.1).1 *ᵥ p.1.2 = p.1.2 at h
  rw [← append_split p.1.2, block_mulVec] at h
  constructor
  · simpa only [left_append] using congrArg leftVector h
  · simpa only [right_append] using congrArg rightVector h

def blockForward (f : C(X, Grass n N)) (g : C(X, Grass m M)) :
    C(BlockPair f g, PbOf (blockGrass f g)) :=
  ⟨fun p ↦ ⟨(p.1.1.1.1, Fin.append p.1.1.1.2 p.1.2.1.2), blockPair_mem f g p⟩, by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · fun_prop
    · apply continuous_pi
      intro i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
        simp only [Fin.append_left, Fin.append_right] <;> fun_prop⟩

def blockBackward (f : C(X, Grass n N)) (g : C(X, Grass m M)) :
    C(PbOf (blockGrass f g), BlockPair f g) :=
  ⟨fun p ↦ ⟨(⟨(p.1.1, leftVector p.1.2), (block_decomp f g p).1⟩,
      ⟨(p.1.1, rightVector p.1.2), (block_decomp f g p).2⟩), rfl⟩, by
    apply Continuous.subtype_mk
    apply Continuous.prodMk <;> apply Continuous.subtype_mk <;>
      apply Continuous.prodMk
    · fun_prop
    · exact continuous_pi fun i ↦ by unfold leftVector; fun_prop
    · fun_prop
    · exact continuous_pi fun i ↦ by unfold rightVector; fun_prop⟩

def blockRangeHomeo (f : C(X, Grass n N)) (g : C(X, Grass m M)) :
    BlockPair f g ≃ₜ PbOf (blockGrass f g) where
  toFun := blockForward f g
  invFun := blockBackward f g
  left_inv p := by
    rcases p with ⟨⟨⟨⟨x, a⟩, ha⟩, ⟨⟨y, b⟩, hb⟩⟩, h⟩
    change x = y at h
    subst y
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change (x, leftVector (Fin.append a b)) = (x, a)
      rw [left_append]
    · apply Subtype.ext
      change (x, rightVector (Fin.append a b)) = (x, b)
      rw [right_append]
  right_inv p := by
    apply Subtype.ext
    change (p.1.1, Fin.append (leftVector p.1.2) (rightVector p.1.2)) = p.1
    rw [append_split]
  continuous_toFun := (blockForward f g).continuous
  continuous_invFun := (blockBackward f g).continuous

end StableAdams.ProjectionKZeroComparison
