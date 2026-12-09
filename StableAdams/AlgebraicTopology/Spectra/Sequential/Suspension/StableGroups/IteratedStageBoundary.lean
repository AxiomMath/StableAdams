module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.StableGroups.RelativeStage
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.DirectedSystem
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Set Topology StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy

set_option backward.isDefEq.respectTransparency false

universe u

noncomputable section

namespace StableAdams.SequentialMappingCone.OrderedStableSuspension

open StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram
  StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderCWStructure.MV StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision

def absStageIter (E : Spectrum.{u}) (n t : ℕ) (a : triObj E n t 0) :
    (k : ℕ) → triObj E n (t + k) k
  | 0 => a
  | k + 1 => sStep E n (t + k) k (absStageIter E n t a k)

def higherStageIter (E : Spectrum.{u}) (n t : ℕ) (z : triObj E n (t + 1) 0) :
    (k : ℕ) → triObj E n (t + k + 1) k
  | 0 => z
  | k + 1 => sStep E n (t + k + 1) k (higherStageIter E n t z k)

def relStageIter {A B : Spectrum.{u}} (f : A ⟶ B) (n t : ℕ) (b : relStage f n t 0) :
    (k : ℕ) → relStage f n (t + k) k
  | 0 => b
  | k + 1 => relStageStep f n (t + k) k (relStageIter f n t b k)

variable {A B C D : Spectrum.{u}} (fi : A ⟶ B) (fg : A ⟶ C) (fi' : C ⟶ D)
  (fg' : B ⟶ D) (hw : fi ≫ fg' = fg ≫ fi')

theorem relStageJ_iter (n t : ℕ) (z : triObj D n (t + 1) 0) (b : relStage fi n t 0)
    (hb : relStageJ fi' n t 0 z = relStageE fi fg fi' fg' hw n t 0 b) (k : ℕ) :
    relStageJ fi' n (t + k) k (higherStageIter D n t z k) =
      (-1 : ℤ) ^ k • relStageE fi fg fi' fg' hw n (t + k) k (relStageIter fi n t b k) := by
  induction k with
  | zero => simpa [higherStageIter, relStageIter] using hb
  | succ k ih =>
    change relStageJ fi' n (t + k + 1) (k + 1)
      (sStep D n (t + k + 1) k (higherStageIter D n t z k)) = _
    rw [relStageJ_step, ih, map_zsmul, ← relStageE_step]
    simp only [relStageIter, pow_succ, mul_neg_one, neg_smul]
    rfl

variable [∀ n, Mono (PtSSet.toSSet.map (fi.f n))]

theorem relStageBoundary_iter (n t : ℕ) (b : relStage fi n t 0) (k : ℕ) :
    relStageBoundary fi n (t + k) k (relStageIter fi n t b k) =
      absStageIter A n t (relStageBoundary fi n t 0 b) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change relStageBoundary fi n (t + k + 1) (k + 1)
      (relStageStep fi n (t + k) k (relStageIter fi n t b k)) = _
    rw [relStageBoundary_step, ih]
    rfl

theorem stDelta_of_witness (n t k : ℕ) (z : triObj D n (t + 1) k)
    (b : relStage fi n t k)
    (hb : relStageJ fi' n t k z = relStageE fi fg fi' fg' hw n t k b)
    (he : Function.Bijective (eRel t (eS fi fg fi' fg' hw n k))) :
    stDelta fi fg fi' fg' hw n t k he z = relStageBoundary fi n t k b := by
  change (φA fi n k (t + 1)).symm (Additive.ofMul
    (RelHomotopyGroup.bdHom (t + 1) _ _ _
      ((MulEquiv.ofBijective (eRel t (eS fi fg fi' fg' hw n k)) he).symm
        (relStageJ fi' n t k z).toMul))) = _
  rw [hb]
  change (φA fi n k (t + 1)).symm (Additive.ofMul
    (RelHomotopyGroup.bdHom (t + 1) _ _ _
      ((MulEquiv.ofBijective (eRel t (eS fi fg fi' fg' hw n k)) he).symm
        ((MulEquiv.ofBijective (eRel t (eS fi fg fi' fg' hw n k)) he) b.toMul)))) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

theorem stDelta_iter (n t : ℕ) (z : triObj D n (t + 1) 0) (b : relStage fi n t 0)
    (hb : relStageJ fi' n t 0 z = relStageE fi fg fi' fg' hw n t 0 b) (k : ℕ)
    (he : Function.Bijective (eRel (t + k) (eS fi fg fi' fg' hw n k))) :
    stDelta fi fg fi' fg' hw n (t + k) k he (higherStageIter D n t z k) =
      (-1 : ℤ) ^ k • absStageIter A n t (relStageBoundary fi n t 0 b) k := by
  have hj := relStageJ_iter fi fg fi' fg' hw n t z b hb k
  rw [← map_zsmul] at hj
  rw [stDelta_of_witness fi fg fi' fg' hw _ _ _ _ _ hj he, map_zsmul,
    relStageBoundary_iter]

theorem deltaC_iter (h : ∀ n, IsPushout (fg.f n) (fi.f n) (fi'.f n) (fg'.f n))
    (n t : ℕ) (z : triObj D n (t + 1) 0) (b : relStage fi n t 0)
    (hb : relStageJ fi' n t 0 z = relStageE fi fg fi' fg' hw n t 0 b)
    (k : ℕ) (hk : 3 ≤ k) (ht : t + k + 4 < 2 * k - 2) :
    deltaC fi fg fi' fg' h hw n (t + k) k hk ht (higherStageIter D n t z k) =
      (-1 : ℤ) ^ n • absStageIter A n t (relStageBoundary fi n t 0 b) k := by
  change (-1 : ℤ) ^ (n + k) • stDelta fi fg fi' fg' hw n (t + k) k _
    (higherStageIter D n t z k) = _
  rw [stDelta_iter fi fg fi' fg' hw n t z b hb k, smul_smul]
  congr 1
  rw [pow_add, mul_assoc, ← pow_two, ← pow_mul, mul_comm k 2, pow_mul]
  norm_num

end StableAdams.SequentialMappingCone.OrderedStableSuspension
