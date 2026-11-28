module

public import StableAdams.Topology.Grassmannian.CWType.StabilizationDeformation
public import StableAdams.Topology.Grassmannian.CWType.SequentialUnion
public import StableAdams.Topology.Homotopy.MappingPathSpace.WellPointed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import StableAdams.Topology.Homotopy.Path.Naturality
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open Topology Set unitInterval
open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.NDR
open StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.CWHEP

universe w

namespace StableAdams.SequentialMappingCone.GrassmannianPadding

variable {n N : ℕ}

def zeroFunction : C(Grass n (N + 1), I) :=
  ⟨fun P ↦ projI (2 * lastSize P),
    continuous_projI.comp (continuous_const.mul continuous_lastSize)⟩

theorem zeroFunction_eq_zero_iff (P : Grass n (N + 1)) :
    zeroFunction P = 0 ↔ P ∈ range (aG : Grass n N → Grass n (N + 1)) := by
  change projI (2 * lastSize P) = 0 ↔ _
  rw [projI_eq_zero_iff, ← lastSize_eq_zero_iff]
  constructor
  · intro h
    have := lastSize_nonneg P
    linarith
  · intro h
    rw [h]
    norm_num

theorem zeroFunction_lt_one (P : Grass n (N + 1)) (h : zeroFunction P < 1) :
    lastSize P < 1 / 2 := by
  by_contra hn
  have hp : projI (2 * lastSize P) = 1 := StableAdams.ArithmeticFractureSquare.PathModels.projI_of_one_le (by linarith)
  change projI (2 * lastSize P) < 1 at h
  rw [hp] at h
  exact lt_irrefl _ h

def paddingNDR (n N : ℕ) : NDRPair (range (aG : Grass n N → Grass n (N + 1))) :=
  NDRPairOfTimeOne zeroFunction push
    (by ext P; exact zeroFunction_eq_zero_iff P)
    push_zero push_fix (fun P h ↦ push_one_mem P (zeroFunction_lt_one P h))

theorem padding_isClosedHEP (n N : ℕ) :
    IsClosedHEP.{w} (range (aG : Grass n N → Grass n (N + 1))) :=
  (paddingNDR n N).isClosedHEP

theorem padding_hasHEP (n N : ℕ) : HasHEP.{w} (GrassmannianTail.grassStep n N) := by
  let e : Grass n N ≃ₜ range (aG : Grass n N → Grass n (N + 1)) :=
    isClosedEmbedding_aG.isEmbedding.toHomeomorph
  have h : GrassmannianTail.grassStep n N =
      (incl (range (aG : Grass n N → Grass n (N + 1)))).comp (e : C(_, _)) := rfl
  rw [h]
  exact HasHEP.comp' (hasHEP_homeomorph e) (padding_isClosedHEP n N).2

theorem grass_pointed_cw_type_of_finite_cw (n : ℕ) (P₀ : Grass n n)
    (hcw : ∀ k, HasPointedCWType (Grass n (n + k))
      (emb (GrassmannianTail.tailStep (GrassmannianTail.grassStep n) n)
        (Nat.zero_le k) P₀)) :
    HasPointedCWType (Ginf n) (stgG n n P₀) :=
  GrassmannianTail.grass_pointed_cw_type_of_finite_inputs n P₀
    (fun k ↦ padding_hasHEP n (n + k)) hcw

end StableAdams.SequentialMappingCone.GrassmannianPadding
