module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.GradeTree
public import StableAdams.Topology.Category.CGWH.Smash.Iterated.Permutation
import StableAdams.Topology.CWComplex.Classical.FlatSmashPower
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology Set
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.SmashPerm
open StableAdams.ConnectiveComplexKTheory.ContData
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration
namespace GradeTree

def ordered : (k : ℕ) → (Fin (k + 1) → ℕ) → GradeTree
  | 0, f => leaf (f 0)
  | k + 1, f => node (ordered k (Fin.init f)) (leaf (f (Fin.last (k + 1))))

theorem ordered_rank : ∀ (k : ℕ) (f : Fin (k + 1) → ℕ),
    (ordered k f).rank = ∑ i, (f i + 1)
  | 0, f => by simp [ordered, rank]
  | k + 1, f => by
    change (ordered k (Fin.init f)).rank + (f (Fin.last (k + 1)) + 1) = _
    rw [ordered_rank]
    exact (Fin.sum_univ_castSucc (fun i : Fin (k + 2) => f i + 1)).symm

variable (X : StableAdams.SectionedFibrationClassification.SmashPow.PtSSet.{u})

def orderedIndex : (k : ℕ) → (f : Fin (k + 1) → ℕ) →
    (space X (ordered k f)).Leaves → Fin (k + 1)
  | 0, _, _ => 0
  | k + 1, f, .inl i => (orderedIndex k (Fin.init f) i).castSucc
  | k + 1, _, .inr _ => Fin.last (k + 1)

theorem orderedIndex_bijective : ∀ (k : ℕ) (f : Fin (k + 1) → ℕ),
    Function.Bijective (orderedIndex X k f)
  | 0, _ => ⟨fun _ _ _ => @Subsingleton.elim PUnit inferInstance _ _, fun i =>
      ⟨PUnit.unit, by rw [Subsingleton.elim i 0]; rfl⟩⟩
  | k + 1, f => by
    obtain ⟨hi, hs⟩ := orderedIndex_bijective k (Fin.init f)
    refine ⟨?_, ?_⟩
    · rintro (i | ⟨⟩) (j | ⟨⟩) h
      · exact congrArg Sum.inl (hi (Fin.castSucc_injective _ h))
      · exact False.elim (Fin.castSucc_ne_last _ h)
      · exact False.elim (Fin.castSucc_ne_last _ h.symm)
      · rfl
    · intro i
      induction i using Fin.lastCases with
      | last => exact ⟨.inr PUnit.unit, rfl⟩
      | cast i =>
        obtain ⟨j, rfl⟩ := hs i
        exact ⟨.inl j, rfl⟩

def orderedEquiv (k : ℕ) (f : Fin (k + 1) → ℕ) :
    (space X (ordered k f)).Leaves ≃ Fin (k + 1) :=
  Equiv.ofBijective _ (orderedIndex_bijective X k f)

theorem ordered_family : ∀ (k : ℕ) (f : Fin (k + 1) → ℕ)
    (j : (space X (ordered k f)).Leaves),
    (space X (ordered k f)).fam j =
      (⟨RV X (f (orderedIndex X k f j) + 1),
        rpt X (f (orderedIndex X k f j) + 1)⟩ : PSpace.{u})
  | 0, _, _ => rfl
  | k + 1, f, .inl j => ordered_family k (Fin.init f) j
  | _ + 1, _, .inr _ => rfl

def rankCast {i j : ℕ} (h : i = j) : RV X i ≃ₜ RV X j := h ▸ Homeomorph.refl _

theorem rankCast_point {i j : ℕ} (h : i = j) :
    rankCast X h (rpt X i) = rpt X j := by subst h; rfl

def orderedFlatHomeo (k : ℕ) (f : Fin (k + 1) → ℕ) :
    Flat (fun i => (⟨RV X (f i + 1), rpt X (f i + 1)⟩ : PSpace.{u})) ≃ₜ
      RV X (∑ i, (f i + 1)) :=
  (Flat.permHomeo _ (orderedEquiv X k f)).trans
    ((Flat.congrHomeo (funext (ordered_family X k f)).symm).trans
      ((flatHomeo X (ordered k f)).trans (rankCast X (ordered_rank k f))))

theorem orderedFlatHomeo_mk (k : ℕ) (f : Fin (k + 1) → ℕ)
    (v : ∀ i, RV X (f i + 1)) :
    orderedFlatHomeo X k f (Flat.mk (F := fun i => (⟨RV X (f i + 1), rpt X (f i + 1)⟩ : PSpace.{u})) v) =
      rankCast X (ordered_rank k f)
        (tensor X (ordered k f) (fun j =>
          castPt (ordered_family X k f j).symm (v (orderedIndex X k f j)))) := by
  exact (congrArg (fun z => rankCast X (ordered_rank k f) (flatHomeo X (ordered k f) z))
    (Flat.congrHomeo_mk (funext (ordered_family X k f)).symm
      (fun j => v (orderedIndex X k f j)))).trans
    (congrArg (rankCast X (ordered_rank k f))
      (flatHomeo_mk X (ordered k f) _))

theorem orderedFlatHomeo_point (k : ℕ) (f : Fin (k + 1) → ℕ) :
    orderedFlatHomeo X k f (Flat.base _) = rpt X (∑ i, (f i + 1)) := by
  exact (congrArg (fun z => rankCast X (ordered_rank k f) (flatHomeo X (ordered k f) z))
    (StableAdams.ArithmeticFractureSquare.CWFlatSmash.congrHomeo_base (funext (ordered_family X k f)).symm)).trans
    ((congrArg (rankCast X (ordered_rank k f)) (flatHomeo_point X (ordered k f))).trans
      (rankCast_point X (ordered_rank k f)))

end GradeTree
end StableAdams.SectionedSmashFibration
