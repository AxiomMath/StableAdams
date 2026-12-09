module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.FiberSequence.StageCollapse
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ReduceModChar
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra
open scoped unitInterval Topology Topology.Homotopy Simplicial
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.Whitehead
open StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision

noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false

namespace StableAdams.FiberQuotientStableEquivalence

variable {P E T Q : Spectrum.{u}} (i : P ⟶ E) (t : P ⟶ T) (f : E ⟶ Q) (c : T ⟶ Q)
  (hT : IsTerminal T) (hw : i ≫ f = t ≫ c)

theorem stageCollapse_cast (n d k k' : ℕ) (h : k = k') (z : RelativeStage i n d k) :
    stageCollapse i t f c hT hw n d k' (cast (congrArg (RelativeStage i n d) h) z) =
      eqToHom (congrArg (triObj Q n d) h) (stageCollapse i t f c hT hw n d k z) := by
  subst h
  rfl

def nextRelative (n d m : ℕ) (hlt : n < m)
    (z : RelativeStage i n d (m - n)) : RelativeStage i (n + 1) d (m - (n + 1)) :=
  StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup.RelHomotopyGroup.mapHom d (σPair i n (m - (n + 1)))
    (cast (congrArg (RelativeStage i n d) (show m - n = m - (n + 1) + 1 by omega)) z)

theorem stageCollapse_next (q : ℤ) (n m : ℕ) (hlt : n < m)
    (z : RelativeStage i n (triDeg q m) (m - n)) :
    stageCollapse i t f c hT hw (n + 1) (triDeg q m) (m - (n + 1))
        (nextRelative i n (triDeg q m) m hlt z) =
      nTrans Q q n m hlt (stageCollapse i t f c hT hw n (triDeg q m) (m - n) z) := by
  unfold nextRelative nTrans
  rw [stageCollapse_sigma, stageCollapse_cast]
  · rfl
  · omega

theorem colim_nTrans (q : ℤ) (n m : ℕ) (hn : triN q ≤ n) (hlt : n < m)
    (z : triG Q q n m) :
    colimit.ι (triFunctor Q q) ⟨(n + 1, m), by omega, by omega⟩ (nTrans Q q n m hlt z) =
      colimit.ι (triFunctor Q q) ⟨(n, m), hn, hlt.le⟩ z := by
  let p : Tq q := ⟨(n, m), hn, hlt.le⟩
  let p' : Tq q := ⟨(n + 1, m), by omega, by omega⟩
  have hle : p ≤ p' := ⟨by dsimp [p, p']; omega, le_rfl⟩
  have he : (triFunctor Q q).map (homOfLE hle) = nTrans Q q n m hlt := by
    change triTrans Q q hle = _
    rw [triTrans_eq_path]
    change path Q q n m hn hlt.le (n + 1 - n) (m - m) _ ≫ eqToHom _ = _
    have hc := path_congr Q q n m hn hlt.le (n + 1 - n) 1 (m - m) 0
      (by omega) (Nat.sub_self m) (by omega) (by omega)
      (X := triG Q q (n + 1) m) (by congr 2 <;> omega) (by simp)
    rw [hc]
    simp only [path, mIter, nIter, Nat.add_zero, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  have hcomp := colimit.w (triFunctor Q q) (homOfLE hle)
  rw [he] at hcomp
  exact congrArg (fun h : triG Q q n m ⟶ colimit (triFunctor Q q) ↦ h z) hcomp

variable {B : Spectrum.{u}} (p : E ⟶ B) (b : T ⟶ B)
  (hpb : IsPullback i t p b) (hp : Spectrum.IsLevelFibration p)

include hp in
theorem stageCollapse_kernel_zero (n d k : ℕ) (hk : k = 0)
    (z : RelativeStage i n d k)
    (hz : stageCollapse i t p b hT hpb.w n d k z = 0) :
    stageCollapse i t f c hT hw n d k z = 0 := by
  subst k
  have he : z = 1 := stageCollapse_base_injective i t p b hT hpb.w hp hpb n d
    (hz.trans (stageCollapse_one i t p b hT hpb.w n d 0).symm)
  rw [he, stageCollapse_one]

include hp in
theorem stage_kernel_colim_zero (q : ℤ) (n m : ℕ) (hn : triN q ≤ n) (hnm : n ≤ m)
    (z : RelativeStage i n (triDeg q m) (m - n))
    (hz : stageCollapse i t p b hT hpb.w n (triDeg q m) (m - n) z = 0) :
    colimit.ι (triFunctor Q q) ⟨(n, m), hn, hnm⟩
      (stageCollapse i t f c hT hw n (triDeg q m) (m - n) z) = 0 := by
  by_cases h : n = m
  · subst n
    have he := stageCollapse_kernel_zero i t f c hT hw p b hpb hp
      m (triDeg q m) (m - m) (Nat.sub_self m) z hz
    exact (congrArg (fun z ↦ colimit.ι (triFunctor Q q) ⟨(m, m), hn, hnm⟩ z) he).trans
      (map_zero (colimit.ι (triFunctor Q q) _).hom)
  · have hlt : n < m := by omega
    let z' := nextRelative i n (triDeg q m) m hlt z
    have hz' : stageCollapse i t p b hT hpb.w (n + 1) (triDeg q m) (m - (n + 1)) z' = 0 := by
      rw [stageCollapse_next, hz]
      exact map_zero (nTrans B q n m hlt).hom
    have ih := stage_kernel_colim_zero q (n + 1) m
      (by omega) (by omega) z' hz'
    rw [stageCollapse_next, colim_nTrans (Q := Q) q n m hn hlt] at ih
    exact ih
termination_by m - n

end StableAdams.FiberQuotientStableEquivalence
