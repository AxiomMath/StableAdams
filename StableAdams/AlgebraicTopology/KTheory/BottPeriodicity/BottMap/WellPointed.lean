module

import all TauCeti.Topology.Homotopy.Extension.Basic
import all Mathlib.Basic.Real.Basic
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottMap.BaseSliceNormalization
public import StableAdams.AlgebraicTopology.KTheory.AdamsOperation.Telescope.SingularSelfMap
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.AdamsOperation.Telescope.BottHomotopy
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottMap.Continuous
import StableAdams.Topology.Grassmannian.Schubert.LinearAlgebra
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The telescope is well pointed

* `y00`, `ιT00`: the one-point stage `G(0, 0)` of the telescope chain, whose image is the base point `tb`;
* **`hep_tb`**: `{tb} ⊆ T` has the homotopy extension property (into every space). The homotopy is built stage by stage
  along the chains `eT` (`chainHEP_eT`), starting from the given path on the point stage of the rank-zero
  component and from the constant homotopy on the other components, and glued over `I × T` (`glueTelL`).
-/

noncomputable section

open Matrix Set Topology StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv unitInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.SectionedFibrationClassification.Schubert TauCeti

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-! ### The point stage -/

/-- The point of the stage `G(0, 0)`. -/
def y00 : YT 0 0 := ⟨1, mem_grass_iff.2 ⟨Matrix.mul_one 1, conjTranspose_one, by simp [nT]⟩⟩

theorem ιT00 (y : YT 0 0) : (ιT 0 0).hom y = tb := by
  change stgT 0 ⟨0, stgG 0 0 y⟩ = stgT 0 ⟨0, qInf V0⟩
  congr 2

theorem ιT_eT_apply (d : ℤ) (k : ℕ) (P : YT d k) : (ιT d (k + 1)).hom ((eT d k).hom P) = (ιT d k).hom P := by
  rw [← ιT_eT d k]
  rfl

/-! ### Homotopy extension at the base point -/

section HEP

variable {Y : Type} [TopologicalSpace Y]

/-- The starting homotopies on the first stages. -/
def hStart (f : C(Tel, Y)) (γ : C(I, Y)) (d : ℤ) : C(YT d 0 × I, Y) :=
  ⟨fun p => if d = 0 then γ p.2 else f ((ιT d 0).hom p.1), by
    split_ifs
    · exact γ.continuous.comp continuous_snd
    · exact f.continuous.comp ((ιT d 0).hom.continuous.comp continuous_fst)⟩

theorem hStart_zero (f : C(Tel, Y)) (γ : C(I, Y)) (hγ : γ 0 = f tb) (d : ℤ) (x : YT d 0) :
    hStart f γ d (x, 0) = f ((ιT d 0).hom x) := by
  by_cases hd : d = 0
  · subst hd
    change (if (0 : ℤ) = 0 then γ 0 else f ((ιT 0 0).hom x)) = _
    rw [ite_T rfl, ιT00, hγ]
  · exact ite_F hd _ _

theorem step_ex (f : C(Tel, Y)) (d : ℤ) (k : ℕ) (h : C(YT d k × I, Y))
    (hh : ∀ x, h (x, 0) = f ((ιT d k).hom x)) :
    ∃ H : C(YT d (k + 1) × I, Y), (∀ P t, H ((eT d k).hom P, t) = h (P, t)) ∧
      ∀ x, H (x, 0) = f ((ιT d (k + 1)).hom x) :=
  chainHEP_eT d Y k h (f.comp (ιT d (k + 1)).hom) fun P => by
    rw [hh]
    exact congrArg f (ιT_eT_apply d k P)

/-- The stage homotopies. -/
def hSeq (f : C(Tel, Y)) (γ : C(I, Y)) (hγ : γ 0 = f tb) (d : ℤ) :
    (k : ℕ) → {H : C(YT d k × I, Y) // ∀ x, H (x, 0) = f ((ιT d k).hom x)}
  | 0 => ⟨hStart f γ d, hStart_zero f γ hγ d⟩
  | k + 1 => ⟨(step_ex f d k (hSeq f γ hγ d k).1 (hSeq f γ hγ d k).2).choose,
      (step_ex f d k (hSeq f γ hγ d k).1 (hSeq f γ hγ d k).2).choose_spec.2⟩

theorem hSeq_compat (f : C(Tel, Y)) (γ : C(I, Y)) (hγ : γ 0 = f tb) (d : ℤ) (k : ℕ) (P : YT d k) (t : I) :
    (hSeq f γ hγ d (k + 1)).1 ((eT d k).hom P, t) = (hSeq f γ hγ d k).1 (P, t) :=
  (step_ex f d k (hSeq f γ hγ d k).1 (hSeq f γ hγ d k).2).choose_spec.1 P t

/-- The stage homotopies, as maps on `I × stage`. -/
def gI (f : C(Tel, Y)) (γ : C(I, Y)) (hγ : γ 0 = f tb) (d : ℤ) (k : ℕ) : C(I × YT d k, Y) :=
  (hSeq f γ hγ d k).1.comp ⟨Prod.swap, continuous_swap⟩

theorem gI_compat (f : C(Tel, Y)) (γ : C(I, Y)) (hγ : γ 0 = f tb) (d : ℤ) (k : ℕ) :
    (gI f γ hγ d (k + 1)).comp ((ContinuousMap.id I).prodMap (eT d k).hom) = gI f γ hγ d k :=
  ContinuousMap.ext fun p => hSeq_compat f γ hγ d k p.2 p.1

end HEP

/-- **The telescope is well pointed.** -/
theorem hep_tb : HasHomotopyExtensionProperty ({tb} : Set Tel) := by
  intro Y _ f H hH
  let γ : C(I, Y) := ⟨fun t => H (t, ⟨tb, rfl⟩), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hγ : γ 0 = f tb := hH ⟨tb, rfl⟩
  have hG := glueTelL_ιT (gI f γ hγ) (gI_compat f γ hγ)
  refine ⟨glueTelL (gI f γ hγ) (gI_compat f γ hγ), fun x => ?_, fun t a => ?_⟩
  · obtain ⟨d, k, y, rfl⟩ := stage_point_lift x
    exact (congrArg (fun F => F (0, y)) (hG d k)).trans ((hSeq f γ hγ d k).2 y)
  · obtain ⟨a, ha⟩ := a
    obtain rfl : a = tb := ha
    have e : glueTelL (gI f γ hγ) (gI_compat f γ hγ) (t, tb) =
        glueTelL (gI f γ hγ) (gI_compat f γ hγ) (t, (ιT 0 0).hom y00) := by rw [ιT00]
    refine e.trans ((congrArg (fun F => F (t, y00)) (hG 0 0)).trans ?_)
    change (if (0 : ℤ) = 0 then γ t else f ((ιT 0 0).hom y00)) = _
    exact ite_T rfl _ _

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
