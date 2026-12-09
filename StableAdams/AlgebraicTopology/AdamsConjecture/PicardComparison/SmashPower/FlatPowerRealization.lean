module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.SmashPowerIso
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.SmashPower StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.SmashPerm
open StableAdams.SectionedFibrationClassification.SmashPow StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ArithmeticFractureSquare.CWFlatSmash

noncomputable section
namespace StableAdams.SectionedSmashFibration
universe u
variable (X : StableAdams.GammaSpaceHomotopyTheory.PtSSet.{u}) (m : ℕ)

theorem fxFlatHomeo_quot_simplex {d : ℕ} (v : FinU.{u} (m+1) → X.obj (op ⦋d⦌))
    (t : stdSimplex ℝ (Fin (d+1))) :
    fxFlatHomeo X m (simplex (K := toSSet.obj (FX X (m+1))) (quot X v) t) =
      Flat.mk (fun i => simplex (K := toSSet.obj X) (v (ULift.up i)) t) := by
  let z := simplex (K := SSetPow (toSSet.obj X) (m+1)) (fun i => v (ULift.up i)) t
  have h : fxPowHomeo X m (simplex (K := toSSet.obj (FX X (m+1))) (quot X v) t) =
      SSet.toTop.map (qmap X m) z := by
    change SSet.toTop.map (toSSet.map (fxPowIso X m).hom) _ = _
    dsimp only [z]
    erw [simplex_naturality, simplex_naturality]
    exact congrArg (fun s => simplex (K := toSSet.obj (spow X m)) s t) (fxPowIso_quot X m _ v)
  apply (positiveHomeo (RP X) m).injective
  change positiveHomeo (RP X) m ((positiveHomeo (RP X) m).symm _) = _
  erw [Homeomorph.apply_symm_apply, h, powHomeo_q, positiveHomeo_mk]
  congr 1
  funext i
  exact congrArg (castPt _) (simplex_naturality (pr X _) _ _)

private theorem quot_surj {d : ℕ} (s : (toSSet.obj (FX X (m+1))) _⦋d⦌) :
    ∃ v : FinU.{u} (m+1) → X.obj (op ⦋d⦌), quot X v = s := by
  classical
  cases s with
  | none =>
    refine ⟨fun _ => pt X _, ?_⟩
    simp [quot]
  | some x =>
    refine ⟨x.val, ?_⟩
    simp [quot,x.property]

private def appendU {A : Type*} {i j : ℕ} (v : FinU.{u} i → A) (w : FinU.{u} j → A)
    (l : FinU.{u} (i+j)) := Sum.elim v w ((blockEquiv i j).symm l)

private theorem mul_quot {d i j : ℕ} (v : FinU.{u} (i+1) → X.obj (op ⦋d⦌))
    (w : FinU.{u} (j+1) → X.obj (op ⦋d⦌)) :
    mulS (X := X) (i := i+1) (j := j+1) (quot X v) (quot X w) =
      quot X (appendU v w) := by
  classical
  have h : (∀ l, appendU v w l ≠ pt X _) ↔
      (∀ l, v l ≠ pt X _) ∧ (∀ l, w l ≠ pt X _) := by
    constructor
    · intro H
      exact ⟨fun l => by simpa [appendU] using H (blockEquiv _ _ (.inl l)),
        fun l => by simpa [appendU] using H (blockEquiv _ _ (.inr l))⟩
    · rintro ⟨hv,hw⟩ l
      obtain ⟨s,rfl⟩ := (blockEquiv _ _).surjective l
      cases s <;> simp [appendU,hv,hw]
  by_cases hv : ∀ l, v l ≠ pt X _
  · by_cases hw : ∀ l, w l ≠ pt X _
    · simp only [quot, dite_eq_left hv, dite_eq_left hw, dite_eq_left (h.mpr ⟨hv,hw⟩)]
      exact mul_some _ _
    · have hn := mt (fun H => (h.mp H).2) hw
      simp only [quot, dite_eq_left hv, dite_eq_right hw, dite_eq_right hn]
      exact mul_none_right _
  · have hn := mt (fun H => (h.mp H).1) hv
    unfold quot
    rw [dite_eq_right hv, dite_eq_right hn]
    exact mul_none_left _

theorem fxFlatHomeo_tV (i j : ℕ) (x : RV X (i+1)) (y : RV X (j+1)) :
    blockHomeo (RP X) i j (fxFlatHomeo X (i+1+j) (tV X (i := i+1) (j := j+1) x y)) =
      TopSmash.mk (kPair (fxFlatHomeo X i x) (fxFlatHomeo X j y)) := by
  obtain ⟨d,s,t,u,rfl,rfl⟩ := pair_rep x y
  obtain ⟨v,rfl⟩ := quot_surj X i s
  obtain ⟨w,rfl⟩ := quot_surj X j t
  erw [tV_simplex, mul_quot, fxFlatHomeo_quot_simplex, fxFlatHomeo_quot_simplex,
    fxFlatHomeo_quot_simplex]
  let a := fun l : Fin (i+1) => simplex (K := toSSet.obj X) (v (ULift.up l)) u
  let b := fun l : Fin (j+1) => simplex (K := toSSet.obj X) (w (ULift.up l)) u
  have hv : (fun l => simplex (K := toSSet.obj X) (appendU v w (ULift.up l)) u) = Fin.append a b := by
    funext l
    induction l using Fin.addCases with
    | left l => simp [appendU,blockEquiv,a]
    | right l => simp [appendU,blockEquiv,b]
  erw [hv]
  exact blockHomeo_mk (RP X) i j a b

end StableAdams.SectionedSmashFibration
