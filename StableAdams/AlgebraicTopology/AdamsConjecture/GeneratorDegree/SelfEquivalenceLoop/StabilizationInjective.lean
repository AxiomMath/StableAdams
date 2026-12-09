module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.StabilizationHom
public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.Basic
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.BottomClassCoordinate
import StableAdams.Tactic.Extensions

@[expose] public section

/-! Injectivity of tensoring by the unit at positive rank in the literal May model. -/

open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.SmashPower StableAdams.ConnectiveComplexKTheory.ContData

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory

/-- A slice of the smash quotient at a non-basepoint retains its first coordinate. -/
theorem topSmash_mk_right_injective {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] {a₀ : A} {b₀ : B} (y : B) (hy : y ≠ b₀) :
    Function.Injective (fun x : A => TopSmash.mk (a₀ := a₀) (b₀ := b₀) (kpair x y)) := by
  classical
  let readPair (z : KSpace (A × B)) :=
    if (show A × B from z).2 = y then (show A × B from z).1 else a₀
  have readWedge (z : KSpace (A × B))
      (hz : (show A × B from z).1 = a₀ ∨ (show A × B from z).2 = b₀) :
      readPair z = a₀ := by
    rcases hz with hz | hz
    · simp [readPair, hz]
    · simp [readPair, hz, Ne.symm hy]
  let readSmash : TopSmash a₀ b₀ → A :=
    Quot.lift readPair (fun p q h => (readWedge p h.1).trans (readWedge q h.2).symm)
  apply Function.LeftInverse.injective (g := readSmash)
  intro x
  change (if y = y then x else a₀) = x
  simp

end StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.SectionedFibrationClassification.CBar

/-- The realized unary localized sphere has a point away from its literal mark. -/
theorem originalMayUnary_exists_ne_mark (p : ℕ) [Fact p.Prime] :
    ∃ y : RV (singularLocalTwoSphere p) 1, y ≠ rpt (singularLocalTwoSphere p) 1 := by
  by_contra! h
  let X := singularLocalTwoSphere p
  let : Subsingleton (RV X 1) := ⟨fun a b => (h a).trans (h b).symm⟩
  let : Subsingleton (GenLoop (Fin 2) (RV X 1) (rpt X 1)) :=
    ⟨fun a b => Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩
  have hPi : Subsingleton (HomotopyGroup (Fin 2) (RV X 1) (rpt X 1)) :=
    ⟨fun a b => Quotient.inductionOn₂ a b (fun a b => by rw [Subsingleton.elim a b])⟩
  let : Subsingleton (Additive (HomotopyGroup (Fin 2) (RV X 1) (rpt X 1))) := hPi
  let : Subsingleton (StableAdams.ArithmeticFractureSquare.PLocal.R p) :=
    (originalMayPositivePiCoord p 0).surjective.subsingleton
  exact zero_ne_one (Subsingleton.elim (0 : StableAdams.ArithmeticFractureSquare.PLocal.R p) 1)

end StableAdams.SectionedFibrationClassification.CBar

namespace StableAdams.EvenPicardSpectrum

/-- Evaluation on a slice at a non-basepoint detects the original self-equivalence. -/
theorem selfEqTensorOneHom_positive_injective (X : SmashPow.PtSSet.{1}) (j : ℕ)
    (y : RV X 1) (hy : y ≠ rpt X 1) : Function.Injective (selfEqTensorOneHom X (j+1)) := by
  intro f g hfg
  apply seq_ext
  intro x
  let e := eP X j 0
  let z := e.symm (TopSmash.mk (kpair x y))
  have eval (a : SM X (j+1)) :
      e (sv (selfEqTensorOneHom X (j+1) a) z) = TopSmash.mk (kpair (sv a x) y) := by
    change e (e.symm (smMap (sv a) (sv 1) (sv_base a) (sv_base 1)
      (e (e.symm (TopSmash.mk (kpair x y)))))) = _
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, smMap_mk, sv_one]
  exact topSmash_mk_right_injective y hy ((eval f).symm.trans
    ((congrArg (fun a : SM X (j+2) => e (sv a z)) hfg).trans (eval g)))

end StableAdams.EvenPicardSpectrum
