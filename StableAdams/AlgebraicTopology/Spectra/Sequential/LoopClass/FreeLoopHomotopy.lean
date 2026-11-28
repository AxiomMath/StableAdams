module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.StabilizationHom
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Naturality
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.NormalizationBasepointChange
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Ordered stable trace of a free loop homotopy

A jointly continuous square with a moving common endpoint passes through the
actual suspension-loop maps, basepoint change, normalization and ordered colimit.
-/

open CategoryTheory Topology Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SequentialTrace
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.StableTraceBasepointNormalization
open scoped unitInterval Topology.Homotopy
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.StableTraceFreeLoop

variable (E : Spectrum.{u}) {x y : |toSSet.obj (E.E 0)|}
  (w : Path x y) (p : Path x x) (q : Path y y)

/-- The moving vertex follows the literal iterated structure maps. -/
def iterVertexPath (n : ℕ) : Path (iterPoint E x n) (iterPoint E y n) where
  toContinuousMap := (iterPointMap E n).comp w.toContinuousMap
  source' := by
    change iterPointMap E n (w 0) = iterPoint E x n
    rw [w.source, iterPointMap_apply]
  target' := by
    change iterPointMap E n (w 1) = iterPoint E y n
    rw [w.target, iterPointMap_apply]

@[simp] theorem iterVertexPath_apply (n : ℕ) (t : unitInterval) :
    iterVertexPath E w n t = iterPoint E (w t) n := iterPointMap_apply E n (w t)

/-- The entire free-loop square, with its actual ordered singleton cube coordinate. -/
def iterLoopSquare (H : C(unitInterval × unitInterval, |toSSet.obj (E.E 0)|))
    (n : ℕ) : C(Cube 1 × unitInterval,
      Ω^ (Fin n) (|toSSet.obj (E.E n)|) (E.rb n)) :=
  (iterPointMap E n).comp (H.comp
    ⟨fun t => (t.2, t.1 0), continuous_snd.prodMk
      ((continuous_apply (0 : Fin 1)).comp continuous_fst)⟩)

/-- A joint square computes actual basepoint change of every iterated loop class. -/
theorem iterLoopClass_square
    (H : C(unitInterval × unitInterval, |toSSet.obj (E.E 0)|))
    (hp : ∀ t, H (0, t) = p t) (hq : ∀ t, H (1, t) = q t)
    (hb : ∀ t, H (t, 0) = w t ∧ H (t, 1) = w t) (n : ℕ) :
    basepointChange (iterVertexPath E w n) 1 (iterLoopClass E p n) =
      iterLoopClass E q n := by
  let γ := (genLoopEquivOfUnique (Fin 1)).symm (iterLoop E p n)
  have hL : IsPathLift (iterVertexPath E w n) γ (iterLoopSquare E H n) := by
    constructor
    · intro z
      change iterPointMap E n (H (0, z 0)) = iterLoop E p n (z default)
      rw [hp, iterPointMap_apply, iterLoop_apply]
      rfl
    · rintro z ⟨i, hi | hi⟩ t <;> rw [Subsingleton.elim i 0] at hi
      · change iterPointMap E n (H (t, z 0)) = iterVertexPath E w n t
        rw [hi, (hb t).1, iterPointMap_apply, iterVertexPath_apply]
      · change iterPointMap E n (H (t, z 0)) = iterVertexPath E w n t
        rw [hi, (hb t).2, iterPointMap_apply, iterVertexPath_apply]
  change basepointChange (iterVertexPath E w n) 1 ⟦γ⟧ = _
  rw [basepointChange_mk _ γ hL]
  apply congrArg Quotient.mk''
  apply GenLoop.ext
  intro z
  change iterPointMap E n (H (1, z 0)) = iterLoop E q n (z default)
  rw [hq, iterPointMap_apply, iterLoop_apply]
  rfl

/-- Normalization removes the moving vertex before the trace coordinate is put first. -/
theorem translatedStage_square
    (H : C(unitInterval × unitInterval, |toSSet.obj (E.E 0)|))
    (hp : ∀ t, H (0, t) = p t) (hq : ∀ t, H (1, t) = q t)
    (hb : ∀ t, H (t, 0) = w t ∧ H (t, 1) = w t) (n : ℕ) :
    translatedStage E p n = translatedStage E q n := by
  unfold translatedStage
  rw [← iterLoopClass_square E w p q H hp hq hb (n + 1),
    StableTraceBasepointNormalization.normalizedClass_basepointChange]

/-- The actual ordered stable trace is invariant under a jointly continuous free-loop square. -/
theorem stableTrace_square
    (H : C(unitInterval × unitInterval, |toSSet.obj (E.E 0)|))
    (hp : ∀ t, H (0, t) = p t) (hq : ∀ t, H (1, t) = q t)
    (hb : ∀ t, H (t, 0) = w t ∧ H (t, 1) = w t) :
    stableTrace E p = stableTrace E q := by
  unfold stableTrace stableStage
  rw [translatedStage_square E w p q H hp hq hb]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.StableTraceFreeLoop
