module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.FrameAction
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.UltrametricParameters
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Continuity of the stratumwise tensor

* `continuous_blockGL`: the block-sum frame `GL_a × GL_b → GL_{a+b}` is continuous;
* `continuous_appStr`: the juxtaposed block string is continuous in both strings (`appStr`);
* `continuous_parTens`: the juxtaposed cube parameter is continuous (`parTens`);
* `stratTens`, **`continuous_stratTens`**: the pre-space tensor (`preTens`) restricted to a pair of composition
  strata is continuous on the k-ification of the product of the k-ified strata.
-/

open unitInterval Matrix StableAdams.AlgebraicPermutativeCategories MulOpposite StableAdams.SectionedFibrationClassification Topology
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

theorem continuous_blockMat {a b : ℕ} :
    Continuous fun p : Matrix (Fin a) (Fin a) ℂ × Matrix (Fin b) (Fin b) ℂ => StableAdams.AlgebraicPermutativeCategories.blockMat p.1 p.2 := by
  unfold StableAdams.AlgebraicPermutativeCategories.blockMat
  exact (Continuous.matrix_fromBlocks continuous_fst continuous_const continuous_const continuous_snd).matrix_submatrix
    _ _

/-- The block-sum frame is continuous. -/
theorem continuous_blockGL {a b : ℕ} :
    Continuous fun p : GL (Fin a) ℂ × GL (Fin b) ℂ => StableAdams.AlgebraicPermutativeCategories.blockGL (i := a) (j := b) p := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact continuous_blockMat.comp ((Units.continuous_val.comp continuous_fst).prodMk
      (Units.continuous_val.comp continuous_snd))
  · exact continuous_blockMat.comp ((Units.continuous_coe_inv.comp continuous_fst).prodMk
      (Units.continuous_coe_inv.comp continuous_snd))

variable {n' : ℕ}

/-- The juxtaposed block string is continuous. -/
theorem continuous_appStr : ∀ (n : ℕ) (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ),
    Continuous fun p : (BStr fun b => e b + 1) × (BStr fun b => e' b + 1) => appStr n e e' p.1 p.2
  | 0, e, e' => by
    refine continuous_pi fun b => ?_
    refine Fin.cases ?_ (fun j => ?_) b
    · show Continuous fun p : (BStr fun b => e b + 1) × (BStr fun b => e' b + 1) => p.1 0
      exact (continuous_apply 0).comp continuous_fst
    · show Continuous fun p : (BStr fun b => e b + 1) × (BStr fun b => e' b + 1) => p.2 j
      exact (continuous_apply j).comp continuous_snd
  | n + 1, e, e' => by
    refine continuous_pi fun b => ?_
    refine Fin.cases ?_ (fun j => ?_) b
    · show Continuous fun p : (BStr fun b => e b + 1) × (BStr fun b => e' b + 1) => p.1 0
      exact (continuous_apply 0).comp continuous_fst
    · have ht : Continuous fun p : (BStr fun b => e b + 1) × (BStr fun b => e' b + 1) =>
          ((fun b : Fin (n + 1) => p.1 b.succ : BStr fun b => Fin.tail e b + 1), p.2) :=
        (continuous_pi fun b => (continuous_apply b.succ).comp continuous_fst).prodMk continuous_snd
      show Continuous fun p : (BStr fun b => e b + 1) × (BStr fun b => e' b + 1) =>
        appStr n (Fin.tail e) e' (fun b : Fin (n + 1) => p.1 b.succ) p.2 j
      exact (continuous_apply j).comp ((continuous_appStr n (Fin.tail e) e').comp ht)

/-- The juxtaposed cube parameter is continuous. -/
theorem continuous_parTens {n : ℕ} :
    Continuous fun p : Par (n + 1) × Par (n' + 1) => parTens p.1 p.2 := by
  refine continuous_pi fun j => continuous_pi fun k => ?_
  show Continuous fun p : Par (n + 1) × Par (n' + 1) => blockU p.1 p.2 (appCast n n' j) (appCast n n' k)
  refine Fin.addCases (fun a => ?_) (fun a => ?_) (appCast n n' j) <;>
    refine Fin.addCases (fun b => ?_) (fun b => ?_) (appCast n n' k)
  · simp only [blockU_ll]
    exact (continuous_apply b).comp ((continuous_apply a).comp continuous_fst)
  · simp only [blockU_lr]
    exact continuous_const
  · simp only [blockU_rl]
    exact continuous_const
  · simp only [blockU_rr]
    exact (continuous_apply b).comp ((continuous_apply a).comp continuous_snd)

variable {M M' : ℕ}

/-- The pre-space tensor on a pair of strata, in stratum coordinates. -/
def stratTensO (c : CompP M) (c' : CompP M') (p : Strat c × Strat c') : Strat (compTens c c') :=
  ((StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (p.1.1.1, p.2.1.1), appStr c.1 c.2.1 c'.2.1 p.1.1.2 p.2.1.2),
    parTens p.1.2 p.2.2)

theorem continuous_stratTensO (c : CompP M) (c' : CompP M') : Continuous (stratTensO c c') :=
  ((continuous_blockGL.comp ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_fst.comp (continuous_fst.comp continuous_snd)))).prodMk
    ((continuous_appStr c.1 c.2.1 c'.2.1).comp ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp (continuous_fst.comp continuous_snd))))).prodMk
    (continuous_parTens.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))

theorem preTens_strat (c : CompP M) (c' : CompP M') (p : Strat c × Strat c') :
    preTens ⟨c, p.1⟩ ⟨c', p.2⟩ = ⟨compTens c c', stratTensO c c' p⟩ := rfl

/-- **The stratumwise tensor is continuous on the k-ified product of the k-ified strata.** -/
def stratTens (c : CompP M) (c' : CompP M') (p : KSpace (KSpace (Strat c) × KSpace (Strat c'))) :
    KSpace (Strat (compTens c c')) :=
  (show Strat (compTens c c') from stratTensO c c'
    ((show Strat c from (show KSpace (Strat c) × KSpace (Strat c') from p).1),
      (show Strat c' from (show KSpace (Strat c) × KSpace (Strat c') from p).2)))

theorem continuous_stratTens (c : CompP M) (c' : CompP M') : Continuous (stratTens c c') := by
  refine continuous_toKSpace (W := KSpace (KSpace (Strat c) × KSpace (Strat c'))) (Y := Strat (compTens c c')) _ ?_
  have h1 : Continuous fun p : KSpace (KSpace (Strat c) × KSpace (Strat c')) =>
      ((show Strat c from (show KSpace (Strat c) × KSpace (Strat c') from p).1),
        (show Strat c' from (show KSpace (Strat c) × KSpace (Strat c') from p).2)) :=
    ((continuous_kspace_val.comp continuous_fst).prodMk (continuous_kspace_val.comp continuous_snd)).comp
      continuous_kspace_val
  exact (continuous_stratTensO c c').comp h1

end StableAdams.ArithmeticFractureSquare.Coherent
