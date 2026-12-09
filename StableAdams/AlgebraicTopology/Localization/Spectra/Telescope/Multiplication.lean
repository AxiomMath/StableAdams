module

public import StableAdams.AlgebraicTopology.Localization.Spectra.Telescope.RectifiedSum
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfFibrant
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FibrantScalarInvertible
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.CircleInverse
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Strict multiplication by a positive integer, and its central image

For a cofibrant symmetric spectrum `X`, iterating the rectified sum `f ↦ f + ι`:

* **`mulData hX k`**: a cofibrant `Y` with a stable trivial-cofibration composite `ι : X ⟶ Y` (**`mulData_ι_WOmega`**)
  and an actual map `m : X ⟶ Y` representing multiplication by `k + 1`;
* **`mulData_central`**: on the central groups `π_q(U L -)`, `L m = (k + 1) • L ι` (`central_sum_formula`);
* **`mulData_m_WJp`**: if `k + 1` is prime to `p`, `m` is a `p`-local equivalence (the central groups of the
  `J_p`-fibrant `L Y` are uniquely `(k+1)`-divisible, `rlp_genJp_terminal_iff_smul`).
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma
  StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal.MulStep

open StepSum

/-- A cofibrant target with a stable comparison and a multiplication map. -/
structure MulData (X : SymmetricSpectrum) where
  /-- the target -/
  Y : SymmetricSpectrum
  /-- it is cofibrant -/
  hY : genI.rlp.llp (initial.to Y)
  /-- the comparison -/
  ι : X ⟶ Y
  /-- the multiplication map -/
  m : X ⟶ Y

variable {X : SymmetricSpectrum} (hX : genI.rlp.llp (initial.to X))

/-- **Multiplication by `k + 1`**, by iterated rectified sums. -/
def mulData : ℕ → MulData X
  | 0 => ⟨X, hX, 𝟙 X, 𝟙 X⟩
  | k + 1 =>
    let D := mulData k
    ⟨sumObj D.Y, sumObj_cof D.hY, D.ι ≫ sumι D.Y, sumMap D.m D.ι hX⟩

theorem mulData_ι_WOmega : ∀ k, WOmega (mulData hX k).ι
  | 0 => WOmega.id_mem _
  | k + 1 => WOmega.comp_mem _ _ (mulData_ι_WOmega k) (sumι_WOmega _)

variable (p : ℕ) [Fact p.Prime]

/-- **The central action**: `L m = (k + 1) • L ι` on `π_q(U L -)`. -/
theorem mulData_central (q : ℤ) : ∀ (k : ℕ) (x : (piSeq q).obj (Lo p X)),
    (piSeq q).map (Lm p (mulData hX k).m) x = (k + 1) • (piSeq q).map (Lm p (mulData hX k).ι) x
  | 0, x => (one_smul ℕ _).symm
  | k + 1, x => by
    change (piSeq q).map (Lm p (sumMap (mulData hX k).m (mulData hX k).ι hX)) x =
      (k + 1 + 1) • (piSeq q).map (Lm p ((mulData hX k).ι ≫ sumι (mulData hX k).Y)) x
    rw [central_sum_formula, mulData_central q k x, Lm_comp, Functor.map_comp, ConcreteCategory.comp_apply,
      ← succ_nsmul, map_nsmul]

/-- **Multiplication by `k + 1` prime to `p` is a `p`-local equivalence.** -/
theorem mulData_m_WJp (k : ℕ) (hk : Nat.Coprime (k + 1) p) : WJp p (mulData hX k).m := by
  have hιW : WJp p (mulData hX k).ι := WOmega_le_WJp p _ (mulData_ι_WOmega hX k)
  have hL : WJp p (Lm p (mulData hX k).m) := by
    refine (WJp_iff_piSeq_of_rlp_terminal p _ (Lo_fib p X) (Lo_fib p _)).2 fun q => ?_
    rw [ConcreteCategory.isIso_iff_bijective]
    have hι := Lm_bij_of_WJp p _ hιW q
    have hs := ((rlp_genJp_terminal_iff_smul p _).1 (Lo_fib p (mulData hX k).Y)).2
      ⟨k + 1, Nat.succ_pos k, hk⟩ q
    have e : ⇑((piSeq q).map (Lm p (mulData hX k).m)) =
        (fun y => (k + 1) • y) ∘ ⇑((piSeq q).map (Lm p (mulData hX k).ι)) :=
      funext fun x => mulData_central hX p q k x
    rw [e]
    exact hs.comp hι
  exact (WJp p).of_postcomp _ _ (jo_WJp p _) (by
    rw [← jo_nat]; exact (WJp p).comp_mem _ _ (jo_WJp p _) hL)

end StableAdams.AlgebraicPermutativeCategories.RankLocal.MulStep
