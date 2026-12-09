module

public import StableAdams.AlgebraicTopology.GammaSpace.Spectrification.PreservesWeakEquivalences
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A map of special Γ-spaces is objectwise weak as soon as it is weak at `𝟏`

* `weak_of_weak_one`: a map of special Γ-spaces which is a weak equivalence at `𝟏` is a weak
  equivalence at every `S` (Segal maps and two-out-of-three);
* `nt_Lsp_map_eta_app`: the component of `G^s(u_A)` at `S` is the level-zero map
  `(Q ∇ (u_A)_S)₀`.
-/

open CategoryTheory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.PositiveLevelStableEquivalence

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification StableAdams.GammaSpaceHomotopyTheory.GroupCompletionFunctor

/-- **A map of special Γ-spaces which is weak at `𝟏` is objectwise weak.** -/
theorem weak_of_weak_one {B B' : GammaSpace.{u}} (hB : B.IsSpecial) (hB' : B'.IsSpecial)
    (φ : B.obj ⟶ B'.obj)
    (h1 : SSetW.IsWeakEquivalence (PtSSet.toSSet.map (φ.app (FinPt.of 1)))) (S : FinPt) :
    SSetW.IsWeakEquivalence (PtSSet.toSSet.map (φ.app S)) := by
  have h : SSetW.IsWeakEquivalence (B.segalMap S.n ≫
      powMap (PtSSet.toSSet.map (φ.app (FinPt.of 1))) S.n) :=
    (hB S.n).comp (isWeakEquivalence_powMap h1 S.n)
  rw [GammaSpace.segalMap_naturality] at h
  exact SSetW.IsWeakEquivalence.of_comp_left (hB' S.n) h

lemma nt_Lsp_map_eta_app (A : SpecialGamma.{u}) (S : FinPt) :
    (nt (Lsp.map (etaSp.app A))).app S =
      Spectrum.qMap (GammaSpace.nablaMap (shiftNat (unitG A.obj) S)) 0 := rfl

end StableAdams.GammaSpaceHomotopyTheory.PositiveLevelStableEquivalence
