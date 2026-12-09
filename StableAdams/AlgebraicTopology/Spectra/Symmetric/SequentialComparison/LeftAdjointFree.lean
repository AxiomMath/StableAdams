module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Free.Adjunction
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjoint
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# `V F_n^{seq} ≅ F_n` and `U F_0 = Σ^∞`

* `vSeqFreeIso n : F_n^{seq} ⋙ V ≅ L_n = (PtSSet ≃ PointedSSet) ⋙ F_n` (uniqueness of left
  adjoints of `U(-)_n`, from `F_n^{seq} ⊣ (-)_n` and `V ⊣ U`), pinned by its adjunct: under
  `V F_n^{seq} ⊣ U(-)_n` it corresponds to the unit of `L_n ⊣ U(-)_n`;
* `vSeqFreePortIso n : toSimplicialPointed ⋙ F_n^{seq} ⋙ V ≅ F_n` on port pointed simplicial
  sets, via the explicit adapter `PointedSSet ≌ PtSSet` (`simplicialPointedEquivalence`, its unit);
* `forgetFreeZeroSeqIso K : U(F_0K) ≅ F_0^{seq}(K)` where `F_0^{seq} = Σ^∞` literally.
-/

open CategoryTheory Limits

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.GammaSpaceHomotopyTheory (Spectrum ptCircle PtSSet)

/-- The unit of `F_n^{seq} ⊣ (-)_n` is the identity (level `n` of `F_n^{seq} A` is `A`). -/
theorem seqFreeSpectrumAdj_unit_app (A : PtSSet.{0}) :
    ∀ n : ℕ, (seqFreeSpectrumAdj n).unit.app A = eqToHom (seqFreeSpectrum_level_self A n).symm
  | 0 => rfl
  | n + 1 => by
    have ih := seqFreeSpectrumAdj_unit_app A n
    rw [← Adjunction.homEquiv_id]
    change (((seqFreeSpectrumAdj n).comp SeqFree.desuspAdj).ofNatIsoRight
      (shiftLevelIso n)).homEquiv _ _ (𝟙 _) = _
    rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_id, Adjunction.comp_unit_app,
      ih]
    rfl

/-- The hom bijection of `F_n^{seq} ⊣ (-)_n` is restriction to level `n`. -/
theorem seqFreeSpectrumAdj_homEquiv (n : ℕ) (A : PtSSet.{0}) (X : Spectrum.{0})
    (g : (seqFreeSpectrum n).obj A ⟶ X) :
    (seqFreeSpectrumAdj n).homEquiv A X g = eqToHom (seqFreeSpectrum_level_self A n).symm ≫ g.f n := by
  rw [Adjunction.homEquiv_unit, seqFreeSpectrumAdj_unit_app]
  rfl

/-- The adjunction `V F_n^{seq} ⊣ U(-)_n` obtained by composing. -/
noncomputable def vSeqFreeAdj (n : ℕ) : seqFreeSpectrum n ⋙ forgetSeqLeft ⊣ Rlev n :=
  ((seqFreeSpectrumAdj n).comp forgetSeqAdj).ofNatIsoRight (forgetLevelIso n)

/-- **`V F_n^{seq} ≅ L_n`.** -/
noncomputable def vSeqFreeIso (n : ℕ) : seqFreeSpectrum n ⋙ forgetSeqLeft ≅ Lfree n :=
  vFreeIso n (seqFreeSpectrumAdj n)

lemma vSeqFreeIso_eq (n : ℕ) :
    vSeqFreeIso n = Adjunction.leftAdjointUniq (vSeqFreeAdj n) (adjN n) := rfl

/-- The iso `V F_n^{seq} A ≅ L_n A` is adjunct to the unit `A ⟶ U(L_n A)_n` of `L_n ⊣ U(-)_n`. -/
lemma vSeqFreeIso_homEquiv (n : ℕ) (A : PtSSet.{0}) :
    (vSeqFreeAdj n).homEquiv _ _ ((vSeqFreeIso n).hom.app A) = (adjN n).unit.app A :=
  Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ A

end StableAdams.SectionedFibrationClassification.SymSp
