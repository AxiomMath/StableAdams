module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LocalSphereInvertible
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.SlotInvertible
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.PairingWeakEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.EvenDegree.RankOneSlotDegree
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.VertexEvaluation
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory MorphismProperty Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev X (p : ℕ) [Fact p.Prime] := singularLocalTwoSphere p
private abbrev Y (p : ℕ) [Fact p.Prime] := smallPointed (X p)
private abbrev W (p : ℕ) := WCW (WJp p)

def nativeSlotPicClass (p : ℕ) [Fact p.Prime] (q k : ℕ) : PicSet p :=
  picMk p ⟨powerSlotSpectrum (X p) q k,
    powerSlotSpectrum_isPic (X p) p q (originalJ_nativeUnary_isPic p) k⟩

private def positiveClass (p : ℕ) [Fact p.Prime] (k : ℕ) : PicSet p :=
  picMk p ⟨asCofSpectrum (maySingularPower (Y p) (k + 1)),
    nativePositivePower_isPic p (Y p) (originalJ_nativeUnary_isPic p) k⟩

private theorem slot_eq_positiveClass (p : ℕ) [Fact p.Prime] (q k : ℕ) :
    nativeSlotPicClass p q (k + 1) = positiveClass p k := by
  let v : ⦋0⦌ ⟶ ⦋q⦌ := SimplexCategory.const _ _ 0
  let f := cotensorAtVertex v (maySingularPower (Y p) (k + 1))
  have hf := asCofSpectrumMap_WCW p f (nativeCotensorAtVertex_weak (Y p) (k + 1) v)
  have hi := Localization.inverts (W p).Q (W p) (asCofSpectrumMap f) hf
  exact Quotient.sound ⟨@asIso _ _ _ _ ((W p).Q.map (asCofSpectrumMap f)) hi⟩

private theorem positiveClass_succ (p : ℕ) [Fact p.Prime] (k : ℕ) :
    positiveClass p (k + 1) = positiveClass p 0 * positiveClass p k := by
  let A := maySingularPower (Y p) 1
  let B := maySingularPower (Y p) (k + 1)
  let U (n : ℕ) := asCofSpectrum (maySingularPower (Y p) n)
  let e : U (1 + (k + 1)) ≅ U ((k + 1) + 1) :=
    eqToIso (congrArg U (Nat.add_comm 1 (k + 1)))
  let f : asCofSpectrum A ⊗ asCofSpectrum B ⟶ U (1 + (k + 1)) :=
    (asCofSpectrumSmash A B).hom ≫ asCofSpectrumMap (maySingularPowerMul (Y p) 1 (k + 1))
  have hf : W p f :=
    (W p).comp_mem _ _ (WCW_iso _ _ (Iso.isIso_hom _))
      (asCofSpectrumMap_WCW p _ (maySingularTensor_weak (Y p) 0 k))
  have hi := Localization.inverts (W p).Q (W p) f hf
  let a : {C : CofSp // IsPicSpectrum p C} :=
    ⟨asCofSpectrum A, nativePositivePower_isPic p (Y p) (originalJ_nativeUnary_isPic p) 0⟩
  let b : {C : CofSp // IsPicSpectrum p C} :=
    ⟨asCofSpectrum B, nativePositivePower_isPic p (Y p) (originalJ_nativeUnary_isPic p) k⟩
  have h : positiveClass p (k + 1) = picMk p ⟨a.1 ⊗ b.1, isPic_tensor p a b⟩ :=
    Quotient.sound ⟨((@asIso _ _ _ _ ((W p).Q.map f) hi) ≪≫ (W p).Q.mapIso e).symm⟩
  exact h.trans (mul_mk p a b).symm

private theorem positiveClass_degree (p : ℕ) [Fact p.Prime] (k : ℕ) :
    picSetDegree p (positiveClass p k) = 2 * ((k : ℤ) + 1) := by
  have h1 : picSetDegree p (positiveClass p 0) = 2 :=
    (congrArg (picSetDegree p) (slot_eq_positiveClass p 0 0)).symm.trans
      (nativeUnarySlot_picSetDegree p 0 _)
  induction k with
  | zero => simpa only [Nat.cast_zero, zero_add, mul_one] using h1
  | succ k ih =>
    rw [positiveClass_succ, picSetDegree_mul, h1, ih]
    omega

theorem nativeSlotPicClass_degree (p : ℕ) [Fact p.Prime] (q k : ℕ) :
    picSetDegree p (nativeSlotPicClass p q k) = 2 * (k : ℤ) := by
  cases k with
  | zero =>
    exact (congrArg (picSetDegree p) (one_mk p).symm).trans (picSetDegree_one p)
  | succ k =>
    exact (congrArg (picSetDegree p) (slot_eq_positiveClass p q k)).trans
      (by simpa only [Nat.cast_succ] using positiveClass_degree p k)

end StableAdams.EvenPicardSpectrum.MayRectification
