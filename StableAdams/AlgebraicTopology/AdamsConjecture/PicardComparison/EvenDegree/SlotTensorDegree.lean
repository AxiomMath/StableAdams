module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LocalSphereInvertible
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.SlotInvertible
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.EvenDegree.SlotDegree
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

theorem nativeSlotTensor_isPic (p : ℕ) [Fact p.Prime] (q : ℕ) {ι : Type}
    (rank : ι → ℕ) (l : List ι) :
    IsPicSpectrum p (tensorFam (fun i ↦ powerSlotSpectrum (singularLocalTwoSphere p) q (rank i)) l) := by
  let X := singularLocalTwoSphere p
  induction l with
  | nil => exact isPic_unit p
  | cons i l ih =>
    exact isPic_tensor p
      ⟨powerSlotSpectrum X q (rank i),
        powerSlotSpectrum_isPic X p q (originalJ_nativeUnary_isPic p) (rank i)⟩
      ⟨tensorFam (fun a ↦ powerSlotSpectrum X q (rank a)) l, ih⟩

theorem nativeSlotTensor_degree (p : ℕ) [Fact p.Prime] (q : ℕ) {ι : Type}
    (rank : ι → ℕ) (l : List ι)
    (h : IsPicSpectrum p (tensorFam (fun i ↦ powerSlotSpectrum (singularLocalTwoSphere p) q (rank i)) l)) :
    picSetDegree p (picMk p
      ⟨tensorFam (fun i ↦ powerSlotSpectrum (singularLocalTwoSphere p) q (rank i)) l, h⟩) =
      2 * ((l.map rank).sum : ℤ) := by
  let X := singularLocalTwoSphere p
  induction l with
  | nil =>
    exact (congrArg (picSetDegree p) (one_mk p).symm).trans (picSetDegree_one p)
  | cons i l ih =>
    let A := powerSlotSpectrum X q (rank i)
    let T := tensorFam (fun j ↦ powerSlotSpectrum X q (rank j)) l
    let hA := powerSlotSpectrum_isPic X p q (originalJ_nativeUnary_isPic p) (rank i)
    let hT := nativeSlotTensor_isPic p q rank l
    have hm : picMk p ⟨A ⊗ T, h⟩ = picMk p ⟨A, hA⟩ * picMk p ⟨T, hT⟩ :=
      (mul_mk p ⟨A, hA⟩ ⟨T, hT⟩).symm
    have hdegA : picSetDegree p (picMk p ⟨A, hA⟩) = 2 * (rank i : ℤ) :=
      nativeSlotPicClass_degree p q (rank i)
    change picSetDegree p (picMk p ⟨A ⊗ T, h⟩) =
      2 * (((rank i + (l.map rank).sum : ℕ) : ℤ))
    rw [hm, picSetDegree_mul, hdegA, ih hT, Nat.cast_add, mul_add]

end StableAdams.EvenPicardSpectrum.MayRectification
