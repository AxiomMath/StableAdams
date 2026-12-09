module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedBlock
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.OrderedSmash.Map
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedPermutationWord
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.OrderedSmash.TupleFlatten
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.OrderedSmash.TuplePermutationWord
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.Shuffle

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable {ι κ : Type}

private theorem packed_hom_ext {A : ι → PtSSet.{0}} {l : List ι} (hl : l.Nodup)
    {D : PtSSet.{0}} (f g : orderedTensor (l.map A) ⟶ D)
    (h : ∀ (U : SimplexCategoryᵒᵖ) (x : ∀ i, (A i).obj U) (b : Bool),
      (f.app U).toFun (packedTensor A U x b l) = (g.app U).toFun (packedTensor A U x b l)) :
    f = g := by
  apply NatTrans.ext
  funext U
  apply Pointed.Hom.ext
  funext y
  obtain ⟨x, b, rfl⟩ := packedTensor_surjective A U l hl y
  exact h U x b

theorem indexedPointedMap_comp {A B C : ι → PtSSet.{0}}
    (f : ∀ i, A i ⟶ B i) (g : ∀ i, B i ⟶ C i) {l : List ι} (hl : l.Nodup) :
    indexedPointedMap f l ≫ indexedPointedMap g l = indexedPointedMap (fun i ↦ f i ≫ g i) l := by
  apply packed_hom_ext hl
  intro U x b
  change ((indexedPointedMap g l).app U).toFun
    (((indexedPointedMap f l).app U).toFun (packedTensor A U x b l)) =
    ((indexedPointedMap (fun i ↦ f i ≫ g i) l).app U).toFun (packedTensor A U x b l)
  rw [indexedPointedMap_packed, indexedPointedMap_packed, indexedPointedMap_packed] <;> rfl

theorem nativeIndexedWord_natural {A B : ι → PtSSet.{0}} (f : ∀ i, A i ⟶ B i)
    (w : List ℕ) (l : List ι) (hl : l.Nodup) :
    indexedPointedMap f l ≫ nativeIndexedWord B w l =
      nativeIndexedWord A w l ≫ indexedPointedMap f (act w l) := by
  apply packed_hom_ext hl
  intro U x b
  change ((nativeIndexedWord B w l).app U).toFun
      (((indexedPointedMap f l).app U).toFun (packedTensor A U x b l)) =
    ((indexedPointedMap f (act w l)).app U).toFun
      (((nativeIndexedWord A w l).app U).toFun (packedTensor A U x b l))
  rw [indexedPointedMap_packed, nativeIndexedWord_packed, nativeIndexedWord_packed,
    indexedPointedMap_packed]

theorem indexedPointedFlat_natural {A B : ι → PtSSet.{0}} (f : ∀ i, A i ⟶ B i)
    (s : κ → List ι) (l : List κ) (hl : (l.flatMap s).Nodup) :
    indexedPointedMap f (l.flatMap s) ≫ indexedPointedFlat B s l =
      indexedPointedFlat A s l ≫ indexedPointedMap (fun i ↦ indexedPointedMap f (s i)) l := by
  apply packed_hom_ext hl
  intro U x b
  change ((indexedPointedFlat B s l).app U).toFun
      (((indexedPointedMap f (l.flatMap s)).app U).toFun (packedTensor A U x b (l.flatMap s))) =
    ((indexedPointedMap (fun i ↦ indexedPointedMap f (s i)) l).app U).toFun
      (((indexedPointedFlat A s l).app U).toFun (packedTensor A U x b (l.flatMap s)))
  rw [indexedPointedMap_packed, indexedPointedFlat_packed, indexedPointedFlat_packed,
    indexedPointedMap_packed]
  exact congrArg (fun v ↦ packedTensor (indexedBlock B s) U v b l)
    (funext fun i ↦ (indexedPointedMap_packed f U x true (s i)).symm)

end StableAdams.EvenPicardSpectrum.MayRectification
