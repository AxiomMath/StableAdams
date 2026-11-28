module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedBlock
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.OrderedSmash.Map
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Indexed
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.CotensorEvaluation
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedPermutationWord
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Coordinates
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.BlockComp
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.Shuffle StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable (X : PtSSet.{u})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
variable {ι κ : Type}

set_option maxHeartbeats 430000 in
theorem nativePointedBlockRetag {q : ℕ} (r : ι → ℕ) (s : κ → ℕ)
    (J : List κ) (B : κ → List ι) (w : List ℕ) (hl : (J.flatMap B).Nodup)
    (hs : ∀ i, ((B i).map r).sum = s i)
    (f : ∀ i, C(simplexParameter q, SM X (((B i).map r).sum)))
    (g : C(simplexParameter q, SM X (J.map s).sum))
    (v : C(simplexParameter q, SM X (((act w (J.flatMap B)).map r).sum)))
    (u : C(simplexParameter q, SM X (J.map s).sum))
    (e : ((act w (J.flatMap B)).map r).sum = (J.map s).sum)
    (hp : ∀ (t : simplexParameter q) (x : ∀ i, smallValue X (r i)),
      let y : ∀ i, smallValue X (s i) := fun i ↦ hs i ▸ packedPowerValue (smallPointed X) r x true (B i)
      nativeSmallLabelAct X (J.map s).sum (u t) (packedPowerValue (smallPointed X) s y true J) =
        e ▸ packedPowerValue (smallPointed X) r x true (act w (J.flatMap B)))
    (hh : ∀ t : simplexParameter q,
      let m := (J.map s).sum
      let d : SM X m := mcast (P := selfEqDiscreteFixedSmash X) e (v t)
      let F : SM X m := orderedLabel (P := selfEqDiscreteFixedSmash X) (fun i ↦ mcast (hs i) (f i t)) J
      u t * d = F * g t) :
    let A := fun i ↦ nativePowerCotensor X q (r i)
    let F := fun i ↦ indexedNativePowerOperator X r (B i) (f i) ≫
      eqToHom (congrArg (nativePowerCotensor X q) (hs i))
    let l := J.flatMap B
    nativeIndexedWord A w l ≫ indexedNativePowerOperator X r (act w l) v ≫
        eqToHom (congrArg (nativePowerCotensor X q) e) =
      indexedPointedFlat A B J ≫ indexedPointedMap F J ≫ indexedNativePowerOperator X s J g := by
  have he : (fun i ↦ ((B i).map r).sum) = s := funext hs
  subst s
  let h : ∀ i, indexedNativePowerOperator X r (B i) (f i) ≫
      eqToHom (congrArg (nativePowerCotensor X q) (hs i)) =
      indexedNativePowerOperator X r (B i) (f i) := fun i ↦ Category.comp_id _
  intro A F l
  have hf : F = fun i ↦ indexedNativePowerOperator X r (B i) (f i) := funext h
  rw [hf]
  exact nativePointedBlockComp X r J B w hl f g v u e hp hh

end StableAdams.EvenPicardSpectrum.MayRectification
