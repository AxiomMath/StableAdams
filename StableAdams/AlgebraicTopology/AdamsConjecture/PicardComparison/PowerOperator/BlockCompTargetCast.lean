module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedBlock
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.OrderedSmash.Map
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Indexed
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.CotensorEvaluation
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedPermutationWord
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Coordinates
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.BlockCompRankCast
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.Shuffle StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable (X : PtSSet.{u})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
variable {ι κ : Type}

set_option maxHeartbeats 450000 in
theorem nativePointedBlockFinalTarget {q : ℕ} (r : ι → ℕ) (s : κ → ℕ)
    (J : List κ) (B : κ → List ι) (w : List ℕ) (hl : (J.flatMap B).Nodup)
    (hs : ∀ i, ((B i).map r).sum = s i)
    (f : ∀ i, C(simplexParameter q, SM X (((B i).map r).sum)))
    (g : C(simplexParameter q, SM X (J.map s).sum))
    {l' : List ι} (hword : act w (J.flatMap B) = l')
    (v : C(simplexParameter q, SM X ((l'.map r).sum)))
    (u : C(simplexParameter q, SM X (J.map s).sum))
    (e : ((l'.map r).sum) = (J.map s).sum)
    {k : ℕ} (hDirect : (l'.map r).sum = k) (hSecond : (J.map s).sum = k)
    (hp : ∀ (t : simplexParameter q) (x : ∀ i, smallValue X (r i)),
      let y : ∀ i, smallValue X (s i) := fun i ↦ hs i ▸ packedPowerValue (smallPointed X) r x true (B i)
      nativeSmallLabelAct X (J.map s).sum (u t) (packedPowerValue (smallPointed X) s y true J) =
        e ▸ packedPowerValue (smallPointed X) r x true l')
    (hh : ∀ t : simplexParameter q,
      let m := (J.map s).sum
      let d : SM X m := mcast (P := selfEqDiscreteFixedSmash X) e (v t)
      let F : SM X m := orderedLabel (P := selfEqDiscreteFixedSmash X) (fun i ↦ mcast (hs i) (f i t)) J
      u t * d = F * g t) :
    let A := fun i ↦ nativePowerCotensor X q (r i)
    let F := fun i ↦ indexedNativePowerOperator X r (B i) (f i) ≫
      eqToHom (congrArg (nativePowerCotensor X q) (hs i))
    let l := J.flatMap B
    nativeIndexedWord A w l ≫ eqToHom (congrArg (fun L ↦ orderedTensor (L.map A)) hword) ≫
        indexedNativePowerOperator X r l' v ≫ eqToHom (congrArg (nativePowerCotensor X q) hDirect) =
      indexedPointedFlat A B J ≫ indexedPointedMap F J ≫ indexedNativePowerOperator X s J g ≫
        eqToHom (congrArg (nativePowerCotensor X q) hSecond) := by
  subst l'
  intro A F l
  have h := nativePointedBlockRetag X r s J B w hl hs f g v u e hp hh
  have hcast : eqToHom (congrArg (nativePowerCotensor X q) e) ≫
      eqToHom (congrArg (nativePowerCotensor X q) hSecond) =
        eqToHom (congrArg (nativePowerCotensor X q) hDirect) := eqToHom_trans _ _
  have h' := congrArg (· ≫ eqToHom (congrArg (nativePowerCotensor X q) hSecond)) h
  simp only [Category.assoc] at h'
  rw [hcast] at h'
  simpa only [eqToHom_refl, Category.id_comp] using h'

end StableAdams.EvenPicardSpectrum.MayRectification
