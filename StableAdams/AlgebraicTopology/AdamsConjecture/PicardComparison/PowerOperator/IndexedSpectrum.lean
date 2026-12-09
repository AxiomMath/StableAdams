module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Indexed
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.SlotChart
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedAppend
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedAction
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private theorem smashMap_id_pair (A B : PtSSet.{0}) :
    smashMap (𝟙 A) (𝟙 B) = 𝟙 (smash A B) := by
  apply NatTrans.ext
  funext U
  exact PointedSmash.hom_ext (fun _ _ ↦ rfl)

private theorem smashMap_id_comp_pair (A : PtSSet.{0}) {B C D : PtSSet.{0}}
    (f : B ⟶ C) (g : C ⟶ D) :
    smashMap (𝟙 A) f ≫ smashMap (𝟙 A) g = smashMap (𝟙 A) (f ≫ g) :=
  NatTrans.ext (funext fun _ ↦ PointedSmash.hom_ext fun _ _ ↦ rfl)

private theorem cofibrantOrderedAction_input_cast {L : SSet.{0}} {A B : List PtSSet.{0}}
    (h : A = B) {C : PtSSet.{0}} (f : smash (plus.obj L) (orderedTensor A) ⟶ C) :
    eqToHom (congrArg (fun l ↦ orderedSpectrum (l.map (ptCotensor L))) h.symm) ≫
      cofibrantOrderedAction f =
    cofibrantOrderedAction (smashMap (𝟙 _) (eqToHom (congrArg orderedTensor h.symm)) ≫ f) := by
  subst B
  rw [eqToHom_refl, eqToHom_refl, smashMap_id_pair, Category.id_comp, Category.id_comp]

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
variable {ι : Type}

set_option maxHeartbeats 450000 in
theorem indexedNativePower_spectrum {q : ℕ} (r : ι → ℕ) (l : List ι)
    (g : C(simplexParameter q, SM X (l.map r).sum)) :
    let A := fun i ↦ ptCotensor (Δ[q] : SSet.{0}) (maySingularPower (smallPointed X) (r i))
    eqToHom (nativeChartedSlot_tensor X q r l).symm ≫ maySingularPowerOperator X (l.map r) g =
      indexedSpectrumChart A l ≫ asCofSpectrumMap (indexedNativePowerOperator X r l g) := by
  intro A
  let L := (Δ[q] : SSet.{0})
  let P := maySingularPower (smallPointed X)
  let V := fun i ↦ P (r i)
  let φ := maySingularPowerFold (smallPointed X) (l.map r)
  let ψ := maySingularPowerFamily X g
  let e := maySingularPower_map_map (smallPointed X) r l
  let c := eqToHom (congrArg orderedTensor e.symm)
  let F := smashMap (𝟙 _) (c ≫ φ) ≫ ψ
  let G := smashMap (𝟙 _) φ ≫ ψ
  let h : (l.map V).map (ptCotensor L) = l.map A := List.map_map
  let d := (congrArg orderedSpectrum h).trans (orderedSpectrum_map_index A l)
  let ee := congrArg (fun l ↦ orderedSpectrum (l.map (ptCotensor L))) e
  have hh : smashMap (𝟙 _) c ≫ G = F := by
    change smashMap (𝟙 (plus.obj L)) c ≫ smashMap (𝟙 (plus.obj L)) φ ≫ ψ = _
    rw [← Category.assoc, smashMap_id_comp_pair]
  have h₁ : eqToHom ee.symm ≫ cofibrantOrderedAction G = cofibrantOrderedAction F :=
    (cofibrantOrderedAction_input_cast e G).trans (congrArg cofibrantOrderedAction hh)
  have h₂ := indexedOrderedAction_spectrum V l F
  exact (eqToHom_trans_assoc d.symm ee.symm _).symm.trans
    ((congrArg (eqToHom d.symm ≫ ·) h₁).trans h₂)

end StableAdams.EvenPicardSpectrum.MayRectification
