module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.SlotChart
public import StableAdams.CategoryTheory.Monoidal.OrderedTensor.BlockAssociativity
import StableAdams.CategoryTheory.Monoidal.OperatorCategory.PushforwardMapFamily
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

abbrev nativeMaySlotRank {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    (i : Fin (ULift.down (mayOperatorBarFirstTag X s)).n) : ℕ :=
  (mayOperatorBarGrade X s).1 i.succ

abbrev nativeMayChartedTuple {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌) :
    SObj CofSp (ULift.down (mayOperatorBarFirstTag X s)).n :=
  ⟨_, Fin.succ, fun k ↦ nativeChartedSlot X q (nativeMaySlotRank X s k)⟩

def nativeMayTupleChart {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌) :
    mayOperatorBarTuple X s ⟶ nativeMayChartedTuple X s := fun j ↦
  mapFam (fun k ↦ (powerSlotSpectrumCotensorIso X q (nativeMaySlotRank X s k)).hom)
    (fibL Fin.succ j.succ)

def nativeMayTupleChartIso {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌) :
    mayOperatorBarTuple X s ≅ nativeMayChartedTuple X s where
  hom := nativeMayTupleChart X s
  inv j := (mapFamIso (fun k ↦ powerSlotSpectrumCotensorIso X q (nativeMaySlotRank X s k))
    (fibL Fin.succ j.succ)).inv
  hom_inv_id := SObj.hom_ext fun j ↦
    (mapFamIso (fun k ↦ powerSlotSpectrumCotensorIso X q (nativeMaySlotRank X s k))
      (fibL Fin.succ j.succ)).hom_inv_id
  inv_hom_id := SObj.hom_ext fun j ↦
    (mapFamIso (fun k ↦ powerSlotSpectrumCotensorIso X q (nativeMaySlotRank X s k))
      (fibL Fin.succ j.succ)).inv_hom_id

def nativeMayChartedFiber {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s (θ.toOrderHom 0))).n) :
    let d := mayOperatorBarSkip X s (θ.toOrderHom 0)
    let U := (push d.down.1 d.down.2).obj (nativeMayChartedTuple X s)
    tensorFam U.X (fibL U.π j.succ) ⟶
      (nativeMayChartedTuple X ((mayOperatorBar X).map θ.op s)).X j := by
  intro d U
  let l := fibL (fun k ↦ d.down.1 k.succ) j.succ
  let rank := nativeMaySlotRank X s
  exact eqToHom (nativeChartedSlot_tensor X q rank l).symm ≫
    mayOperatorBarFiberArrow X θ s j ≫
    eqToHom (congrArg (nativeChartedSlot X r) (mayOperatorBarFiberRank_target X θ s j))

def nativeMayChartedRetag {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (s : (mayOperatorBar X) _⦋q⦌) :
    let d := mayOperatorBarSkip X s (θ.toOrderHom 0)
    (push d.down.1 d.down.2).obj (nativeMayChartedTuple X s) ⟶
      nativeMayChartedTuple X ((mayOperatorBar X).map θ.op s) := fun j ↦
  nativeMayChartedFiber X θ s j ≫ (sgl (nativeMayChartedTuple X ((mayOperatorBar X).map θ.op s)).X j).inv

private theorem mapFam_chart_cancel {A B C D : CofSp} (e : B = C) (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ eqToHom e) ≫ eqToHom e.symm ≫ g = f ≫ g := by
  subst C
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

set_option maxHeartbeats 500000 in
theorem nativeMayChartedRetag_square {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (s : (mayOperatorBar X) _⦋q⦌) :
    let d := mayOperatorBarSkip X s (θ.toOrderHom 0)
    mayOperatorBarRetaggedArrow X θ s ≫ nativeMayTupleChart X ((mayOperatorBar X).map θ.op s) =
      (push d.down.1 d.down.2).map (nativeMayTupleChart X s) ≫ nativeMayChartedRetag X θ s := by
  intro d
  apply SObj.hom_ext
  intro j
  let l := fibL (fun k ↦ d.down.1 k.succ) j.succ
  let rank := nativeMaySlotRank X s
  let A := (mayOperatorBarTuple X s).X
  let B := (nativeMayChartedTuple X s).X
  let η := fun k ↦ (powerSlotSpectrumCotensorIso X q (rank k)).hom
  let a := (powerSlotSpectrumTensorIso X q rank l).hom
  let e := nativeChartedSlot_tensor X q rank l
  let f := mayOperatorBarFiberArrow X θ s j
  let k := eqToHom (congrArg (nativeChartedSlot X r) (mayOperatorBarFiberRank_target X θ s j))
  let z := (sgl (nativeMayChartedTuple X ((mayOperatorBar X).map θ.op s)).X j).inv
  let G := f ≫ k ≫ z
  have hs := push_common_slotMap Fin.succ A B η d.down.1 d.down.2 j
  have h := powerSlotSpectrumTensorIso_mapFam X q rank l
  have h₁ := mayOperatorBarRetaggedArrow_chart X θ s j
  have hf : nativeMayChartedRetag X θ s j = eqToHom e.symm ≫ G :=
    (Category.assoc (eqToHom e.symm) (f ≫ k) z).trans
      (congrArg (eqToHom e.symm ≫ ·) (Category.assoc f k z))
  have h₂ : (push d.down.1 d.down.2).map (nativeMayTupleChart X s) j ≫ nativeMayChartedRetag X θ s j =
      a ≫ G := by
    refine (congrArg (· ≫ nativeMayChartedRetag X θ s j) ((show _ = mapFam η l from hs).trans h.symm)).trans ?_
    exact (congrArg ((a ≫ eqToHom e) ≫ ·) hf).trans (mapFam_chart_cancel e a G)
  exact h₁.trans h₂.symm

end StableAdams.EvenPicardSpectrum.MayRectification
