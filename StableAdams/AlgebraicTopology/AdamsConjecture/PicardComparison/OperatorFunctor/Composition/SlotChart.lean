module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.ArrowFiber
import StableAdams.CategoryTheory.Monoidal.OperatorCategory.PushforwardMapFamily
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

abbrev nativeChartedSlot (q n : ℕ) : CofSp :=
  asCofSpectrum (ptCotensor (Δ[q] : SSet.{0}) (maySingularPower (smallPointed X) n))

theorem nativeChartedSlot_tensor {ι : Type} (q : ℕ) (rank : ι → ℕ) (l : List ι) :
    orderedSpectrum (((l.map rank).map (maySingularPower (smallPointed X))).map
      (ptCotensor (Δ[q] : SSet.{0}))) =
    tensorFam (fun i ↦ nativeChartedSlot X q (rank i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    exact congrArg (nativeChartedSlot X q (rank i) ⊗ ·) ih

private theorem cof_tensor_heq_left {A B C D D' : CofSp} (hD : D = D')
    (f : A ⟶ B) {g : C ⟶ D} {g' : C ⟶ D'} (h : HEq g g') :
    HEq (f ⊗ₘ g) (f ⊗ₘ g') := by
  subst D'
  rw [eq_of_heq h]

theorem powerSlotSpectrumTensorIso_mapFam_heq {ι : Type} (q : ℕ) (rank : ι → ℕ) (l : List ι) :
    HEq (powerSlotSpectrumTensorIso X q rank l).hom
      (mapFam (fun i ↦ (powerSlotSpectrumCotensorIso X q (rank i)).hom) l) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    exact cof_tensor_heq_left (nativeChartedSlot_tensor X q rank l)
      (powerSlotSpectrumCotensorIso X q (rank i)).hom ih

theorem powerSlotSpectrumTensorIso_mapFam {ι : Type} (q : ℕ) (rank : ι → ℕ) (l : List ι) :
    (powerSlotSpectrumTensorIso X q rank l).hom ≫ eqToHom (nativeChartedSlot_tensor X q rank l) =
      mapFam (fun i ↦ (powerSlotSpectrumCotensorIso X q (rank i)).hom) l := by
  apply (comp_eqToHom_iff _ _ _).2
  simpa only [eqToHom_refl, Category.id_comp] using
    (conj_eqToHom_iff_heq _ _ rfl (nativeChartedSlot_tensor X q rank l)).2
      (powerSlotSpectrumTensorIso_mapFam_heq X q rank l)

private theorem retagged_chart_paste {A B C D E G H : CofSp}
    (v : A ⟶ B) (f : B ⟶ C) (k : C ⟶ D) (e : E ≅ D) (c : G ≅ E)
    (d : H ≅ D) (u : G ⟶ H) (h : c.inv ≫ u = e.hom ≫ d.inv) :
    (v ≫ f ≫ k ≫ e.inv ≫ c.inv) ≫ u = v ≫ f ≫ k ≫ d.inv := by
  simp only [Category.assoc, h, Iso.inv_hom_id_assoc]

set_option maxHeartbeats 1000000 in
theorem mayOperatorBarRetaggedArrow_chart {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (s : (mayOperatorBar X) _⦋q⦌) (j : Fin (ULift.down (mayOperatorBarTagAt X s (θ.toOrderHom 0))).n) :
    let d := mayOperatorBarSkip X s (θ.toOrderHom 0)
    let T := mayOperatorBarTuple X ((mayOperatorBar X).map θ.op s)
    let rank := fun k : Fin T.k ↦ (mayOperatorBarGrade X ((mayOperatorBar X).map θ.op s)).1 k.succ
    let φ := fun k ↦ (powerSlotSpectrumCotensorIso X r (rank k)).hom
    let l := fibL (fun k ↦ d.down.1 k.succ) j.succ
    mayOperatorBarRetaggedArrow X θ s j ≫ mapFam φ (fibL Fin.succ j.succ) =
      (powerSlotSpectrumTensorIso X q (fun k ↦ (mayOperatorBarGrade X s).1 k.succ) l).hom ≫
        mayOperatorBarFiberArrow X θ s j ≫
        eqToHom (congrArg (nativeChartedSlot X r) (mayOperatorBarFiberRank_target X θ s j)) ≫
          (sgl (fun k ↦ nativeChartedSlot X r (rank k)) j).inv := by
  intro d T rank φ l
  let n := (ULift.down (mayOperatorBarTagAt X s (θ.toOrderHom 0))).n
  let Y : Fin n → CofSp := fun k ↦ nativeChartedSlot X r (rank k)
  let e := powerSlotSpectrumCotensorIso X r (rank j)
  let v := (powerSlotSpectrumTensorIso X q (fun k ↦ (mayOperatorBarGrade X s).1 k.succ) l).hom
  let f := mayOperatorBarFiberArrow X θ s j
  let k := eqToHom (congrArg (nativeChartedSlot X r) (mayOperatorBarFiberRank_target X θ s j))
  let u := mapFam φ (fibL Fin.succ j.succ)
  have hh : (sgl T.X j).inv ≫ u = e.hom ≫ (sgl Y j).inv :=
    sgl_inv_mapFam_natural T.X Y φ j
  exact retagged_chart_paste v f k e (sgl T.X j) (sgl Y j) u hh

end StableAdams.EvenPicardSpectrum.MayRectification
