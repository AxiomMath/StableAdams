module

public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Basic
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Coordinates

@[expose] public section

open CategoryTheory
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SectionedFibrationClassification.FixedSmashData StableAdams.SectionedFibrationClassification.PermCat

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u w

variable (P : FixedSmashData.{u}) {ι : Type w} (rank : ι → ℕ) (x : ∀ i, P.V (rank i))

def gradedValueFold : (l : List ι) → P.V ((l.map rank).sum) :=
  List.rec (motive := fun l ↦ P.V ((l.map rank).sum)) (P.pt 0)
    (fun i _ y ↦ P.tV _ _ (x i) y)

def pointWithGrade (i : ι) : P.Obj := P.obEquiv.symm ⟨rank i, x i⟩

theorem obEquiv_tensorFamily_values (l : List ι) :
    P.obEquiv (tensorFam (pointWithGrade P rank x) l) =
      ⟨(l.map rank).sum, gradedValueFold P rank x l⟩ := by
  induction l with
  | nil => exact P.unit_eq
  | cons i l ih =>
    change P.obEquiv (P.tensorOb (pointWithGrade P rank x i)
      (tensorFam (pointWithGrade P rank x) l)) = _
    have hi : P.obEquiv (pointWithGrade P rank x i) = ⟨rank i, x i⟩ :=
      P.obEquiv.apply_symm_apply _
    rw [P.tensorOb_eq, hi, ih]
    rfl

theorem wordLabel_action_read (v : ι → P.Obj) (hv : ∀ i, P.grade (v i) = rank i)
    (w : List ℕ) (l : List ι)
    (h : P.morGrade (wordVal (P := P.toPermCat) v w l) = (l.map rank).sum) :
    (⟨(l.map rank).sum,
      P.act _ (gradedValueFold P rank x l) (P.labelAt _ h)⟩ : Σ j, P.V j) =
      ⟨((act w l).map rank).sum, gradedValueFold P rank x (act w l)⟩ := by
  let A := pointWithGrade P rank x
  let a := wordVal (P := P.toPermCat) A w l
  let b := wordVal (P := P.toPermCat) v w l
  have he : ∀ i, P.grade (A i) = P.grade (v i) := fun i ↦
    (congrArg Sigma.fst (P.obEquiv.apply_symm_apply ⟨rank i, x i⟩)).trans (hv i).symm
  have hh := sameLabel_wordVal he w l
  let h' : P.morGrade a = (l.map rank).sum := hh.1.trans h
  have hs : P.obEquiv (P.src a) = ⟨(l.map rank).sum, gradedValueFold P rank x l⟩ :=
    (congrArg P.obEquiv (src_wordVal A w l)).trans (obEquiv_tensorFamily_values P rank x l)
  have ht := obEquiv_tgt_of_src a hs h'
  have hw : P.labelAt a h' = P.labelAt b h := hh.2 _ _ _
  rw [hw] at ht
  exact ht.symm.trans ((congrArg P.obEquiv (tgt_wordVal A w l)).trans
    (obEquiv_tensorFamily_values P rank x (act w l)))

end StableAdams.EvenPicardSpectrum.MayRectification
