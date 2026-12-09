module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.WordAction
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.TupleBlock
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.PointActionProduct
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle StableAdams.SectionedFibrationClassification.PermCat
open StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable (X : PtSSet.{u})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
variable {ι : Type}

private theorem maySwapAt_perm (i : ℕ) (l : List ι) : (swapAt i l).Perm l := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => exact List.Perm.refl _
    | cons a l =>
      cases l with
      | nil => exact List.Perm.refl _
      | cons b l => exact List.Perm.swap _ _ _
  | succ i ih =>
    cases l with
    | nil => exact List.Perm.refl _
    | cons a l => exact (ih l).cons a

theorem mayAct_perm_list (w : List ℕ) (l : List ι) : (act w l).Perm l := by
  induction w generalizing l with
  | nil => exact List.Perm.refl _
  | cons i w ih => exact (ih (swapAt i l)).trans (maySwapAt_perm i l)

theorem smallOriginalValue_exists (n : ℕ) (x : smallValue X n)
    (hx : x ≠ nativePowerBase (smallPointed X) n) :
    ∃ v : RV X n, smallOriginalValue X n v = x := by
  cases n with
  | zero =>
    cases h : (show Bool from x) with
    | false => exact (hx h).elim
    | true => exact ⟨rpt X 0, rfl⟩
  | succ n =>
    let e := smallPowerTensorHomeo X n
    exact ⟨e.symm x, e.apply_symm_apply x⟩

theorem packedPowerValue_congr (r : ι → ℕ) (x y : ∀ i, smallValue X (r i))
    (b : Bool) (l : List ι) (h : ∀ i ∈ l, x i = y i) :
    packedPowerValue (smallPointed X) r x b l = packedPowerValue (smallPointed X) r y b l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    exact congrArg₂ (nativePowerProduct (smallPointed X)) (h i List.mem_cons_self)
      (ih (fun j hj ↦ h j (List.mem_cons_of_mem _ hj)))

private theorem nativeBase_cast {n m : ℕ} (h : n = m) :
    (h ▸ nativePowerBase (smallPointed X) n : smallValue X m) = nativePowerBase (smallPointed X) m := by
  subst m
  rfl

theorem nativeWordLabel_packed_all (r : ι → ℕ) (x : ∀ i, smallValue X (r i))
    (a : ι → (selfEqDiscreteFixedSmash X).Obj) (ha : ∀ i, (selfEqDiscreteFixedSmash X).grade (a i) = r i)
    (w : List ℕ) (l : List ι)
    (h : (selfEqDiscreteFixedSmash X).morGrade
      (wordVal (P := (selfEqDiscreteFixedSmash X).toPermCat) a w l) = (l.map r).sum)
    (e : ((act w l).map r).sum = (l.map r).sum) :
    let f : SM X (l.map r).sum := (selfEqDiscreteFixedSmash X).labelAt _ h
    nativeSmallLabelAct X _ f (packedPowerValue (smallPointed X) r x true l) =
      e ▸ packedPowerValue (smallPointed X) r x true (act w l) := by
  classical
  intro f
  let Y := smallPointed X
  let s := (l.map r).sum
  have hm (i : ι) : i ∈ act w l ↔ i ∈ l := (mayAct_perm_list w l).mem_iff
  by_cases hbase : ∃ i ∈ l, x i = nativePowerBase Y (r i)
  · obtain ⟨i, hi, h⟩ := hbase
    have h₁ := packedPowerValue_base Y r x true l ⟨i, hi, h⟩
    have h₂ := packedPowerValue_base Y r x true (act w l) ⟨i, (hm i).mpr hi, h⟩
    rw [h₁, h₂]
    exact (nativeSmallLabelAct_base X s f).trans (nativeBase_cast X e).symm
  · have hs : ∀ i ∈ l, ∃ v : RV X (r i), smallOriginalValue X (r i) v = x i :=
      fun i hi ↦ smallOriginalValue_exists X (r i) (x i) (fun h ↦ hbase ⟨i, hi, h⟩)
    let v : ∀ i, RV X (r i) := fun i ↦ if hi : i ∈ l then Classical.choose (hs i hi) else rpt X (r i)
    have hv : ∀ i ∈ l, smallOriginalValue X (r i) (v i) = x i := by
      intro i hi
      exact (congrArg (smallOriginalValue X (r i)) (dite_eq_left hi)).trans (Classical.choose_spec (hs i hi))
    let y := fun i ↦ smallOriginalValue X (r i) (v i)
    rw [← packedPowerValue_congr X r y x true l hv,
      ← packedPowerValue_congr X r y x true (act w l) (fun i hi ↦ hv i ((hm i).mp hi))]
    exact (castN_of_sig (nativeWordLabel_packed X r v a ha w l h).symm e).symm

private theorem nativeValue_cast_trans {a b c : ℕ} (h : a = b) (k : b = c)
    (x : smallValue X a) : (k ▸ (h ▸ x : smallValue X b) : smallValue X c) = (h.trans k) ▸ x := by
  subst b c
  rfl

theorem nativeBlockWordLabel_read {κ : Type} (r : ι → ℕ)
    (a : ι → (selfEqDiscreteFixedSmash X).Obj) (ha : ∀ i, (selfEqDiscreteFixedSmash X).grade (a i) = r i)
    (J : List κ) (B : κ → List ι) (w : List ℕ) (x : ∀ i, smallValue X (r i))
    (h : (selfEqDiscreteFixedSmash X).morGrade
      (wordVal (P := (selfEqDiscreteFixedSmash X).toPermCat) a w (J.flatMap B)) =
      ((J.flatMap B).map r).sum) :
    let Y := smallPointed X
    let l := J.flatMap B
    let b := fun j ↦ ((B j).map r).sum
    let z := fun j ↦ packedPowerValue Y r x true (B j)
    let f : SM X (l.map r).sum := (selfEqDiscreteFixedSmash X).labelAt _ h
    let e : (l.map r).sum = (J.map b).sum := congrArg Sigma.fst (packedPowerValue_flat Y r B x J)
    let e' : ((act w l).map r).sum = (l.map r).sum := ((mayAct_perm_list w l).map r).sum_eq
    nativeSmallLabelAct X (J.map b).sum (e ▸ f) (packedPowerValue Y b z true J) =
      (e'.trans e) ▸ packedPowerValue Y r x true (act w l) := by
  intro Y l b z f e e'
  let d := packedPowerValue Y r x true l
  let d' := packedPowerValue Y r x true (act w l)
  have hp : (e ▸ d : smallValue X (J.map b).sum) = packedPowerValue Y b z true J :=
    castN_of_sig (packedPowerValue_flat Y r B x J) e
  have hw : nativeSmallLabelAct X (l.map r).sum f d = e' ▸ d' :=
    nativeWordLabel_packed_all X r x a ha w l h e'
  refine (congrArg (nativeSmallLabelAct X (J.map b).sum (e ▸ f)) hp.symm).trans
    ((nativeSmallLabelAct_cast X e f d).trans ((congrArg (fun d => e ▸ d) hw).trans ?_))
  exact nativeValue_cast_trans X e' e d'

theorem nativeBlockWordLabel_read_retag {κ : Type} (r : ι → ℕ) (s : κ → ℕ)
    (a : ι → (selfEqDiscreteFixedSmash X).Obj) (ha : ∀ i, (selfEqDiscreteFixedSmash X).grade (a i) = r i)
    (J : List κ) (B : κ → List ι) (w : List ℕ) (x : ∀ i, smallValue X (r i))
    (hs : ∀ j, ((B j).map r).sum = s j)
    (h : (selfEqDiscreteFixedSmash X).morGrade
      (wordVal (P := (selfEqDiscreteFixedSmash X).toPermCat) a w (J.flatMap B)) =
      ((J.flatMap B).map r).sum)
    (e : ((J.flatMap B).map r).sum = (J.map s).sum)
    (e' : ((act w (J.flatMap B)).map r).sum = (J.map s).sum) :
    let Y := smallPointed X
    let l := J.flatMap B
    let z : ∀ j, smallValue X (s j) := fun j ↦ hs j ▸ packedPowerValue Y r x true (B j)
    let f : SM X (l.map r).sum := (selfEqDiscreteFixedSmash X).labelAt _ h
    nativeSmallLabelAct X (J.map s).sum (e ▸ f) (packedPowerValue Y s z true J) =
      e' ▸ packedPowerValue Y r x true (act w l) := by
  have hs' : (fun j ↦ ((B j).map r).sum) = s := funext hs
  subst s
  exact nativeBlockWordLabel_read X r a ha J B w x h

end StableAdams.EvenPicardSpectrum.MayRectification
