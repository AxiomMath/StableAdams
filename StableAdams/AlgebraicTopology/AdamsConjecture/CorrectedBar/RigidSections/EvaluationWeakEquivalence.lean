module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.PrincipalizationMonoid
public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.Evaluation
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.BarModelComparison
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Bisimplicial.Augmentation
public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.RigidSections.Map
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingularDiagonal
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.MayCocycle.SectionAction
import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.Functoriality
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.SimplicialHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weakness of the actual evaluation at every rigid value

For a rigid subset `S`, the actual `S`-rigid auxiliary bar is `B(V_I(S) × H_I^±, M^I × H_I^±, P_I)` (`rigidBar`, the
restricted action `rigidAction` and the unchanged coefficient action `coefAct`).

* `ksingNerveMap_weak_of_section`: for `KBar` internal categories, a projection with a strict section and a continuous
  transformation `σ ∘ P ⟹ id` is a singular weak equivalence;
* `succNe`, `labOf`, `labGK_mk`, `labOf_labGK`, `labOf_mul`, `labOf_one`: through `tupleGK` and
  `ofGK`, the `M^I` labels are exactly the principalization monoid `G`;
* `crdSIdx`, `vRes`, `vOf`, `restrictPoint_insertPt`: `V_I(S) ≃ F_I(S)` (the same coordinates);
* **`rigProj`**: the projection `B(V_I(S) × H_I^±, M^I × H_I^±, P_I) → B(F_I(S), G, P_I)` onto the small
  principalization bar (`bar`, as a `KBar` category); **`rigSec`**: the unit section `x ↦ ((x, 1), p)`,
  `g ↦ (g, 1)`; `rigSec_comp_proj`; **`rigContraction`**: the transformation with components `((v, 1), (1, h), p)`
  (the left regular-bar contraction of the higher factor; no label is inverted); **`rigProj_weak`**;
* **`rigidEvalAug`**: the actual evaluation on the rigid value, the restriction of `evalAug` along the rigid inclusion;
  **`rigidEvalAug_eq`**: it is `rigProj` followed by the evaluation augmentation `p_S(x g₁ ⋯ g_q)` of the small
  bar (`evAug`);
* **`rigidEvalAug_weak`**: for every `RigidHyp` of `(F, E)` it is a Kan–Quillen weak equivalence.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair StableAdams.ConnectiveComplexKTheory.ForwardMay
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.BlockQuotientDescent StableAdams.PrincipalizationUnitCorrection StableAdams.MaySectionCocycle StableAdams.SectionedFibrationClassification.CBar.KCK

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

/-- **A `KBar` projection with a section and a contracting transformation is a singular weak equivalence.** -/
theorem ksingNerveMap_weak_of_section {A B : KArrowCat.{u}} (P : KArrowFunctor A B) (σ : KArrowFunctor B A)
    (hσ : σ.comp P = KArrowFunctor.id B) (τ : KArrowFunctor.ContNatTrans (P.comp σ) (KArrowFunctor.id A)) :
    SSetW.IsWeakEquivalence P.singNerveMap ∧ SSetW.IsWeakEquivalence σ.singNerveMap := by
  refine StableAdams.SectionedFibrationClassification.simplicial_homotopy_equivalence_weak P.singNerveMap σ.singNerveMap ?_ ?_
  · have H := τ.singHomotopy
    rw [KArrowFunctor.singNerveMap_comp, KArrowFunctor.singNerveMap_id] at H
    exact SimpWeak.SimpHomotopic.of_homotopy H
  · rw [← KArrowFunctor.singNerveMap_comp, hσ, KArrowFunctor.singNerveMap_id]
    exact Relation.EqvGen.refl _

/-- `Fin m ≃ {t ≠ 0}`, `i ↦ i + 1`. -/
def succNe (m : ℕ) : Fin m ≃ {t : Fin (m + 1) // t ≠ 0} where
  toFun i := ⟨i.succ, Fin.succ_ne_zero i⟩
  invFun t := t.1.pred t.2
  left_inv i := Fin.pred_succ i
  right_inv t := Subtype.ext (Fin.succ_pred t.1 t.2)

section Labels

variable (X : SmashPow.PtSSet.{u}) {m : ℕ} (I : Vec m)

/-- The `M^I` labels of a point of `G`. -/
def labOf (g : GK (factors X I)) : ∀ t : {t : Fin (m + 1) // t ≠ 0}, (PB X).M (mayGrade I t) :=
  Equiv.piCongrLeft (fun t : {t : Fin (m + 1) // t ≠ 0} => (PB X).M (mayGrade I t)) (succNe m)
    (ofGK (factors X I) g)

theorem labOf_apply (g : GK (factors X I)) (i : Fin m) :
    labOf X I g ⟨i.succ, Fin.succ_ne_zero i⟩ = ofGK (factors X I) g i :=
  Equiv.piCongrLeft_apply_apply _ (succNe m) _ i

theorem continuous_labOf : Continuous (labOf X I) :=
  (Homeomorph.piCongrLeft (Y := fun t : {t : Fin (m + 1) // t ≠ 0} => (PB X).M (mayGrade I t))
    (succNe m)).continuous.comp (continuous_pi fun i => continuous_ofGK_apply (factors X I) i)

theorem labGK_mk (g : GK (factors X I)) (k : HighU (PB X) (mayGrade I)) : labGK X I (labOf X I g, k) = g := by
  have e : (fun i : Fin m => labOf X I g ⟨i.succ, Fin.succ_ne_zero i⟩) = ofGK (factors X I) g :=
    funext (labOf_apply X I g)
  change tupleGK (factors X I) (fun i => labOf X I g ⟨i.succ, Fin.succ_ne_zero i⟩) = g
  rw [e, tupleGK_ofGK]

theorem labOf_labGK (l : LabCoordT (PB X) (mayGrade I)) : labOf X I (labGK X I l) = l.1 := by
  funext t
  obtain ⟨i, rfl⟩ := (succNe m).surjective t
  refine (labOf_apply X I _ i).trans ?_
  exact congrFun (ofGK_tupleGK (factors X I) (fun i => l.1 ⟨i.succ, Fin.succ_ne_zero i⟩)) i

theorem labOf_mul (g h : GK (factors X I)) : labOf X I (g * h) = labOf X I g * labOf X I h := by
  funext t
  obtain ⟨i, rfl⟩ := (succNe m).surjective t
  refine (labOf_apply X I _ i).trans ?_
  rw [ofGK_mul]
  exact (congrArg₂ (· * ·) (labOf_apply X I g i) (labOf_apply X I h i)).symm

theorem labOf_one : labOf X I 1 = 1 := by
  funext t
  obtain ⟨i, rfl⟩ := (succNe m).surjective t
  refine (labOf_apply X I _ i).trans ?_
  rw [ofGK_one]
  rfl

end Labels

section Rigid

variable (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u}) {m : ℕ} (I : Vec m) (S : RS m)

/-- `Crd S ≃ SIdx S`. -/
def crdSIdx : Crd S ≃ SIdx S where
  toFun j := ⟨⟨j.1.succ, Fin.succ_ne_zero _⟩, j.2⟩
  invFun s := ⟨s.1.1.pred s.1.2, by rw [Fin.succ_pred _ s.1.2]; exact s.2⟩
  left_inv j := Subtype.ext (Fin.pred_succ (h := Fin.succ_ne_zero j.1) j.1)
  right_inv s := Subtype.ext (Subtype.ext (Fin.succ_pred s.1.1 s.1.2))

/-- `V_I(S) → F_I(S)`. -/
def vRes (v : VS (PB X) (mayGrade I) S) : Fobj (factors X I) S :=
  fun j => (v (crdSIdx S j) : (PB X).V (mayGrade I j.1.succ))

/-- `F_I(S) → V_I(S)`. -/
def vOf (x : Fobj (factors X I) S) : VS (PB X) (mayGrade I) S :=
  Equiv.piCongrLeft (fun s : SIdx S => (PB X).V (mayGrade I s.1.1)) (crdSIdx S)
    (fun j => (coord (factors X I) x j : (PB X).V (mayGrade I j.1.succ)))

theorem vOf_apply (x : Fobj (factors X I) S) (j : Crd S) :
    vOf X I S x (crdSIdx S j) = (coord (factors X I) x j : (PB X).V (mayGrade I j.1.succ)) :=
  Equiv.piCongrLeft_apply_apply _ (crdSIdx S) _ j

theorem vRes_vOf (x : Fobj (factors X I) S) : vRes X I S (vOf X I S x) = x :=
  funext fun j => vOf_apply X I S x j

theorem vOf_vRes (v : VS (PB X) (mayGrade I) S) : vOf X I S (vRes X I S v) = v := by
  funext s
  obtain ⟨j, rfl⟩ := (crdSIdx S).surjective s
  exact vOf_apply X I S _ j

theorem continuous_vOf : Continuous (vOf X I S) :=
  (Homeomorph.piCongrLeft (Y := fun s : SIdx S => (PB X).V (mayGrade I s.1.1)) (crdSIdx S)).continuous.comp
    (StableAdams.GammaSpaceHomotopyTheory.continuous_ofKSpace _)

theorem restrictPoint_insertPt (v : VS (PB X) (mayGrade I) S) :
    restrictPoint X I S (insertPt S v) = vRes X I S v := by
  funext j
  change insertPt S v ⟨j.1.succ, Fin.succ_ne_zero _⟩ = (v (crdSIdx S j) : (PB X).V (mayGrade I j.1.succ))
  unfold insertPt
  split
  · rfl
  · exact absurd j.2 ‹_›

theorem vRes_act (p : RigidObCoord (PB X) (mayGrade I) S) (l : LabCoordT (PB X) (mayGrade I)) :
    vRes X I S ((rigidAction (PB X) (mayGrade I) S).act p l).1 = actF (vRes X I S p.1) (labGK X I l) := by
  have e := congrArg Prod.fst (insC_act (PB X) (mayGrade I) S p l)
  have h := restrictPoint_actV X (gradedObject I) S (insertPt S p.1) l.1
  rw [← restrictPoint_insertPt, ← restrictPoint_insertPt]
  change restrictPoint X I S (insC (PB X) (mayGrade I) S ((rigidAction (PB X) (mayGrade I) S).act p l)).1 = _
  exact (congrArg (restrictPoint X I S) e).trans h

variable (hE : ∀ S, StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage.IsWeakHausdorff ((sections A.X m I).obj S))

/-- The actual `S`-rigid auxiliary bar. -/
abbrev rigidBar : KArrowCat.{u} := (rigidAction (PB X) (mayGrade I) S).twoSidedCat (coefAct X I A)

/-- The small principalization bar `B(F_I(S), G, P_I)` as a `KBar` category. -/
abbrev smallBar : KArrowCat.{u} :=
  (kRight (rightAct (factors X I) S)).twoSidedCat (kLeft (leftAct (factors X I) (sections A.X m I) hE))

theorem continuous_rigProjPhi :
    Continuous fun p : KSpace (RigidObCoord (PB X) (mayGrade I) S) =>
      (show KSpace (Fobj (factors X I) S) from restrictPoint X I S
        (insC (PB X) (mayGrade I) S (show RigidObCoord (PB X) (mayGrade I) S from p)).1) := by
  have h : Continuous fun p : KSpace (RigidObCoord (PB X) (mayGrade I) S) =>
      restrictPoint X I S (insC (PB X) (mayGrade I) S (show RigidObCoord (PB X) (mayGrade I) S from p)).1 :=
    continuous_toF (factors X I) _ fun j => (continuous_apply (⟨j.1.succ, Fin.succ_ne_zero _⟩ :
      {t : Fin (m + 1) // t ≠ 0})).comp ((continuous_insertPt S).comp (continuous_fst.comp continuous_kspace_val))
  exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (RigidObCoord (PB X) (mayGrade I) S))
    (Fobj (factors X I) S) _).1 h

/-- **The projection onto the small principalization bar**, `((v, h), p) ↦ (v, p)`, `(g, k) ↦ g`. -/
def rigProj : KCorrK (rigidAction (PB X) (mayGrade I) S) (coefAct X I A)
    (kRight (rightAct (factors X I) S)) (kLeft (leftAct (factors X I) (sections A.X m I) hE)) where
  φ p := restrictPoint X I S (insC (PB X) (mayGrade I) S p).1
  ψ _ l := labGK X I l
  Q _ y := y
  continuous_φ := continuous_rigProjPhi X I S
  continuous_ψ := continuous_labGK X I (continuous_snd.comp continuous_kspace_val)
  continuous_Q := continuous_snd.comp continuous_kspace_val
  endpoint p l := by
    change restrictPoint X I S (insertPt S ((rigidAction (PB X) (mayGrade I) S).act p l).1) =
      actF (restrictPoint X I S (insertPt S p.1)) (labGK X I l)
    rw [restrictPoint_insertPt, restrictPoint_insertPt]
    exact vRes_act X I S p l
  label_one _ := labGK_one X I
  cocycle _ g h := labGK_mul X I g h
  lastFace _ _ _ := rfl

/-- **The unit section** `(x, p) ↦ ((x, 1), p)`, `g ↦ (g, 1)`. -/
def rigSec : KCorrK (kRight (rightAct (factors X I) S)) (kLeft (leftAct (factors X I) (sections A.X m I) hE))
    (rigidAction (PB X) (mayGrade I) S) (coefAct X I A) where
  φ x := (vOf X I S x, highOne (PB X) (mayGrade I))
  ψ _ g := (labOf X I g, 1)
  Q _ y := y
  continuous_φ := (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (Fobj (factors X I) S))
    (RigidObCoord (PB X) (mayGrade I) S) _).1
      (((continuous_vOf X I S).comp continuous_kspace_val).prodMk continuous_const)
  continuous_ψ := ((continuous_labOf X I).comp (continuous_snd.comp continuous_kspace_val)).prodMk continuous_const
  continuous_Q := continuous_snd.comp continuous_kspace_val
  endpoint x g := by
    refine Prod.ext ?_ ?_
    · have h := vRes_act X I S (vOf X I S x, highOne (PB X) (mayGrade I)) (labOf X I g, 1)
      rw [labGK_mk, vRes_vOf] at h
      have h2 := congrArg (vOf X I S) h
      rw [vOf_vRes] at h2
      exact h2.symm
    · funext T
      exact (mul_one _).symm
  label_one _ := Prod.ext (labOf_one X I) rfl
  cocycle _ g h := Prod.ext (labOf_mul X I g h) (mul_one 1).symm
  lastFace _ g y := by
    change actP g y = actP (labGK X I (labOf X I g, 1)) y
    rw [labGK_mk]

theorem rigSec_comp_proj : KCorrK.comp (rigProj A X I S hE) (rigSec A X I S hE) = KCorrK.idData _ _ :=
  kcorrK_ext (funext fun x => by
      change restrictPoint X I S (insertPt S (vOf X I S x)) = x
      rw [restrictPoint_insertPt, vRes_vOf])
    (funext fun _ => funext fun g => labGK_mk X I g 1) rfl

theorem rigSec_functor_comp :
    (rigSec A X I S hE).functor.comp (rigProj A X I S hE).functor = KArrowFunctor.id _ := by
  rw [← KCorrK.functor_comp, rigSec_comp_proj, KCorrK.functor_id]

theorem fst_rigidAct_unit (v : VS (PB X) (mayGrade I) S) (k : HighU (PB X) (mayGrade I)) :
    ((rigidAction (PB X) (mayGrade I) S).act (v, highOne (PB X) (mayGrade I)) (1, k)).1 = v := by
  have h := vRes_act X I S (v, highOne (PB X) (mayGrade I)) (1, k)
  have e1 : labGK X I (1, k) = 1 := by
    change tupleGK (factors X I) (fun _ => 1) = 1
    exact tupleGK_one _
  rw [e1] at h
  have h2 := congrArg (vOf X I S) h
  rw [vOf_vRes] at h2
  exact h2.trans (vOf_vRes X I S v)

theorem coefAct_unit (k : HighU (PB X) (mayGrade I)) (y : PE (factors X I) (sections A.X m I)) :
    (coefAct X I A).act (1, k) y = y := by
  change actP (labGK X I (1, k)) y = y
  have e1 : labGK X I (1, k) = 1 := by
    change tupleGK (factors X I) (fun _ => 1) = 1
    exact tupleGK_one _
  rw [e1]
  exact actP_one y

theorem continuous_rigApp :
    Continuous fun o : KSpace (RigidObCoord (PB X) (mayGrade I) S × PE (factors X I) (sections A.X m I)) =>
      (show KSpace (RigidObCoord (PB X) (mayGrade I) S × (LabCoordT (PB X) (mayGrade I) ×
          PE (factors X I) (sections A.X m I))) from
        (((show RigidObCoord (PB X) (mayGrade I) S × PE (factors X I) (sections A.X m I) from o).1.1,
            highOne (PB X) (mayGrade I)),
          ((1 : ∀ t : {t : Fin (m + 1) // t ≠ 0}, (PB X).M (mayGrade I t)),
            (show RigidObCoord (PB X) (mayGrade I) S × PE (factors X I) (sections A.X m I) from o).1.2),
          (show RigidObCoord (PB X) (mayGrade I) S × PE (factors X I) (sections A.X m I) from o).2)) := by
  have h0 := continuous_kspace_val (Y := RigidObCoord (PB X) (mayGrade I) S × PE (factors X I) (sections A.X m I))
  refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff
    (KSpace (RigidObCoord (PB X) (mayGrade I) S × PE (factors X I) (sections A.X m I)))
    (RigidObCoord (PB X) (mayGrade I) S × (LabCoordT (PB X) (mayGrade I) × PE (factors X I) (sections A.X m I)))
    _).1 ?_
  exact (((continuous_fst.comp (continuous_fst.comp h0)).prodMk continuous_const).prodMk
    ((continuous_const.prodMk (continuous_snd.comp (continuous_fst.comp h0))).prodMk (continuous_snd.comp h0)))

/-- **The contracting transformation** `σ ∘ π ⟹ id`, components `((v, 1), (1, h), p) : ((v, 1), p) → ((v, h), p)`. -/
def rigContraction : KArrowFunctor.ContNatTrans ((rigProj A X I S hE).functor.comp (rigSec A X I S hE).functor)
    (KArrowFunctor.id (rigidBar A X I S)) where
  app o := show RigidObCoord (PB X) (mayGrade I) S × (LabCoordT (PB X) (mayGrade I) ×
      PE (factors X I) (sections A.X m I)) from
    (((show RigidObCoord (PB X) (mayGrade I) S × PE (factors X I) (sections A.X m I) from o).1.1,
        highOne (PB X) (mayGrade I)),
      ((1 : ∀ t : {t : Fin (m + 1) // t ≠ 0}, (PB X).M (mayGrade I t)),
        (show RigidObCoord (PB X) (mayGrade I) S × PE (factors X I) (sections A.X m I) from o).1.2),
      (show RigidObCoord (PB X) (mayGrade I) S × PE (factors X I) (sections A.X m I) from o).2)
  continuous_app := continuous_rigApp A X I S
  src_app o := by
    rcases o with ⟨⟨v, k⟩, y⟩
    change (((v, highOne (PB X) (mayGrade I)), (coefAct X I A).act (1, k) y) :
      RigidObCoord (PB X) (mayGrade I) S × PE (factors X I) (sections A.X m I)) =
      ((vOf X I S (restrictPoint X I S (insertPt S v)), highOne (PB X) (mayGrade I)), y)
    rw [coefAct_unit, restrictPoint_insertPt, vOf_vRes]
  tgt_app o := by
    rcases o with ⟨⟨v, k⟩, y⟩
    change (((rigidAction (PB X) (mayGrade I) S).act (v, highOne (PB X) (mayGrade I)) (1, k), y) :
      RigidObCoord (PB X) (mayGrade I) S × PE (factors X I) (sections A.X m I)) = ((v, k), y)
    refine Prod.ext (Prod.ext (fst_rigidAct_unit X I S v k) ?_) rfl
    funext T
    exact one_mul _
  naturality f := by
    rcases f with ⟨⟨v, k⟩, l, y⟩
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change ((vOf X I S (restrictPoint X I S (insertPt S v)), highOne (PB X) (mayGrade I)) :
        RigidObCoord (PB X) (mayGrade I) S) = (v, highOne (PB X) (mayGrade I))
      rw [restrictPoint_insertPt, vOf_vRes]
    · change ((labOf X I (labGK X I l), 1) * ((1 : ∀ t : {t : Fin (m + 1) // t ≠ 0}, (PB X).M (mayGrade I t)),
          ((rigidAction (PB X) (mayGrade I) S).act (v, k) l).2) : LabCoordT (PB X) (mayGrade I)) =
        ((1 : ∀ t : {t : Fin (m + 1) // t ≠ 0}, (PB X).M (mayGrade I t)), k) * l
      rw [labOf_labGK]
      refine Prod.ext ?_ ?_
      · change l.1 * 1 = 1 * l.1
        rw [mul_one, one_mul]
      · change 1 * (fun T => k T * l.2 T) = k * l.2
        rw [one_mul]
        rfl

/-- **The projection onto the small bar is a singular weak equivalence.** -/
theorem rigProj_weak : SSetW.IsWeakEquivalence (rigProj A X I S hE).functor.singNerveMap :=
  (ksingNerveMap_weak_of_section _ _ (rigSec_functor_comp A X I S hE) (rigContraction A X I S hE)).1

/-- **The actual evaluation at the rigid value `S`**: the restriction of `evalAug` along the rigid inclusion. -/
def rigidEvalAug :
    (rigidBar A X I S).singNerve ⟶ TopCat.toSSet.obj (TopCat.of ((sections A.X m I).obj S)) :=
  (insBar A X I S).functor.singNerveMap ≫ evalAug A X I S

/-- **The rigid evaluation is the projection followed by the small-bar evaluation.** -/
theorem rigidEvalAug_eq :
    rigidEvalAug A X I S = (rigProj A X I S hE).functor.singNerveMap ≫
      (singCmp (bar (factors X I) (sections A.X m I) hE S)).inv ≫
        StableAdams.SimplicialSpaceRealization.diagAug (evAug (factors X I) (sections A.X m I) hE S) := by
  ext Δ σ
  apply ((TopCat.of ((sections A.X m I).obj S)).toSSetObjEquiv Δ).injective
  ext w
  rfl

/-- **The actual evaluation is weak at every rigid value**, for every `RigidHyp` of `(F_I, E_I)`. -/
theorem rigidEvalAug_weak (H : RigidHyp (factors X I) (sections A.X m I)) :
    SSetW.IsWeakEquivalence (rigidEvalAug A X I S) := by
  rw [rigidEvalAug_eq A X I S H.wh]
  have h1 := rigProj_weak A X I S H.wh
  have h2 := (singular_rigid_bar_evaluation_equivalence H S).1
  have h3 : SSetW.IsWeakEquivalence (singCmp (bar (factors X I) (sections A.X m I) H.wh S)).inv :=
    SSetW.isWeakEquivalence_of_isIso _
  exact h1.comp (h3.comp h2)

end Rigid

end StableAdams.SectionedFibrationClassification.CBar
