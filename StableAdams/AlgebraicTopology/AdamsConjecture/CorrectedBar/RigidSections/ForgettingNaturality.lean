module

public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.RigidSections.Diagram
import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.Functoriality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rigid naturality of coefficient forgetting on the rigid auxiliary bars

* **`rigBarMapG β g`**: the actual rigid structure map `((v, h), y) ↦ ((F(g) v, h), y)` for an arbitrary coefficient
  action `β` of the labels;
  `rigBarMapG_functor_id`, `rigBarMapG_functor_comp`; **`rigidDiagramG β`**: the corresponding rigid diagram of singular
  diagonals;
* **`forgetRig`**: coefficient forgetting `(x, g, y) ↦ (x, g, c y)` along an equivariant coefficient map `c`
  (`KB.kCoefForget`); **`forget_rigBarMap`**: it commutes strictly with every rigid structure map;
* **`forgetNat`**: coefficient forgetting as a natural transformation of rigid diagrams (`J^±` is rigid-natural);
  **`actualForgetNat`**: the actual instance, forgetting the unchanged coefficient `p` to the point.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair StableAdams.ConnectiveComplexKTheory.ForwardMay
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.BlockQuotientDescent StableAdams.PrincipalizationUnitCorrection StableAdams.MaySectionCocycle StableAdams.SectionedFibrationClassification.CBar.KCK

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

variable (X : SmashPow.PtSSet.{u}) {m : ℕ} (I : Vec m) {Y : Type u} [TopologicalSpace Y]
  (β : KLeftAction (LabCoordT (PB X) (mayGrade I)) Y)

/-- **The rigid structure map for an arbitrary coefficient action.** -/
def rigBarMapG {S T : RS m} (g : S ⟶ T) :
    KCorrK (rigidAction (PB X) (mayGrade I) S) β (rigidAction (PB X) (mayGrade I) T) β where
  φ p := (vOf X I T (Fmap (factors X I) g (vRes X I S p.1)), p.2)
  ψ _ l := l
  Q _ y := y
  continuous_φ := continuous_rigBarPhi X I g
  continuous_ψ := continuous_snd.comp continuous_kspace_val
  continuous_Q := continuous_snd.comp continuous_kspace_val
  endpoint p l := by
    refine Prod.ext ?_ rfl
    have h := vRes_act X I T (vOf X I T (Fmap (factors X I) g (vRes X I S p.1)), p.2) l
    rw [vRes_vOf, ← Fmap_actF, ← vRes_act X I S p l] at h
    have h2 := congrArg (vOf X I T) h
    rw [vOf_vRes] at h2
    exact h2.symm
  label_one _ := rfl
  cocycle _ _ _ := rfl
  lastFace _ _ _ := rfl

theorem rigBarMapG_functor_id (S : RS m) : (rigBarMapG X I β (𝟙 S)).functor = KArrowFunctor.id _ := by
  have h : rigBarMapG X I β (𝟙 S) = KCorrK.idData _ _ :=
    kcorrK_ext (funext fun p => Prod.ext (by
      change vOf X I S (Fmap (factors X I) (𝟙 S) (vRes X I S p.1)) = p.1
      rw [Fmap_id, vOf_vRes]) rfl) rfl rfl
  rw [h, KCorrK.functor_id]

theorem rigBarMapG_functor_comp {S T W : RS m} (f : S ⟶ T) (g : T ⟶ W) :
    (rigBarMapG X I β (f ≫ g)).functor = (rigBarMapG X I β f).functor.comp (rigBarMapG X I β g).functor := by
  have h : rigBarMapG X I β (f ≫ g) = KCorrK.comp (rigBarMapG X I β g) (rigBarMapG X I β f) :=
    kcorrK_ext (funext fun p => Prod.ext (by
      change vOf X I W (Fmap (factors X I) (f ≫ g) (vRes X I S p.1)) =
        vOf X I W (Fmap (factors X I) g (vRes X I T (vOf X I T (Fmap (factors X I) f (vRes X I S p.1)))))
      rw [vRes_vOf, Fmap_comp]) rfl) rfl rfl
  rw [h, KCorrK.functor_comp]

/-- **The rigid diagram for an arbitrary coefficient action.** -/
def rigidDiagramG : RS m ⥤ SSet.{u} where
  obj S := ((rigidAction (PB X) (mayGrade I) S).twoSidedCat β).singNerve
  map g := (rigBarMapG X I β g).functor.singNerveMap
  map_id S := by rw [rigBarMapG_functor_id, KArrowFunctor.singNerveMap_id]
  map_comp f g := by rw [rigBarMapG_functor_comp, KArrowFunctor.singNerveMap_comp]

variable {β} {Y' : Type u} [TopologicalSpace Y'] {β' : KLeftAction (LabCoordT (PB X) (mayGrade I)) Y'}
  (c : C(Y, Y')) (hc : ∀ g y, c (β.act g y) = β'.act g (c y))

/-- **Coefficient forgetting on the rigid bar at `S`.** -/
def forgetRig (S : RS m) : KCorrK (rigidAction (PB X) (mayGrade I) S) β (rigidAction (PB X) (mayGrade I) S) β' :=
  KCorrK.ofKCorr (KB.kCoefForget (rigidAction (PB X) (mayGrade I) S) c hc)

/-- **Coefficient forgetting commutes with every rigid structure map.** -/
theorem forget_rigBarMap {S T : RS m} (g : S ⟶ T) :
    KCorrK.comp (rigBarMapG X I β' g) (forgetRig X I c hc S) =
      KCorrK.comp (forgetRig X I c hc T) (rigBarMapG X I β g) :=
  kcorrK_ext rfl rfl rfl

/-- **`J^±` as a natural transformation of rigid diagrams.** -/
def forgetNat : rigidDiagramG X I β ⟶ rigidDiagramG X I β' where
  app S := (forgetRig X I c hc S).functor.singNerveMap
  naturality S T g := by
    change (rigBarMapG X I β g).functor.singNerveMap ≫ (forgetRig X I c hc T).functor.singNerveMap =
      (forgetRig X I c hc S).functor.singNerveMap ≫ (rigBarMapG X I β' g).functor.singNerveMap
    rw [← KCorrK.singNerveMap_comp_corr, ← KCorrK.singNerveMap_comp_corr, forget_rigBarMap]

/-- **The actual coefficient forgetting of `P_I` to the point, rigid-natural.** -/
def actualForgetNat (A : RigSObj.{u}) :
    rigidDiagramG X I (coefAct X I A) ⟶ rigidDiagramG X I (pointAction (LabCoordT (PB X) (mayGrade I))) :=
  forgetNat X I (⟨fun _ => PUnit.unit, continuous_const⟩ : C(PE (factors X I) (sections A.X m I), PUnit.{u + 1}))
    (fun _ _ => rfl)

theorem rigidDiagramG_coef_obj (A : RigSObj.{u}) (S : RS m) :
    (rigidDiagramG X I (coefAct X I A)).obj S = (rigidDiagram A X I).obj S := rfl

end StableAdams.SectionedFibrationClassification.CBar
