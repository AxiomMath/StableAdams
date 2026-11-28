module

public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.RigidSections.EvaluationWeakEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.Functoriality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rigid naturality of the actual evaluation at rigid values

* **`rigBarMap f`**: for every rigid morphism `f : S ⟶ T`, the actual rigid structure map of the `S`-rigid auxiliary bar,
  `((v, h), p) ↦ ((F(f) v, h), p)` (keep the coordinates in the support of `f`, basepoints elsewhere), with identity labels
  and the unchanged coefficient `p`; `rigBarMap_id`, `rigBarMap_comp`: it is functorial;
* **`evalFun_rigid`**, **`rigidEval_rigid`**, `rigidEval_rigid_singNerve`: the evaluation is rigid-natural,
  `ev_T ∘ B(f) = E(f) ∘ ev_S` (every coefficient `p` is a natural transformation, `nat_natural`).
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair StableAdams.ConnectiveComplexKTheory.ForwardMay
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.BlockQuotientDescent StableAdams.PrincipalizationUnitCorrection StableAdams.MaySectionCocycle StableAdams.SectionedFibrationClassification.CBar.KCK

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

variable (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u}) {m : ℕ} (I : Vec m)

theorem continuous_rigBarPhi {S T : RS m} (f : S ⟶ T) :
    Continuous fun p : KSpace (RigidObCoord (PB X) (mayGrade I) S) =>
      (show KSpace (RigidObCoord (PB X) (mayGrade I) T) from
        (vOf X I T (Fmap (factors X I) f (vRes X I S (show RigidObCoord (PB X) (mayGrade I) S from p).1)),
          (show RigidObCoord (PB X) (mayGrade I) S from p).2)) := by
  have h0 := continuous_kspace_val (Y := RigidObCoord (PB X) (mayGrade I) S)
  have h1 : Continuous fun p : KSpace (RigidObCoord (PB X) (mayGrade I) S) =>
      vRes X I S (show RigidObCoord (PB X) (mayGrade I) S from p).1 :=
    continuous_toF (factors X I) _ fun j => (continuous_apply (crdSIdx S j)).comp (continuous_fst.comp h0)
  have h2 := (continuous_vOf X I T).comp ((continuous_Fmap (factors X I) f).comp h1)
  exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (RigidObCoord (PB X) (mayGrade I) S))
    (RigidObCoord (PB X) (mayGrade I) T) _).1 (h2.prodMk (continuous_snd.comp h0))

/-- **The actual rigid structure map of the rigid auxiliary bars**, `((v, h), p) ↦ ((F(f) v, h), p)`. -/
def rigBarMap {S T : RS m} (f : S ⟶ T) :
    KCorrK (rigidAction (PB X) (mayGrade I) S) (coefAct X I A) (rigidAction (PB X) (mayGrade I) T) (coefAct X I A) where
  φ p := (vOf X I T (Fmap (factors X I) f (vRes X I S p.1)), p.2)
  ψ _ l := l
  Q _ y := y
  continuous_φ := continuous_rigBarPhi X I f
  continuous_ψ := continuous_snd.comp continuous_kspace_val
  continuous_Q := continuous_snd.comp continuous_kspace_val
  endpoint p l := by
    refine Prod.ext ?_ rfl
    have h := vRes_act X I T (vOf X I T (Fmap (factors X I) f (vRes X I S p.1)), p.2) l
    rw [vRes_vOf, ← Fmap_actF, ← vRes_act X I S p l] at h
    have h2 := congrArg (vOf X I T) h
    rw [vOf_vRes] at h2
    exact h2.symm
  label_one _ := rfl
  cocycle _ _ _ := rfl
  lastFace _ _ _ := rfl

theorem rigBarMap_id (S : RS m) : rigBarMap A X I (𝟙 S) = KCorrK.idData _ _ :=
  kcorrK_ext (funext fun p => Prod.ext (by
      change vOf X I S (Fmap (factors X I) (𝟙 S) (vRes X I S p.1)) = p.1
      rw [Fmap_id, vOf_vRes]) rfl) rfl rfl

theorem rigBarMap_comp {S T W : RS m} (f : S ⟶ T) (g : T ⟶ W) :
    rigBarMap A X I (f ≫ g) = KCorrK.comp (rigBarMap A X I g) (rigBarMap A X I f) :=
  kcorrK_ext (funext fun p => Prod.ext (by
      change vOf X I W (Fmap (factors X I) (f ≫ g) (vRes X I S p.1)) =
        vOf X I W (Fmap (factors X I) g (vRes X I T (vOf X I T (Fmap (factors X I) f (vRes X I S p.1)))))
      rw [vRes_vOf, Fmap_comp]) rfl) rfl rfl

theorem rigBarMap_functor_comp {S T W : RS m} (f : S ⟶ T) (g : T ⟶ W) :
    (rigBarMap A X I (f ≫ g)).functor = (rigBarMap A X I f).functor.comp (rigBarMap A X I g).functor := by
  rw [rigBarMap_comp, KCorrK.functor_comp]

theorem rigBarMap_functor_id (S : RS m) : (rigBarMap A X I (𝟙 S)).functor = KArrowFunctor.id _ := by
  rw [rigBarMap_id, KCorrK.functor_id]

/-- **The evaluation is rigid-natural at the terminal vertex**: `p_T(F(f) v) = E(f)(p_S(v))`. -/
theorem evalFun_rigid {S T : RS m} (f : S ⟶ T) (p : RigidObCoord (PB X) (mayGrade I) S)
    (y : PE (factors X I) (sections A.X m I)) :
    evalFun A X I T (insC (PB X) (mayGrade I) T ((rigBarMap A X I f).φ p)) y =
      ((sections A.X m I).map f).hom (evalFun A X I S (insC (PB X) (mayGrade I) S p) y) := by
  change (nat (PtoNE _ _ y)).val T (restrictPoint X I T
      (insertPt T (vOf X I T (Fmap (factors X I) f (vRes X I S p.1))))) =
    ((sections A.X m I).map f).hom ((nat (PtoNE _ _ y)).val S (restrictPoint X I S (insertPt S p.1)))
  rw [restrictPoint_insertPt, restrictPoint_insertPt, vRes_vOf]
  exact (nat_natural (PtoNE _ _ y) f (vRes X I S p.1)).symm

/-- Functors into a discrete category: the arrow map is the object map of the target. -/
theorem disc_morMap {C : KArrowCat.{u}} {T : Type u} [TopologicalSpace T] {cg : UCompactlyGeneratedSpace.{u} T}
    (F : KArrowFunctor C (discCat T cg)) (f : C.Mor) : F.morMap f = F.obMap (C.tgt f) :=
  F.tgt_morMap f

/-- **Rigid naturality of the evaluation on rigid values** (continuous internal functors). -/
theorem rigidEval_rigid {S T : RS m} (f : S ⟶ T) :
    (rigBarMap A X I f).functor.comp ((insBar A X I T).functor.comp (evalFunctor A X I T)) =
      ((insBar A X I S).functor.comp (evalFunctor A X I S)).comp (discMap ((sections A.X m I).map f).hom) := by
  have hob : ∀ o, ((rigBarMap A X I f).functor.comp ((insBar A X I T).functor.comp (evalFunctor A X I T))).obMap o =
      (((insBar A X I S).functor.comp (evalFunctor A X I S)).comp
        (discMap ((sections A.X m I).map f).hom)).obMap o := fun _ => evalFun_rigid A X I f _ _
  exact KCorrK.functor_ext (funext hob) (funext fun f' =>
    (disc_morMap _ f').trans ((hob _).trans (disc_morMap _ f').symm))

theorem rigidEval_rigid_singNerve {S T : RS m} (f : S ⟶ T) :
    (rigBarMap A X I f).functor.singNerveMap ≫ (insBar A X I T).functor.singNerveMap ≫
        (evalFunctor A X I T).singNerveMap =
      (insBar A X I S).functor.singNerveMap ≫ (evalFunctor A X I S).singNerveMap ≫
        (discMap ((sections A.X m I).map f).hom).singNerveMap := by
  have h := congrArg KArrowFunctor.singNerveMap (rigidEval_rigid A X I f)
  simp only [KArrowFunctor.singNerveMap_comp, Category.assoc] at h
  exact h

variable (hA : StableAdams.SectionedSmashFibration.SectionedGammaSpace.IsSectioned X A) {n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)

end StableAdams.SectionedFibrationClassification.CBar
