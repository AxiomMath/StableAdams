module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.FieldPoints.RigidMaps
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.Teichmuller.ActionNerve
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# Teichmüller naturality in the rigid May lifts

Field-point models of the rigid insertions and retractions (`mInsCoord`, `mRetrCoord`;
`ptsCoordOIS_ins`, `ptsCoordOIS_retr`) and a generic transfer principle (`rigPtsIso_nat`, `teichRigPts_nat`)
give Teichmüller naturality of the actual rigid-nerve Teichmüller map `teichRigPts` in rigid insertions
(`teichRigPts_ins`), retractions (`teichRigPts_retr`), full-support May maps (`teichRigPts_fd`, via `teichRigPts_univ`) and
therefore in every rigid May lift `fdRigCoord` (`teichRigPts_fdRig`), for every grading, pointed map
and support.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 4000000

section models

variable (F : Type) [Field F] {n : ℕ} (J : Fin n → ℕ)

theorem mIns_act (R S : Finset (Fin n)) (s : SimplexCategoryᵒᵖ) (o : OModel F J s R) (g : KModel F J) :
    mIns F J R S s (oAct F J s R o g) = oAct F J s S (mIns F J R S s o) g := by
  refine Prod.ext (funext fun k => ?_) rfl
  change (if h : sEnum S k ∈ R then castM F J (sEnum_idx h) (mAct F _ s (o.1 (idx h)) (g.1 _)) else mBase F _ s) =
    mAct F _ s (if h : sEnum S k ∈ R then castM F J (sEnum_idx h) (o.1 (idx h)) else mBase F _ s) (g.1 (sEnum S k))
  split_ifs with h
  · rw [castM_mAct F J _ _ g.1]
  · rw [mAct_base]

theorem mIns_map (R S : Finset (Fin n)) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') (o : OModel F J s R) :
    mIns F J R S s' ((oSimp F J R).map α o) = (oSimp F J S).map α (mIns F J R S s o) := by
  refine Prod.ext (funext fun k => ?_) rfl
  change (if h : sEnum S k ∈ R then castM F J (sEnum_idx h) (((sphereModel _).obj (unitsDisc F)).map α (o.1 (idx h)))
      else mBase F _ s') =
    ((sphereModel _).obj (unitsDisc F)).map α (if h : sEnum S k ∈ R then castM F J (sEnum_idx h) (o.1 (idx h))
      else mBase F _ s)
  split_ifs with h
  · rw [castM_map]
  · rw [map_mBase]

theorem mRetr_act {R S : Finset (Fin n)} (hRS : R ⊆ S) (s : SimplexCategoryᵒᵖ) (o : OModel F J s S)
    (g : KModel F J) : mRetr F J hRS s (oAct F J s S o g) = oAct F J s R (mRetr F J hRS s o) g :=
  Prod.ext (funext fun _ => castM_mAct F J _ _ g.1) rfl

theorem mRetr_map {R S : Finset (Fin n)} (hRS : R ⊆ S) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s')
    (o : OModel F J s S) : mRetr F J hRS s' ((oSimp F J S).map α o) = (oSimp F J R).map α (mRetr F J hRS s o) :=
  Prod.ext (funext fun _ => castM_map F J _ α _) rfl

/-- The model coordinate functor of the rigid insertion. -/
def mInsCoord (R S : Finset (Fin n)) : SimpCoord (oSimpData F J R) (oSimpData F J S) where
  Φ s := CoordFunctor.ofEquivariant (mIns F J R S s) (MonoidHom.id _) (fun o g => mIns_act F J R S s o g)
  F_natural α o := (mIns_map F J R S α o).symm
  L_natural _ _ _ := rfl

/-- The model coordinate functor of the rigid retraction. -/
def mRetrCoord {R S : Finset (Fin n)} (hRS : R ⊆ S) : SimpCoord (oSimpData F J S) (oSimpData F J R) where
  Φ s := CoordFunctor.ofEquivariant (mRetr F J hRS s) (MonoidHom.id _) (fun o g => mRetr_act F J hRS s o g)
  F_natural α o := (mRetr_map F J hRS α o).symm
  L_natural _ _ _ := rfl

lemma ptsCoordOIS_ins (R S : Finset (Fin n)) :
    (ptsCoordOIS F J R).ptDiagHom ≫ (ptsCoord (insSimpCoord PZ J (basepointFixed_SN ZB) R S) (TF F)).ptDiagHom =
      (mInsCoord F J R S).ptDiagHom ≫ (ptsCoordOIS F J S).ptDiagHom := by
  ext s p
  refine Prod.ext (OPts_ins F J R S s p.1).symm (funext fun k => ?_)
  change lift _ (KPts F J (p.2 k)) ≫ ((insSimpCoord PZ J (basepointFixed_SN ZB) R S).Φ s).L = KPts F J (p.2 k)
  rw [insSimp_L, lift_snd]

lemma ptsCoordOIS_retr {R S : Finset (Fin n)} (hRS : R ⊆ S) :
    (ptsCoordOIS F J S).ptDiagHom ≫ (ptsCoord (retrSimpCoord PZ J hRS) (TF F)).ptDiagHom =
      (mRetrCoord F J hRS).ptDiagHom ≫ (ptsCoordOIS F J R).ptDiagHom := by
  ext s p
  refine Prod.ext (OPts_retr F J hRS s p.1).symm (funext fun k => ?_)
  change lift _ (KPts F J (p.2 k)) ≫ ((retrSimpCoord PZ J hRS).Φ s).L = KPts F J (p.2 k)
  rw [retrSimp_L, lift_snd]

/-- **Generic transport of a model of a simplicial coordinate functor to the rigid nerve points.** -/
theorem rigPtsIso_nat {n' : ℕ} {J' : Fin n' → ℕ} {S : Finset (Fin n)} {T : Finset (Fin n')}
    (Ψ : SimplicialCoordFunctor (PZ.actSimp J S) (PZ.actSimp J' T)) (M : SimpCoord (oSimpData F J S) (oSimpData F J' T))
    (h : (ptsCoordOIS F J S).ptDiagHom ≫ (ptsCoord Ψ (TF F)).ptDiagHom = M.ptDiagHom ≫ (ptsCoordOIS F J' T).ptDiagHom) :
    Functor.whiskerRight Ψ.diagHom (coyoneda.obj (op (TF F))) ≫ (rigPtsIso F J' T).hom =
      (rigPtsIso F J S).hom ≫ M.ptDiagHom := by
  have := isIso_ptsCoordOIS F J S
  have := isIso_ptsCoordOIS F J' T
  change _ ≫ (diagPtsIso _ _).hom ≫ inv (ptsCoordOIS F J' T).ptDiagHom =
    ((diagPtsIso _ _).hom ≫ inv (ptsCoordOIS F J S).ptDiagHom) ≫ _
  rw [← Category.assoc, diagPtsIso_diagHom, Category.assoc, Category.assoc]
  congr 1
  rw [IsIso.eq_inv_comp, ← Category.assoc, h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end models

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)

/-- **Generic Teichmüller naturality**: a simplicial coordinate functor whose field-point models
commute with the model Teichmüller maps commutes with `teichRigPts`. -/
theorem teichRigPts_nat {n n' : ℕ} {J : Fin n → ℕ} {J' : Fin n' → ℕ} {S : Finset (Fin n)} {T : Finset (Fin n')}
    (Ψ : SimplicialCoordFunctor (PZ.actSimp J S) (PZ.actSimp J' T))
    (MF : SimpCoord (oSimpData (Fqbar q) J S) (oSimpData (Fqbar q) J' T)) (MC : SimpCoord (oSimpData ℂ J S) (oSimpData ℂ J' T))
    (hF : (ptsCoordOIS (Fqbar q) J S).ptDiagHom ≫ (ptsCoord Ψ (TF (Fqbar q))).ptDiagHom =
      MF.ptDiagHom ≫ (ptsCoordOIS (Fqbar q) J' T).ptDiagHom)
    (hC : (ptsCoordOIS ℂ J S).ptDiagHom ≫ (ptsCoord Ψ (TF ℂ)).ptDiagHom = MC.ptDiagHom ≫ (ptsCoordOIS ℂ J' T).ptDiagHom)
    (hT : MF.ptDiagHom ≫ (teichCoord E J' T).ptDiagHom = (teichCoord E J S).ptDiagHom ≫ MC.ptDiagHom) :
    Functor.whiskerRight Ψ.diagHom (coyoneda.obj (op (TF (Fqbar q)))) ≫ teichRigPts E J' T =
      teichRigPts E J S ≫ Functor.whiskerRight Ψ.diagHom (coyoneda.obj (op (TF ℂ))) := by
  have hC1 := rigPtsIso_nat ℂ J Ψ MC hC
  have hC' : (rigPtsIso ℂ J S).inv ≫ Functor.whiskerRight Ψ.diagHom (coyoneda.obj (op (TF ℂ))) =
      MC.ptDiagHom ≫ (rigPtsIso ℂ J' T).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hC1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  unfold teichRigPts
  rw [Category.assoc, Category.assoc, hC', ← Category.assoc _ (rigPtsIso (Fqbar q) J' T).hom,
    rigPtsIso_nat (Fqbar q) J Ψ MF hF, Category.assoc, reassoc_of% hT]

lemma teichCoord_ins {n : ℕ} (J : Fin n → ℕ) (R S : Finset (Fin n)) :
    (mInsCoord (Fqbar q) J R S).ptDiagHom ≫ (teichCoord E J S).ptDiagHom =
      (teichCoord E J R).ptDiagHom ≫ (mInsCoord ℂ J R S).ptDiagHom := by
  ext s p
  refine Prod.ext (Prod.ext (funext fun k => ?_) rfl) rfl
  change mIota E _ s (if h : sEnum S k ∈ R then castM (Fqbar q) J (sEnum_idx h) (p.1.1 (idx h)) else mBase (Fqbar q) _ s) =
    (if h : sEnum S k ∈ R then castM ℂ J (sEnum_idx h) (mIota E _ s (p.1.1 (idx h))) else mBase ℂ _ s)
  split_ifs with h
  · rw [mIota_castM]
  · exact mIota_base E _ s

lemma teichCoord_retr {n : ℕ} (J : Fin n → ℕ) {R S : Finset (Fin n)} (hRS : R ⊆ S) :
    (mRetrCoord (Fqbar q) J hRS).ptDiagHom ≫ (teichCoord E J R).ptDiagHom =
      (teichCoord E J S).ptDiagHom ≫ (mRetrCoord ℂ J hRS).ptDiagHom := by
  ext s p
  exact Prod.ext (Prod.ext (funext fun j => mIota_castM J E _ _) rfl) rfl

/-- **Teichmüller naturality in the rigid insertions.** -/
theorem teichRigPts_ins {n : ℕ} (J : Fin n → ℕ) (R S : Finset (Fin n)) :
    Functor.whiskerRight (insSimpCoord PZ J (basepointFixed_SN ZB) R S).diagHom (coyoneda.obj (op (TF (Fqbar q)))) ≫
        teichRigPts E J S =
      teichRigPts E J R ≫ Functor.whiskerRight (insSimpCoord PZ J (basepointFixed_SN ZB) R S).diagHom
        (coyoneda.obj (op (TF ℂ))) :=
  teichRigPts_nat E _ _ _ (ptsCoordOIS_ins _ J R S) (ptsCoordOIS_ins _ J R S) (teichCoord_ins E J R S)

/-- **Teichmüller naturality in the rigid retractions.** -/
theorem teichRigPts_retr {n : ℕ} (J : Fin n → ℕ) {R S : Finset (Fin n)} (hRS : R ⊆ S) :
    Functor.whiskerRight (retrSimpCoord PZ J hRS).diagHom (coyoneda.obj (op (TF (Fqbar q)))) ≫ teichRigPts E J R =
      teichRigPts E J S ≫ Functor.whiskerRight (retrSimpCoord PZ J hRS).diagHom (coyoneda.obj (op (TF ℂ))) :=
  teichRigPts_nat E _ _ _ (ptsCoordOIS_retr _ J hRS) (ptsCoordOIS_retr _ J hRS) (teichCoord_retr E J hRS)

/-- **Teichmüller naturality in the full-support May maps**, through `teichRigPts_univ`. -/
theorem teichRigPts_fd {m n : ℕ} (I : Fin m → ℕ) (d : PtMap m n) :
    Functor.whiskerRight (fdSimpCoord PZ I d).diagHom (coyoneda.obj (op (TF (Fqbar q)))) ≫
        teichRigPts E (imgGrading I d) Finset.univ =
      teichRigPts E I Finset.univ ≫ Functor.whiskerRight (fdSimpCoord PZ I d).diagHom (coyoneda.obj (op (TF ℂ))) := by
  rw [teichRigPts_univ, teichRigPts_univ]
  exact teichDiag_diagMap E I d

/-- **Teichmüller naturality in every rigid May lift** `fdRigCoord` (insert basepoints, apply `(F_d, H_d)`, retract
to the retained support), every grading `I`, pointed map `d` and support `U`. -/
theorem teichRigPts_fdRig {m n : ℕ} (I : Fin m → ℕ) (d : PtMap m n) (U : Finset (Fin m)) :
    Functor.whiskerRight (fdRigCoord PZ (basepointFixed_SN ZB) I d U).diagHom (coyoneda.obj (op (TF (Fqbar q)))) ≫
        teichRigPts E (imgGrading I d) (dI I d U) =
      teichRigPts E I U ≫
        Functor.whiskerRight (fdRigCoord PZ (basepointFixed_SN ZB) I d U).diagHom (coyoneda.obj (op (TF ℂ))) := by
  rw [fdRigCoord, SimplicialCoordFunctor.diagHom_comp, SimplicialCoordFunctor.diagHom_comp,
    Functor.whiskerRight_comp, Functor.whiskerRight_comp, Functor.whiskerRight_comp, Functor.whiskerRight_comp]
  simp only [Category.assoc]
  rw [teichRigPts_retr, reassoc_of% (teichRigPts_fd E I d), reassoc_of% (teichRigPts_ins E I U Finset.univ)]

end StableAdams.ArithmeticFractureSquare.PointNerve
