module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.BasepointFixed
public import Aesop.BuiltinRules
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.FieldPoints.RigidNerve
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# The rigid maps on the field points of the actual rigid nerves

For the `(S, N)` system over `Spec ℤ` (with its basepoint-fixedness `basepointFixed_SN`):

* `mBase` (`XPts_base`): the model basepoint is the sphere basepoint (rank zero: the point);
* `mRetr`, `mIns`, `mRig` (`OPts_retr`, `OPts_ins`, `OPts_rig`): the model retraction, basepoint insertion and
  rigid partial identity with support `U ⊆ S ∩ T` match `retr`, `ins`, `rigidMap` on `F`-points; they
  are equivariant (`mRig_act`) and simplicial (`mRig_map`);
* **`rigPtsIso_rig`**: under `rigPtsIso`, the rigid nerve maps `rigCoord` (raising and lowering of
  supports, including the empty support) act on the points of every `D_J^S` by the model maps `mRigCoord`;
* **`teichRigPts_rig`**: the Teichmüller map of nerve points is natural in every rigid map.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 2000000

variable (F : Type) [Field F]

/-! ### The model basepoint and index transport -/

/-- The model basepoint of the rank-`i` sphere factor (the point in rank zero, the basepoint summand otherwise). -/
def mBase : (i : ℕ) → (s : SimplexCategoryᵒᵖ) → MX F i s
  | 0, _ => (PUnit.unit : PUnit.{1})
  | m + 1, s => (Sum.inl PUnit.unit : Pow Fˣ (m + 1) s.unop)

theorem XPts_base (i : ℕ) (s : SimplexCategoryᵒᵖ) : XPts F i s (mBase F i s) = toUnit (TF F) ≫ PZ.pt i s := by
  match i with
  | 0 => exact toUnit_unique _ _
  | m + 1 =>
    ext1
    change toZB _ ≫ coprod.inl = (toUnit (TF F)).left ≫ coprod.inl
    congr 1

theorem mAct_base (i : ℕ) (s : SimplexCategoryᵒᵖ) (x : Normalizer i Fˣ) :
    mAct F i s (mBase F i s) x = mBase F i s := by
  match i with
  | 0 => rfl
  | m + 1 => rfl

theorem map_mBase (i : ℕ) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') :
    ((sphereModel i).obj (unitsDisc F)).map α (mBase F i s) = mBase F i s' := by
  match i with
  | 0 => rfl
  | m + 1 => rfl

variable {n : ℕ} (J : Fin n → ℕ)

/-- Transport of a model sphere point along an equality of indices. -/
def castM {t t' : Fin n} (e : t = t') {s : SimplexCategoryᵒᵖ} (v : MX F (J t) s) : MX F (J t') s := e ▸ v

theorem XPts_castM {t t' : Fin n} (e : t = t') {s : SimplexCategoryᵒᵖ} (v : MX F (J t) s) :
    XPts F (J t') s (castM F J e v) = XPts F (J t) s v ≫ PZ.castX J s e := by
  subst e
  simp [castM]

theorem castM_mAct {t t' : Fin n} (e : t = t') {s : SimplexCategoryᵒᵖ} (v : MX F (J t) s)
    (g : ∀ u, Normalizer (J u) Fˣ) :
    castM F J e (mAct F (J t) s v (g t)) = mAct F (J t') s (castM F J e v) (g t') := by
  subst e; rfl

theorem castM_map {t t' : Fin n} (e : t = t') {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') (v : MX F (J t) s) :
    castM F J e (((sphereModel (J t)).obj (unitsDisc F)).map α v) =
      ((sphereModel (J t')).obj (unitsDisc F)).map α (castM F J e v) := by
  subst e; rfl

/-! ### Model retractions and insertions -/

/-- The model retraction `O_{J,S} → O_{J,R}` (`R ⊆ S`). -/
def mRetr {R S : Finset (Fin n)} (hRS : R ⊆ S) (s : SimplexCategoryᵒᵖ) (o : OModel F J s S) : OModel F J s R :=
  (fun j => castM F J (sEnum_idx (hRS (Finset.orderEmbOfFin_mem R rfl j))) (o.1 (idx (hRS (Finset.orderEmbOfFin_mem R rfl j)))),
    o.2)

/-- The model insertion `O_{J,R} → O_{J,S}`: missing singleton coordinates are model basepoints. -/
def mIns (R S : Finset (Fin n)) (s : SimplexCategoryᵒᵖ) (o : OModel F J s R) : OModel F J s S :=
  (fun k => if h : sEnum S k ∈ R then castM F J (sEnum_idx h) (o.1 (idx h)) else mBase F _ s, o.2)

theorem OPts_retr {R S : Finset (Fin n)} (hRS : R ⊆ S) (s : SimplexCategoryᵒᵖ) (o : OModel F J s S) :
    OPts F J s R (mRetr F J hRS s o) = OPts F J s S o ≫ PZ.retr J s hRS := by
  refine PZ.OIS_ext J (fun j => ?_) ?_
  · rw [OPts_xc, Category.assoc, retr_xc, ← Category.assoc, OPts_xc]
    exact XPts_castM F J _ _
  · rw [OPts_cc, Category.assoc, retr_cc, OPts_cc]
    rfl

theorem OPts_ins (R S : Finset (Fin n)) (s : SimplexCategoryᵒᵖ) (o : OModel F J s R) :
    OPts F J s S (mIns F J R S s o) = OPts F J s R o ≫ PZ.ins J s R S := by
  refine PZ.OIS_ext J (fun k => ?_) ?_
  · rw [OPts_xc]
    by_cases h : sEnum S k ∈ R
    · rw [Category.assoc, ins_xc_mem (h := h), ← Category.assoc, OPts_xc]
      change XPts F _ s (if h : sEnum S k ∈ R then castM F J (sEnum_idx h) (o.1 (idx h)) else mBase F _ s) = _
      rw [dite_eq_left_of_eq_true (eq_true h)]
      exact XPts_castM F J _ _
    · rw [Category.assoc, ins_xc_not_mem (h := h)]
      change XPts F _ s (if h : sEnum S k ∈ R then castM F J (sEnum_idx h) (o.1 (idx h)) else mBase F _ s) = _
      rw [dite_eq_right_of_eq_false (eq_false h), XPts_base, ← Category.assoc, comp_toUnit]
  · rw [OPts_cc, Category.assoc, ins_cc, OPts_cc]
    rfl

/-- The model rigid map of a partial identity with support `U ⊆ S ∩ T`: retract to `U`, insert basepoints. -/
def mRig {S T U : Finset (Fin n)} (hUS : U ⊆ S) (s : SimplexCategoryᵒᵖ) (o : OModel F J s S) : OModel F J s T :=
  mIns F J U T s (mRetr F J hUS s o)

theorem OPts_rig {S T U : Finset (Fin n)} (hUS : U ⊆ S) (hUT : U ⊆ T) (s : SimplexCategoryᵒᵖ) (o : OModel F J s S) :
    OPts F J s T (mRig F J (T := T) hUS s o) = OPts F J s S o ≫ PZ.rigidMap J s hUS hUT := by
  rw [mRig, OPts_ins, OPts_retr, Category.assoc]
  rfl

theorem mRig_act {S T U : Finset (Fin n)} (hUS : U ⊆ S) (s : SimplexCategoryᵒᵖ) (o : OModel F J s S)
    (g : KModel F J) :
    mRig F J (T := T) hUS s (oAct F J s S o g) = oAct F J s T (mRig F J (T := T) hUS s o) g := by
  refine Prod.ext (funext fun k => ?_) rfl
  change (if h : sEnum T k ∈ U then castM F J (sEnum_idx h) (castM F J _ (mAct F _ s (o.1 _) (g.1 _))) else
      mBase F _ s) =
    mAct F _ s (if h : sEnum T k ∈ U then castM F J (sEnum_idx h) (castM F J _ (o.1 _)) else mBase F _ s)
      (g.1 (sEnum T k))
  split_ifs with h
  · rw [castM_mAct F J _ _ g.1, castM_mAct F J _ _ g.1]
  · rw [mAct_base]

theorem mRig_map {S T U : Finset (Fin n)} (hUS : U ⊆ S) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s')
    (o : OModel F J s S) :
    mRig F J (T := T) hUS s' ((oSimp F J S).map α o) = (oSimp F J T).map α (mRig F J (T := T) hUS s o) := by
  refine Prod.ext (funext fun k => ?_) rfl
  change (if h : sEnum T k ∈ U then castM F J (sEnum_idx h) (castM F J _
      (((sphereModel _).obj (unitsDisc F)).map α (o.1 _))) else mBase F _ s') =
    ((sphereModel _).obj (unitsDisc F)).map α
      (if h : sEnum T k ∈ U then castM F J (sEnum_idx h) (castM F J _ (o.1 _)) else mBase F _ s)
  split_ifs with h
  · rw [castM_map, castM_map]
  · rw [map_mBase]

/-- **The model coordinate functor of the rigid map** (labels unchanged). -/
def mRigCoord {S T U : Finset (Fin n)} (hUS : U ⊆ S) : SimpCoord (oSimpData F J S) (oSimpData F J T) where
  Φ s := CoordFunctor.ofEquivariant (mRig F J (T := T) hUS s) (MonoidHom.id _)
    (fun o g => mRig_act F J hUS s o g)
  F_natural α o := (mRig_map F J hUS α o).symm
  L_natural _ _ _ := rfl

lemma ptsCoordOIS_rig {S T U : Finset (Fin n)} (hUS : U ⊆ S) (hUT : U ⊆ T) :
    (ptsCoordOIS F J S).ptDiagHom ≫ (ptsCoord (rigCoord PZ (basepointFixed_SN ZB) J hUS hUT) (TF F)).ptDiagHom =
      (mRigCoord F J (T := T) hUS).ptDiagHom ≫ (ptsCoordOIS F J T).ptDiagHom := by
  ext s p
  refine Prod.ext (OPts_rig F J hUS hUT s p.1).symm (funext fun k => ?_)
  change lift _ (KPts F J (p.2 k)) ≫ ((rigCoord PZ (basepointFixed_SN ZB) J hUS hUT).Φ s).L = KPts F J (p.2 k)
  rw [rigCoord_L, lift_snd]

/-- **The rigid maps on the field points of the actual rigid nerves are the model rigid maps**
(every partial identity with support `U ⊆ S ∩ T`, every grading, every degree). -/
theorem rigPtsIso_rig {S T U : Finset (Fin n)} (hUS : U ⊆ S) (hUT : U ⊆ T) :
    Functor.whiskerRight (rigCoord PZ (basepointFixed_SN ZB) J hUS hUT).diagHom (coyoneda.obj (op (TF F))) ≫
        (rigPtsIso F J T).hom = (rigPtsIso F J S).hom ≫ (mRigCoord F J (T := T) hUS).ptDiagHom := by
  have := isIso_ptsCoordOIS F J S
  have := isIso_ptsCoordOIS F J T
  change _ ≫ (diagPtsIso _ _).hom ≫ inv (ptsCoordOIS F J T).ptDiagHom =
    ((diagPtsIso _ _).hom ≫ inv (ptsCoordOIS F J S).ptDiagHom) ≫ _
  rw [← Category.assoc, diagPtsIso_diagHom, Category.assoc, Category.assoc]
  congr 1
  rw [IsIso.eq_inv_comp, ← Category.assoc, ptsCoordOIS_rig, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]

/-! ### Teichmüller naturality in the rigid maps -/

section teich

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)

theorem mIota_castM {t t' : Fin n} (e : t = t') {s : SimplexCategoryᵒᵖ} (v : MX (Fqbar q) (J t) s) :
    mIota E (J t') s (castM (Fqbar q) J e v) = castM ℂ J e (mIota E (J t) s v) := by
  subst e; rfl

theorem mIota_base (i : ℕ) (s : SimplexCategoryᵒᵖ) : mIota E i s (mBase (Fqbar q) i s) = mBase ℂ i s := by
  match i with
  | 0 => rfl
  | m + 1 => rfl

lemma teichCoord_rig {S T U : Finset (Fin n)} (hUS : U ⊆ S) :
    (mRigCoord (Fqbar q) J (T := T) hUS).ptDiagHom ≫ (teichCoord E J T).ptDiagHom =
      (teichCoord E J S).ptDiagHom ≫ (mRigCoord ℂ J (T := T) hUS).ptDiagHom := by
  ext s p
  refine Prod.ext (Prod.ext (funext fun k => ?_) rfl) rfl
  change mIota E _ s (if h : sEnum T k ∈ U then castM (Fqbar q) J (sEnum_idx h) (castM (Fqbar q) J _ (p.1.1 _))
      else mBase (Fqbar q) _ s) =
    (if h : sEnum T k ∈ U then castM ℂ J (sEnum_idx h) (castM ℂ J _ (mIota E _ s (p.1.1 _))) else mBase ℂ _ s)
  split_ifs with h
  · rw [mIota_castM, mIota_castM]
  · exact mIota_base E _ s

/-- **The Teichmüller map of the points of the actual rigid nerves is natural in every rigid map**
(raising/lowering along partial identities, every support including the empty one). -/
theorem teichRigPts_rig {S T U : Finset (Fin n)} (hUS : U ⊆ S) (hUT : U ⊆ T) :
    Functor.whiskerRight (rigCoord PZ (basepointFixed_SN ZB) J hUS hUT).diagHom
        (coyoneda.obj (op (TF (Fqbar q)))) ≫ teichRigPts E J T =
      teichRigPts E J S ≫
        Functor.whiskerRight (rigCoord PZ (basepointFixed_SN ZB) J hUS hUT).diagHom (coyoneda.obj (op (TF ℂ))) := by
  have hC := rigPtsIso_rig ℂ J hUS hUT
  have hC' : (rigPtsIso ℂ J S).inv ≫ Functor.whiskerRight (rigCoord PZ (basepointFixed_SN ZB) J hUS hUT).diagHom
      (coyoneda.obj (op (TF ℂ))) = (mRigCoord ℂ J (T := T) hUS).ptDiagHom ≫ (rigPtsIso ℂ J T).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hC, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  unfold teichRigPts
  rw [Category.assoc, Category.assoc, hC', ← Category.assoc _ (rigPtsIso (Fqbar q) J T).hom,
    rigPtsIso_rig]
  simp only [Category.assoc]
  rw [← Category.assoc (mRigCoord (Fqbar q) J (T := T) hUS).ptDiagHom, teichCoord_rig, Category.assoc]

end teich

end StableAdams.ArithmeticFractureSquare.PointNerve
