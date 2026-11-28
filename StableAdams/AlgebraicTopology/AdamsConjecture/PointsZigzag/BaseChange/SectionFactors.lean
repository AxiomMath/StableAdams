module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.SectionCoordinates
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.SphereFactorSplitting
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `ℂ`-section bijection is a product of factor bijections
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 4000000

/-! ### Points along the base change `Spec ℂ → Spec ℤ` -/

section bcPt

variable {Y' : Over SpecC} {Y : Over ZB} (φ : (Over.map πZ).obj Y' ⟶ Y)

/-- An analytic point of `Y'` as a `ℂ`-point of `Y` along `φ`. -/
def bcPtMap (z : Pt Y'.hom) : TF ℂ ⟶ Y := uZ.hom ≫ (Over.map πZ).map (ptE _ z) ≫ φ

lemma bcPtMap_left (z : Pt Y'.hom) : (bcPtMap φ z).left = z.1 ≫ φ.left := by
  change 𝟙 _ ≫ z.1 ≫ φ.left = _
  rw [Category.id_comp]

variable {φ} (h : IsPullback φ.left Y'.hom Y.hom πZ)

/-- **Along a cartesian `φ`, analytic points of `Y'` are the `ℂ`-points of `Y`.** -/
def bcPtEquiv : Pt Y'.hom ≃ (TF ℂ ⟶ Y) where
  toFun := bcPtMap φ
  invFun w := ⟨h.lift w.left (𝟙 _) (by rw [Category.id_comp]; exact toZB_eq _ _), h.lift_snd _ _ _⟩
  left_inv z := by
    apply Subtype.ext
    apply h.hom_ext
    · rw [h.lift_fst, bcPtMap_left]
    · rw [h.lift_snd, z.2]
  right_inv w := by
    apply Over.OverMorphism.ext
    rw [bcPtMap_left]
    exact h.lift_fst _ _ _

lemma bcPtEquiv_apply (z : Pt Y'.hom) : bcPtEquiv h z = bcPtMap φ z := rfl

end bcPt

/-! ### The factor maps -/

section factors

/-- The base change of `ℂ`-sphere points. -/
abbrev βZ := bcSN πZ

/-- **Analytic points of the sphere coordinate `X_i(ℂ)` as model points.** -/
def pX (i : ℕ) (s : SimplexCategoryᵒᵖ) : fixedSN.XP i s ≃ MX ℂ i s :=
  (bcPtEquiv (bcSN_isPullback_X πZ i s)).trans (XPts ℂ i s).symm

lemma XPts_pX (i : ℕ) (s : SimplexCategoryᵒᵖ) (z : fixedSN.XP i s) :
    XPts ℂ i s (pX i s z) = bcPtMap (βZ.φX i s) z :=
  (XPts ℂ i s).apply_symm_apply _

lemma bcPtMap_mul (i : ℕ) (g h : fixedSN.GP i) :
    bcPtMap (βZ.φG i) (g * h) = bcPtMap (βZ.φG i) g * bcPtMap (βZ.φG i) h := by
  unfold bcPtMap
  rw [ptHomEquiv_mul, βZ.mul, MonObj.comp_mul]

/-- **Analytic points of the group `G_i(ℂ)` as model normalizer elements.** -/
def pG (i : ℕ) : fixedSN.GP i ≃* Normalizer i ℂˣ :=
  MulEquiv.trans
    { bcPtEquiv (bcSN_isPullback_G πZ i) with map_mul' := bcPtMap_mul i }
    (Gpts ℂ i).symm

lemma Gpts_pG (i : ℕ) (g : fixedSN.GP i) : Gpts ℂ i (pG i g) = bcPtMap (βZ.φG i) g :=
  (Gpts ℂ i).apply_symm_apply _

theorem pX_act (i : ℕ) (s : SimplexCategoryᵒᵖ) (z : fixedSN.XP i s) (g : fixedSN.GP i) :
    pX i s (actAn z g) = mAct ℂ i s (pX i s z) (pG i g) := by
  apply (XPts ℂ i s).injective
  rw [← XPts_act, XPts_pX, XPts_pX, Gpts_pG]
  unfold bcPtMap
  rw [actAn, ptE_symm_apply, βZ.act, comp_lift_assoc]

theorem pX_map (i : ℕ) {s t : SimplexCategoryᵒᵖ} (α : s ⟶ t) (z : fixedSN.XP i s) :
    ((sphereModel i).obj (unitsDisc ℂ)).map α (pX i s z) = pX i t (opAn α z) := by
  apply (XPts ℂ i t).injective
  rw [XPts_map, XPts_pX, XPts_pX]
  unfold bcPtMap
  rw [opAn, ptE_symm_apply, Functor.map_comp_assoc, βZ.φX_nat, Category.assoc, Category.assoc]

/-- **The per-coordinate analytic-to-model coordinate functor** of the sphere factor. -/
def θX (i : ℕ) : SimpCoord (anXiAct fixedSN i).D (sphData ℂ i) where
  Φ s := CoordFunctor.ofEquivariant (pX i s) (pG i).toMonoidHom (fun z g => pX_act i s z g)
  F_natural α z := pX_map i α z
  L_natural _ _ _ := rfl

instance isIso_θX (i : ℕ) : IsIso (θX i).ptDiagHom :=
  isIso_ptDiagHom_of_bijective _ (pG i) (pG i).bijective (fun s => (pX i s).bijective) (fun _ _ _ => rfl)

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- The analytic-to-model map of the complementary normalizer group. -/
def pComp : anCompGroup fixedSN J S ≃* compGroup ℂ J S := MulEquiv.piCongrRight fun t => pG (J t.1)

/-- **The analytic-to-model coordinate functor of the complementary bar construction.** -/
def θComp : SimpCoord (trivTopAct (anCompGroup fixedSN J S)).D (trivData (compGroup ℂ J S)) where
  Φ _ :=
    { F := fun x => x
      L := fun _ g => pComp J S g
      tgt := fun _ _ => rfl
      one := fun _ => map_one _
      mul := fun _ g h => map_mul _ g h }
  F_natural _ _ := rfl
  L_natural _ _ _ := rfl

instance isIso_θComp : IsIso (θComp J S).ptDiagHom :=
  isIso_ptDiagHom_of_bijective _ (pComp J S) (pComp J S).bijective
    (fun _ => Function.bijective_id) (fun _ _ _ => rfl)

/-- The analytic-to-model map of the comparison group `H_J`. -/
def pH : KHsn J ≃* HModel ℂ J := MulEquiv.piCongrRight fun _ => pG _

/-- **The analytic-to-model coordinate functor of the regular `H_J`-factor.** -/
def θH : SimpCoord (topRegAct (KHsn J)).D (hSimpData ℂ J) where
  Φ _ :=
    { F := fun c => pH J c
      L := fun _ g => pH J g
      tgt := fun c g => map_mul (pH J) (show KHsn J from c) g
      one := fun _ => map_one _
      mul := fun _ g h => map_mul _ g h }
  F_natural _ _ := rfl
  L_natural _ _ _ := rfl

instance isIso_θH : IsIso (θH J).ptDiagHom :=
  isIso_ptDiagHom_of_bijective _ (pH J) (pH J).bijective (fun _ => (pH J).bijective) (fun _ _ _ => rfl)

/-- The analytic-to-model map of `K_J`. -/
def pK : Pt (fixedSN.KI J).hom →* KModel ℂ J where
  toFun g := (fun t => pG _ ((kiPt J g).1 t), pH J (kiPt J g).2)
  map_one' := by
    rw [kiPt_one]
    exact Prod.ext (funext fun _ => map_one _) (map_one _)
  map_mul' g h := by
    rw [kiPt_mul]
    exact Prod.ext (funext fun _ => map_mul _ _ _) (map_mul _ _ _)

/-- The analytic-to-model map of `O_{J,S}`. -/
def pO (s : SimplexCategoryᵒᵖ) (y : Pt (fixedSN.OIS J s S).hom) : OModel ℂ J s S :=
  (fun k => pX _ s ((oisPtHomeo J S s y).1 k), pH J (oisPtHomeo J S s y).2)

theorem pO_act (s : SimplexCategoryᵒᵖ) (y : Pt (fixedSN.OIS J s S).hom) (g : Pt (fixedSN.KI J).hom) :
    pO J S s ((anActData J S s).act y g) = oAct ℂ J s S (pO J S s y) (pK J g) := by
  unfold pO
  rw [oisPtHomeo_act]
  refine Prod.ext (funext fun k => ?_) ?_
  · exact pX_act _ s _ _
  · exact map_mul (pH J) _ _

theorem pO_map {s t : SimplexCategoryᵒᵖ} (α : s ⟶ t) (y : Pt (fixedSN.OIS J s S).hom) :
    ((fun k => ((sphereModel _).obj (unitsDisc ℂ)).map α ((pO J S s y).1 k), (pO J S s y).2) :
      OModel ℂ J t S) = pO J S t ((anSO (OIsimp fixedSN J S)).map α y) := by
  have h := oisPtHomeo_natural J S α y
  unfold pO
  rw [h]
  exact Prod.ext (funext fun k => pX_map (J (sEnum S k)) α _) rfl

/-- **The analytic-to-model coordinate functor of the whole analytic action.** -/
def Θ : SimpCoord (anAct J S).D (oSimpData ℂ J S) where
  Φ s := CoordFunctor.ofEquivariant (pO J S s) (pK J) (fun y g => pO_act J S s y g)
  F_natural α y := pO_map J S α y
  L_natural _ _ _ := rfl

theorem OPts_pO (s : SimplexCategoryᵒᵖ) (y : Pt (fixedSN.OIS J s S).hom) :
    OPts ℂ J s S (pO J S s y) = uZ.hom ≫ (Over.map πZ).map (ptE _ y) ≫ OISbc βZ J s S := by
  refine PZ.OIS_ext J (fun k => ?_) ?_
  · rw [OPts_xc, Category.assoc, Category.assoc, OISbc_xc]
    change XPts ℂ _ s (pX _ s ((oisPtHomeo J S s y).1 k)) = _
    rw [XPts_pX, oisPtHomeo_fst]
    unfold bcPtMap
    rw [ptE_symm_apply, Functor.map_comp_assoc]
  · refine finProd_ext _ fun k => ?_
    rw [OPts_cc, finLift_π, Category.assoc, Category.assoc, Category.assoc, OISbc_cc_assoc, HIbc_finπ]
    change Gpts ℂ _ (pG _ ((oisPtHomeo J S s y).2 k)) = _
    rw [Gpts_pG, oisPtHomeo_snd]
    unfold bcPtMap
    rw [ptE_symm_apply]
    simp only [Functor.map_comp, Category.assoc]

theorem KPts_pK (g : Pt (fixedSN.KI J).hom) :
    KPts ℂ J (pK J g) = uZ.hom ≫ (Over.map πZ).map (ptE _ g) ≫ KIbc βZ J := by
  apply CartesianMonoidalCategory.hom_ext
  · refine finProd_ext _ fun t => ?_
    rw [Category.assoc, Category.assoc]
    change KPts ℂ J _ ≫ PZ.gc J t = (uZ.hom ≫ (Over.map πZ).map (ptE _ g) ≫ KIbc βZ J) ≫ PZ.gc J t
    rw [KPts_gc, Category.assoc, Category.assoc, KIbc_gc]
    change Gpts ℂ _ (pG _ ((kiPt J g).1 t)) = _
    rw [Gpts_pG, kiPt_fst]
    unfold bcPtMap
    rw [ptE_symm_apply, Functor.map_comp_assoc]
  · refine finProd_ext _ fun k => ?_
    rw [Category.assoc, Category.assoc]
    change KPts ℂ J _ ≫ PZ.hc J ≫ finπ _ k = (uZ.hom ≫ (Over.map πZ).map (ptE _ g) ≫ KIbc βZ J) ≫ PZ.hc J ≫ finπ _ k
    rw [← Category.assoc, KPts_hc, finLift_π, Category.assoc, Category.assoc, KIbc_hc_assoc, HIbc_finπ]
    change Gpts ℂ _ (pG _ ((kiPt J g).2 k)) = _
    rw [Gpts_pG, kiPt_snd]
    unfold bcPtMap
    rw [ptE_symm_apply]
    simp only [Functor.map_comp, Category.assoc]

/-- **The model coordinates of the base-change coordinate functor are the factor maps.** -/
theorem Θ_ptsCoord : (Θ J S).ptDiagHom ≫ (ptsCoordOIS ℂ J S).ptDiagHom = (bcAnCoord J S).ptDiagHom := by
  refine NatTrans.ext (funext fun s => ConcreteCategory.hom_ext _ _ fun p => ?_)
  exact (op_coordComp _ _ p).symm.trans (op_congr (fun y => OPts_pO J S s y) (fun _ g => KPts_pK J g) p)

end factors

end StableAdams.ArithmeticFractureSquare.PointNerve
