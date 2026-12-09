module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.RowsNerveOperators
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalIteratedRealization
public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.PrefixProduct
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.RigidSection
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized rows of `rigN` as the internal nerve of the realized rigid action

* `rigBis P I R : (s, r) ↦ Pt(O_{I,R}(s) ⊗ K_I^r)`, the bisimplicial space of points of the
  bisimplicial action nerve. Its rows are, by definition, `anSO (rigRow P I R r)`, and
  its diagonal is `anSO (rigN P I R)` (`diagIso`).
* `levelwiseCG_rigBis`: every level is compactly generated. The insertion has the retraction as
  a continuous left inverse, so it is a closed embedding into the locally compact Hausdorff space
  `(KH × ∏ₖ X^{i_k}(s)) × K_I(ℂ)^r`.
* `ofLevel_rigidRowLevel`: the coordinates `ofLevel` of `rigidRowLevel z` are the realized
  rigid row coordinates, with labels sent through `ptLabHomeo`.
* `rigidRowLevel_nerveMap`: the identification commutes with every simplicial operator. This
  uses the prefix operator contract, `rigidRowReal_nerveMap` and transport along
  `ptLabMulEquiv`.
* `rowNatIso`: an isomorphism of simplicial spaces from `r ↦ Qk(anSO(rigRow R r))` (the iterated
  realization's simplicial space of `rigBis`) to the internal nerve of `realActS`.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.SectionedFibrationClassification
  StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.ConnectiveComplexKTheory.Graded Opposite

namespace StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay

variable {P : GradedPermCat (Over SpecC)} (B : BlockPres P) (hG : GroupConds P) {n : ℕ} (I : Fin n → ℕ)
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]
  (hpb : P.BasepointFixed) (R : Finset (Fin n))

variable (P) in
/-- **The bisimplicial space of `rigN`**: `(s, r) ↦ Pt(O_{I,R}(s) ⊗ K_I^r)`. -/
abbrev rigBis : TopReal.BiSpace := actionBisimplicial (actSimp P I R) ⋙ (Functor.whiskeringRight _ _ _).obj ptFunctor

/-- Its rows are the rigid rows. -/
theorem rigBis_flip_obj (r : ℕ) : (rigBis P I R).flip.obj (op (SimplexCategory.mk r)) = anSO (rigRow P I R r) := rfl

/-- **Its diagonal is the analytic rigid diagonal nerve** `anSO (rigN P I R)`. -/
def diagIso : StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag.obj (rigBis P I R) ≅ anSO (rigN P I R) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {s s'} α => by
    erw [Category.comp_id]

theorem lc_t2_rowLevel (r : ℕ) (s : SimplexCategoryᵒᵖ) :
    LocallyCompactSpace (ptFunctor.obj ((rowSimp P I r).obj s)) ∧ T2Space (ptFunctor.obj ((rowSimp P I r).obj s)) := by
  let e := (levelPtHomeo (P.OIS I s Finset.univ) (P.KI I) r).trans ((oiPtHomeo I s).prodCongr (Homeomorph.refl (Fin r → Pt (P.KI I).hom)))
  exact ⟨e.isOpenEmbedding.locallyCompactSpace, e.isEmbedding.t2Space⟩

/-- The insertion of a rigid row level, as a closed embedding. -/
theorem isClosedEmbedding_insRow (r : ℕ) (s : SimplexCategoryᵒᵖ) :
    IsClosedEmbedding (ptFunctor.map ((insRow P I hpb R r).app s)) := by
  haveI := (lc_t2_rowLevel (P := P) I r s).2
  refine Function.LeftInverse.isClosedEmbedding (f := ptFunctor.map ((retrRow P I R r).app s)) (fun p => ?_)
    (ptFunctor.map _).hom.continuous (ptFunctor.map _).hom.continuous
  apply (levelPtHomeo _ _ r).injective
  refine (levelPt_retrRow I R r _).trans ?_
  rw [levelPt_insRow]
  refine Prod.ext ?_ rfl
  apply (ptE _).injective
  dsimp only
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc, ins_retr, Category.comp_id]
  rfl

include hpb in
/-- **Levelwise compact generation of `rigBis`.** -/
theorem levelwiseCG_rigBis : TopReal.LevelwiseCG (rigBis P I R) := by
  intro s r
  haveI := (lc_t2_rowLevel (P := P) I r.unop.len s).1
  haveI : LocallyCompactSpace (ptFunctor.obj ((rigRow P I R r.unop.len).obj s)) :=
    (isClosedEmbedding_insRow I hpb R r.unop.len s).locallyCompactSpace
  haveI := (lc_t2_rowLevel (P := P) I r.unop.len s).2
  haveI : T2Space (ptFunctor.obj ((rigRow P I R r.unop.len).obj s)) :=
    (isClosedEmbedding_insRow I hpb R r.unop.len s).isEmbedding.t2Space
  exact (isGeneratedBy_iff_uCompactlyGeneratedSpace _).1
    (isGeneratedBy_of_locallyCompact (ptFunctor.obj ((rigRow P I R r.unop.len).obj s)))

variable (hV : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))
  (hpt : PointedLabels (B.RR hG)) (hWY : IsWeakHausdorff (YP (B.RR hG) n (gradeOf I)))
  (hWM : IsWeakHausdorff (MP (B.RR hG) n (gradeOf I)))

theorem nerveLevelHomeo_apply (r : ℕ) (F : (realActS B hG I hV hpt (up R) hWY hWM).actionCat.Level r) :
    nerveLevelHomeo B hG I R r hV hpt hWY hWM F =
      (((realActS B hG I hV hpt (up R) hWY hWM).ofLevel F).1,
        fun k => (ptLabHomeo B hG I).symm (((realActS B hG I hV hpt (up R) hWY hWM).ofLevel F).2 k)) := rfl

/-- **Coordinates of the row identification**: `ofLevel (rigidRowLevel z) = (w.1, ℓ ∘ w.2)` for
`w = rigidRowReal z`. -/
theorem ofLevel_rigidRowLevel (r : ℕ) (z : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I R r))) :
    (realActS B hG I hV hpt (up R) hWY hWM).ofLevel (rigidRowLevel B hG I hpb R r hV hpt hWY hWM z) =
      ((rigidRowReal B hG I hpb R r z).1, fun k => ptLabHomeo B hG I ((rigidRowReal B hG I hpb R r z).2 k)) := by
  set F := rigidRowLevel B hG I hpb R r hV hpt hWY hWM z
  have hF : nerveLevelHomeo B hG I R r hV hpt hWY hWM F = rigidRowReal B hG I hpb R r z :=
    (nerveLevelHomeo B hG I R r hV hpt hWY hWM).apply_symm_apply _
  rw [nerveLevelHomeo_apply] at hF
  rw [← hF]
  exact Prod.ext rfl (funext fun k => ((ptLabHomeo B hG I).apply_symm_apply _).symm)

/-- The group structure of `G_J`, extending its monoid structure, with inverses from the label
bridge `ptLabMulEquiv : K_I(ℂ) ≃* G_J`. -/
def mjGroup : Group (MJ B hG I) :=
  { (inferInstance : Monoid (MJ B hG I)) with
    inv := fun m => ptLabHomeo B hG I ((ptLabHomeo B hG I).symm m)⁻¹
    inv_mul_cancel := fun m => by
      apply (ptLabMulEquiv B hG I).symm.injective
      rw [map_mul, map_one]
      change (ptLabHomeo B hG I).symm (ptLabHomeo B hG I _) * (ptLabHomeo B hG I).symm m = 1
      rw [Homeomorph.symm_apply_apply, inv_mul_cancel] }

attribute [local instance] mjGroup

/-- The underlying point and the `K_I(ℂ)` labels of a rigid nerve coordinate. -/
def undCoord {r : ℕ} (p : OIQS B hG I (up R) × (Fin r → MJ B hG I)) : OIQ P I × (Fin r → Pt (P.KI I).hom) :=
  ((show OIS0 B hG I (up R) from p.1).1, fun k => (ptLabHomeo B hG I).symm (p.2 k))

theorem undCoord_injective {r : ℕ} : Function.Injective (undCoord B hG I R (r := r)) := by
  intro p p' h
  refine Prod.ext ?_ (funext fun k => ?_)
  · exact Subtype.ext (congrArg Prod.fst h)
  · exact (ptLabHomeo B hG I).symm.injective (congrArg (fun q => q.2 k) h)

/-- **The rigid action and the realized nerve action correspond** under `undCoord`. -/
theorem undCoord_nerveOp {q r : ℕ} (α : SimplexCategory.mk q ⟶ SimplexCategory.mk r)
    (p : OIQS B hG I (up R) × (Fin r → MJ B hG I)) :
    undCoord B hG I R (nerveOp (TopReal.underlyingRightAction (realActS B hG I hV hpt (up R) hWY hWM)) α p) =
      nerveOp (realNerveAct B hG I hV) α (undCoord B hG I R p) := by
  have h := TopReal.nerveOp_equivariant (TopReal.underlyingRightAction (realActS B hG I hV hpt (up R) hWY hWM))
    (realNerveAct B hG I hV) (fun y => (show OIS0 B hG I (up R) from y).1)
    (ptLabMulEquiv B hG I).symm.toMonoidHom (fun y m => by
      change (show OIS0 B hG I (up R) from actS B hG I hpt (up R) y m).1 = _
      rw [actS_val, realNerveAct_act]
      congr 1
      exact ((ptLabHomeo B hG I).apply_symm_apply m).symm) α p
  exact h.symm

include hV in
/-- **The row identification commutes with every simplicial operator.** -/
theorem rigidRowLevel_nerveMap {q r : ℕ} (α : SimplexCategory.mk q ⟶ SimplexCategory.mk r)
    (z : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I R r))) :
    rigidRowLevel B hG I hpb R q hV hpt hWY hWM
        (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (rigRowMap P I R α) ptFunctor) z) =
      (realActS B hG I hV hpt (up R) hWY hWM).actionCat.levelMap α (rigidRowLevel B hG I hpb R r hV hpt hWY hWM z) := by
  have e1 : ∀ {m : ℕ} (w : OIQS B hG I (up R) × (Fin m → Pt (P.KI I).hom)),
      undCoord B hG I R (w.1, fun k => ptLabHomeo B hG I (w.2 k)) = ((show OIS0 B hG I (up R) from w.1).1, w.2) :=
    fun w => Prod.ext rfl (funext fun k => (ptLabHomeo B hG I).symm_apply_apply _)
  have key : (realActS B hG I hV hpt (up R) hWY hWM).ofLevel (rigidRowLevel B hG I hpb R q hV hpt hWY hWM
        (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (rigRowMap P I R α) ptFunctor) z)) =
      (realActS B hG I hV hpt (up R) hWY hWM).ofLevel
        ((realActS B hG I hV hpt (up R) hWY hWM).actionCat.levelMap α (rigidRowLevel B hG I hpb R r hV hpt hWY hWM z)) := by
    refine (ofLevel_rigidRowLevel B hG I hpb R hV hpt hWY hWM q _).trans ?_
    refine Eq.trans ?_ ((TopReal.prefixOperatorContract (realActS B hG I hV hpt (up R) hWY hWM) α _).trans
      (congrArg _ (ofLevel_rigidRowLevel B hG I hpb R hV hpt hWY hWM r z))).symm
    apply undCoord_injective B hG I R
    refine (e1 _).trans (Eq.trans ?_ (undCoord_nerveOp B hG I R hV hpt hWY hWM α _).symm)
    refine Eq.trans ?_ (congrArg (nerveOp (realNerveAct B hG I hV) α) (e1 _).symm)
    exact rigidRowReal_nerveMap B hG I hpb R hV α z
  have h := congrArg (realActS B hG I hV hpt (up R) hWY hWM).toLevel key
  rwa [ContRightAction.toLevel_ofLevel, ContRightAction.toLevel_ofLevel] at h

/-- **The row isomorphism of simplicial spaces**: the iterated realization's simplicial space
`r ↦ Qk(anSO(rigRow R r))` of `rigBis` is the internal nerve of `|O_I|_{up R} ⋊ G_J`. -/
def rowHomeo (r : SimplexCategoryᵒᵖ) :
    (TopReal.W (rigBis P I R)).obj r ≃ₜ (realActS B hG I hV hpt (up R) hWY hWM).actionCat.internalNerve.obj r :=
  rigidRowLevel B hG I hpb R r.unop.len hV hpt hWY hWM

theorem rowHomeo_natural {r r' : SimplexCategoryᵒᵖ} (θ : r ⟶ r') (z : (TopReal.W (rigBis P I R)).obj r) :
    rowHomeo B hG I hpb R hV hpt hWY hWM r' ((TopReal.W (rigBis P I R)).map θ z) =
      (realActS B hG I hV hpt (up R) hWY hWM).actionCat.internalNerve.map θ (rowHomeo B hG I hpb R hV hpt hWY hWM r z) :=
  rigidRowLevel_nerveMap B hG I hpb R hV hpt hWY hWM θ.unop z

def rowNatIso : TopReal.W (rigBis P I R) ≅ (realActS B hG I hV hpt (up R) hWY hWM).actionCat.internalNerve :=
  NatIso.ofComponents (fun r => TopCat.isoOfHomeo (rowHomeo B hG I hpb R hV hpt hWY hWM r))
    fun {r r'} θ => by
      ext z
      exact rowHomeo_natural B hG I hpb R hV hpt hWY hWM θ z

theorem rowNatIso_hom_app (r : ℕ) (z : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I R r))) :
    (rowNatIso B hG I hpb R hV hpt hWY hWM).hom.app (op (SimplexCategory.mk r)) z =
      rigidRowLevel B hG I hpb R r hV hpt hWY hWM z := rfl

end StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay
