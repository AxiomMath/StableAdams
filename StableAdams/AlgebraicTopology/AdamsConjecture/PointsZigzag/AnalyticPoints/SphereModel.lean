module

public import Mathlib.Topology.Algebra.Group.Units
public import StableAdams.AlgebraicGeometry.GroupScheme.Normalizer.ComplexPoints
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.SectionReduction
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.AnalyticPoints
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.BaseChangePoints
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic sphere column is the topological sphere model

For the rank-`(m+1)` sphere coordinate `X_{m+1}` of the fixed `S`-normalizer cospan:

* `pX (m+1) s : X_{m+1}(ℂ)_s ≃ MX ℂ (m+1) s` inverts `powTopHomeo` (`pX_sphXHomeo_symm`, `pX_eq`);
* the model points `MXan m s` (= `MX ℂ (m+1) s`) with the topology transported along `pX` (`pXHomeo`) carry exactly
  the analytic topology of the sphere model on `ℂˣ` (`mxanHomeo`, `mxanHomeo_apply`);
* with the model operators (`sphTopS`) and the model action `mAct` of `N_{m+1}(ℂ) = (ℂˣ)^{m+1} ⋊ Σ_{m+1}`
  (`sphTopAct`, continuous by `continuous_mActAn`) they form a continuous simplicial action, and the analytic sphere
  column `topDiag (anXiAct fixedSN (m+1))` is isomorphic to its nerve space (`sphTopIso`);
* hence the sphere factor map in rank `m+1` reduces to the purely model-level map `sphModelMap` (Teichmüller map
  of the `F̄_q` model into the analytic model, then constant singular simplices): `sphFactorMap_succ`,
  `chainQI_sphFactorMap_succ`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.Bar
  StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.AlgebraicPermutativeCategories.GradedPermCat

noncomputable section

set_option maxHeartbeats 4000000

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable (m : ℕ) (s : SimplexCategoryᵒᵖ)

/-- The analytic sphere coordinates as the topological sphere model. -/
def sphXHomeo : fixedSN.XP (m + 1) s ≃ₜ Pow ℂˣ (m + 1) s.unop := (powTopHomeo s.unop m).symm

/-- **`pX` inverts the coordinate homeomorphism of the analytic sphere points.** -/
theorem pX_sphXHomeo_symm (v : Pow ℂˣ (m + 1) s.unop) : pX (m + 1) s ((sphXHomeo m s).symm v) = v := by
  apply (XPts ℂ (m + 1) s).injective
  rw [XPts_pX]
  apply Over.OverMorphism.ext
  rw [bcPtMap_left]
  exact bcPt_powTopHomeo m s.unop v

theorem pX_eq (z : fixedSN.XP (m + 1) s) : pX (m + 1) s z = sphXHomeo m s z := by
  conv_lhs => rw [← (sphXHomeo m s).symm_apply_apply z]
  exact pX_sphXHomeo_symm m s _

/-- The model points `MX ℂ (m+1)` of the sphere coordinate, to carry the analytic topology. -/
def MXan (s : SimplexCategoryᵒᵖ) : Type := MX ℂ (m + 1) s

/-- `pX` into the analytic model points. -/
def pXa (s : SimplexCategoryᵒᵖ) : fixedSN.XP (m + 1) s ≃ MXan m s := pX (m + 1) s

/-- The analytic topology on the model points, transported along `pX`. -/
instance instTopMXan (s : SimplexCategoryᵒᵖ) : TopologicalSpace (MXan m s) :=
  TopologicalSpace.coinduced (pXa m s) inferInstance

/-- `pX` as a homeomorphism onto the model points with the analytic topology. -/
def pXHomeo (s : SimplexCategoryᵒᵖ) : fixedSN.XP (m + 1) s ≃ₜ MXan m s where
  toEquiv := pXa m s
  continuous_toFun := continuous_coinduced_rng
  continuous_invFun := by
    refine continuous_coinduced_dom.2 ?_
    have : (pXa m s).invFun ∘ pXa m s = id := funext (pXa m s).left_inv
    rw [this]
    exact continuous_id

/-- The identity of the model points, into the topological sphere model `Pow ℂˣ_{an}`. -/
def mxanToPow (s : SimplexCategoryᵒᵖ) (v : MXan m s) : Pow ℂˣ (m + 1) s.unop := v

/-- **The transported topology is the analytic topology of the sphere model.** -/
def mxanHomeo (s : SimplexCategoryᵒᵖ) : MXan m s ≃ₜ Pow ℂˣ (m + 1) s.unop :=
  (pXHomeo m s).symm.trans (sphXHomeo m s)

theorem mxanHomeo_apply (s : SimplexCategoryᵒᵖ) (v : MXan m s) : mxanHomeo m s v = mxanToPow m s v := by
  change sphXHomeo m s ((pX (m + 1) s).symm v) = _
  rw [← pX_eq]
  exact (pX (m + 1) s).apply_symm_apply v

/-- The model simplicial operator on the analytic model points. -/
def mapAn {s t : SimplexCategoryᵒᵖ} (α : s ⟶ t) : MXan m s → MXan m t :=
  ((sphereModel (m + 1)).obj (unitsDisc ℂ)).map α

lemma mapAn_pXa {s t : SimplexCategoryᵒᵖ} (α : s ⟶ t) (z : fixedSN.XP (m + 1) s) :
    mapAn m α (pXa m s z) = pXa m t (opAn α z) := pX_map (m + 1) α z

lemma continuous_mapAn {s t : SimplexCategoryᵒᵖ} (α : s ⟶ t) : Continuous (mapAn m α) := by
  refine continuous_coinduced_dom.2 ?_
  have : mapAn m α ∘ pXa m s = pXa m t ∘ opAn α := funext fun z => mapAn_pXa m α z
  rw [this]
  exact continuous_coinduced_rng.comp (continuous_opAn' α)

/-- **The topological sphere model**: the model points `MX ℂ (m+1)` with the analytic topology and the model
simplicial operators. -/
def sphTopS : SimplexCategoryᵒᵖ ⥤ TopCat.{0} where
  obj s := TopCat.of (MXan m s)
  map α := TopCat.ofHom ⟨mapAn m α, continuous_mapAn m α⟩
  map_id s := ConcreteCategory.hom_ext _ _ fun v =>
    ConcreteCategory.congr_hom (((sphereModel (m + 1)).obj (unitsDisc ℂ)).map_id s) v
  map_comp α β := ConcreteCategory.hom_ext _ _ fun v =>
    ConcreteCategory.congr_hom (((sphereModel (m + 1)).obj (unitsDisc ℂ)).map_comp α β) v

/-- The model action on the analytic model points. -/
def mActAn (s : SimplexCategoryᵒᵖ) (v : MXan m s) (g : NC m) : MXan m s := mAct ℂ (m + 1) s v g

theorem pXa_symm_act (s : SimplexCategoryᵒᵖ) (v : MXan m s) (g : NC m) :
    (pXa m s).symm (mActAn m s v g) = actAn ((pXa m s).symm v) ((normCEquiv m).symm g) := by
  apply (pXa m s).injective
  rw [Equiv.apply_symm_apply]
  refine Eq.trans ?_ (pX_act (m + 1) s _ _).symm
  change mAct ℂ (m + 1) s v g = mAct ℂ (m + 1) s (pX (m + 1) s ((pX (m + 1) s).symm v)) (pG (m + 1) ((pG (m + 1)).symm g))
  exact congrArg₂ (mAct ℂ (m + 1) s) ((pX (m + 1) s).apply_symm_apply v).symm
    (MulEquiv.apply_symm_apply (pG (m + 1)) g).symm

theorem continuous_mActAn (s : SimplexCategoryᵒᵖ) :
    Continuous fun p : MXan m s × NC m => mActAn m s p.1 p.2 := by
  have h1 := continuous_actAn' (P := fixedSN) s (m + 1)
  have h2a := (pXHomeo m s).symm.continuous.comp (continuous_fst (X := MXan m s) (Y := NC m))
  have h2b := (continuous_normCEquiv_symm m).comp (continuous_snd (X := MXan m s) (Y := NC m))
  have h3 := (pXHomeo m s).continuous.comp (h1.comp (h2a.prodMk h2b))
  refine h3.congr fun p => ?_
  change pXa m s (actAn ((pXa m s).symm p.1) ((normCEquiv m).symm p.2)) = _
  rw [← pXa_symm_act, Equiv.apply_symm_apply]

/-- **The model action of `(ℂˣ)^{m+1} ⋊ Σ_{m+1}` on the topological sphere model.** -/
def sphTopAct : TopSimpAct (sphTopS m) (NC m) where
  D :=
    { act := fun s => mActData ℂ (m + 1) s
      equivariant := fun α v x => mAct_map ℂ (m + 1) α v x }
  cont s := continuous_mActAn m s

/-- **The analytic-to-model coordinate functor of the rank-`(m+1)` sphere column**, continuous. -/
noncomputable def θXtop : TopSimpCoord (anXiAct fixedSN (m + 1)) (sphTopAct m) where
  Ψ :=
    { Φ := fun s => CoordFunctor.ofEquivariant (pX (m + 1) s) (normCEquiv m).toMonoidHom
        (fun z g => pX_act (m + 1) s z g)
      F_natural := fun α z => pX_map (m + 1) α z
      L_natural := fun _ _ _ => rfl }
  contF s := (pXHomeo m s).continuous
  contL _ := (continuous_normCEquiv m).comp continuous_snd

/-- The inverse model-to-analytic coordinate functor. -/
noncomputable def θXtopInv : TopSimpCoord (sphTopAct m) (anXiAct fixedSN (m + 1)) where
  Ψ :=
    { Φ := fun s => CoordFunctor.ofEquivariant (pXa m s).symm (normCEquiv m).symm.toMonoidHom
        (fun v g => pXa_symm_act m s v g)
      F_natural := fun {s t} α v => by
        apply (pXa m t).injective
        refine (mapAn_pXa m α ((pXa m s).symm v)).symm.trans ?_
        refine (congrArg (mapAn m α) ((pXa m s).apply_symm_apply v)).trans ?_
        exact ((pXa m t).apply_symm_apply _).symm
      L_natural := fun _ _ _ => rfl }
  contF s := (pXHomeo m s).symm.continuous
  contL _ := (continuous_normCEquiv_symm m).comp continuous_snd

/-- **The analytic sphere column is isomorphic to the topological model column.** -/
noncomputable def sphTopIso : topDiag (anXiAct fixedSN (m + 1)) ≅ topDiag (sphTopAct m) where
  hom := (θXtop m).topDiagHom
  inv := (θXtopInv m).topDiagHom
  hom_inv_id := by
    refine NatTrans.ext (funext fun s => ConcreteCategory.hom_ext _ _ fun p => ?_)
    refine Prod.ext ((pX (m + 1) s).symm_apply_apply p.1) (funext fun k => ?_)
    exact (pG (m + 1)).symm_apply_apply _
  inv_hom_id := by
    refine NatTrans.ext (funext fun s => ConcreteCategory.hom_ext _ _ fun p => ?_)
    refine Prod.ext ((pX (m + 1) s).apply_symm_apply p.1) (funext fun k => ?_)
    exact (pG (m + 1)).apply_symm_apply _

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)

/-- The identity of the model points, from the discrete-topology model to the analytic one. -/
noncomputable def sphModelId : SimpCoord (sphData ℂ (m + 1)) (sphTopAct m).D where
  Φ _ :=
    { F := fun v => v
      L := fun _ g => g
      tgt := fun _ _ => rfl
      one := fun _ => rfl
      mul := fun _ _ _ => rfl }
  F_natural _ _ := rfl
  L_natural _ _ _ := rfl

/-- **The model sphere factor map**: the Teichmüller map of the `F̄_q` model into the analytic topological model,
then constant singular simplices. -/
noncomputable def sphModelMap : ptDiag (sphData (Fqbar q) (m + 1)) ⟶ diagSing (topDiag (sphTopAct m)) :=
  (sphDataTeich E (m + 1)).ptDiagHom ≫ (sphModelId m).ptDiagHom ≫ csA (sphTopAct m)

lemma θXtop_ptDiagHom : (θXtop m).Ψ.ptDiagHom = (θX (m + 1)).ptDiagHom ≫ (sphModelId m).ptDiagHom := by
  refine NatTrans.ext (funext fun r => ConcreteCategory.hom_ext _ _ fun p => ?_)
  rfl

lemma csA_topDiagHom {A : TopSimpAct (anXiS fixedSN (m + 1)) (fixedSN.GP (m + 1))} {A' : TopSimpAct (sphTopS m) (NC m)}
    (Ψ : TopSimpCoord A A') : csA A ≫ diagSingMap Ψ.topDiagHom = Ψ.Ψ.ptDiagHom ≫ csA A' := rfl

theorem sphFactorMap_succ :
    sphFactorMap E (m + 1) ≫ diagSingMap (sphTopIso m).hom = sphModelMap m E := by
  rw [sphFactorMap, Category.assoc, Category.assoc]
  change _ ≫ _ ≫ csA _ ≫ diagSingMap (θXtop m).topDiagHom = _
  rw [csA_topDiagHom, θXtop_ptDiagHom, Category.assoc, IsIso.inv_hom_id_assoc]
  rfl

/-- **The rank-`(m+1)` sphere factor reduces to the model sphere factor map.** -/
theorem chainQI_sphFactorMap_succ (R : Type) [CommRing R] (h : ChainQI R (sphModelMap m E)) :
    ChainQI R (sphFactorMap E (m + 1)) := by
  have e : sphFactorMap E (m + 1) = sphModelMap m E ≫ diagSingMap (sphTopIso m).inv := by
    rw [← sphFactorMap_succ, Category.assoc, ← Functor.map_comp, ← Functor.whiskerRight_comp,
      Iso.hom_inv_id, Functor.whiskerRight_id', bisimplicialDiag.map_id, Category.comp_id]
  rw [e]
  exact chainQI_comp R h (chainQI_of_isIso R _)

end StableAdams.ArithmeticFractureSquare.PointNerve
