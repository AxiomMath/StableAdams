module

public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Coordinates
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CompactlyGenerated.ActionNerve
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CompactlyGenerated.SingularNerve
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.SimplicialHomotopy
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Singleton projections of the forward and inverse-pair May categories

For continuous fixed-smash action data `P` (no separation, HEP, cofibration or inversion hypothesis),
a finite linearly ordered pointed set `A` and a grade `I`:

* `singK P I`: the singleton action category `V_I ⋊ M^I`, `V_I = ∏_{t ≠ 0} V_{I t}` (k-ified), with the
  product action `(v g)_t = v_t g_t` and multiplied labels;
* **generic**: `weak_of_retraction` — continuous internal functors `p : C → D`, `j : D → C` with
  `j ∘ p = 1` and a continuous natural transformation `1 ⇒ p ∘ j` give mutually inverse
  Kan–Quillen weak equivalences `B_sing p`, `B_sing j` (`simplicial_homotopy_equivalence_weak`);
* the inverse-pair coordinate model `coordK P I = (V_I × H_I^±) ⋊ (M^I × H_I^±)`: the projection
  `coordProj`, the section `coordSec` (`h = 1`), `coordSec ≫ coordProj = 1`, and the transformation
  `coordGamma : (v, h) → (v, 1)` with labels `(1, h⁻¹)` (continuous because `H_I^±` carries the
  inverse-pair topology);
* the **forward** model `fwdK P I`: the singleton projection `fwdProj` (singleton points and
  singleton labels), the ordered-tensor section `fwdSec` (`vcoord_fwdSec`, `toSp_fwdSec`: its
  singleton points are the given ones, its higher coordinates are trivial),
  `fwdSec ≫ fwdProj = 1` (`fwdSec_fwdProj`), and the forward comparison transformation
  `fwdGamma : 1 ⇒ fwdProj ≫ fwdSec`, whose component labels are the labels `L_T` of the iterated
  forward comparisons `γ_T` (`compLabel_gammaFwd`). Its continuity uses only the forward labels
  (`continuous_LabT`); no inversion is used on the forward topology;
* `isWeak_fwdProj`: `fwdProj` and `fwdSec` are Kan–Quillen weak equivalences after the singular
  nerve; likewise for the enriched model `enrProj = W ≫ fwdProj` and its section `enrSec`
  (`isWeak_enrProj`), and hence for the forgetful functor `W` (`isWeak_W`).
-/

open CategoryTheory Topology

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.MayGamma

universe u

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.SimpWeak

/-! ### Generic: retractions with a continuous transformation -/

section Generic

variable {C D : KArrowCat.{u}}

lemma functor_ext {Φ Ψ : KArrowFunctor C D} (h₁ : Φ.obMap = Ψ.obMap) (h₂ : Φ.morMap = Ψ.morMap) : Φ = Ψ := by
  cases Φ; cases Ψ; subst h₁ h₂; rfl

/-- **Retractions with a continuous transformation are weak after the singular nerve.** -/
theorem weak_of_retraction (p : KArrowFunctor C D) (j : KArrowFunctor D C)
    (hjp : j.comp p = KArrowFunctor.id D) (γ : KArrowFunctor.ContNatTrans (KArrowFunctor.id C) (p.comp j)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence p.singNerveMap ∧ StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence j.singNerveMap := by
  have h1 : j.singNerveMap ≫ p.singNerveMap = 𝟙 _ := by
    rw [← KArrowFunctor.singNerveMap_comp, hjp, KArrowFunctor.singNerveMap_id]
  have H := γ.singHomotopy
  rw [KArrowFunctor.singNerveMap_id, KArrowFunctor.singNerveMap_comp] at H
  refine simplicial_homotopy_equivalence_weak p.singNerveMap j.singNerveMap ?_ ?_
  · exact Relation.EqvGen.symm _ _ (SimpHomotopic.of_homotopy H)
  · rw [h1]; exact Relation.EqvGen.refl _

end Generic

variable {P : FixedSmashData.{u}} {A : Type} [DecidableEq A] [LinearOrder A] {a₀ : A} {I : NatGrade A a₀}

/-! ### The singleton action category -/

variable (P I) in
/-- `V_I = ∏_{t ≠ 0} V_{I t}`. -/
abbrev VI : Type u := ∀ t : {t : A // t ≠ a₀}, P.V (I t)

variable (P I) in
/-- The k-ified singleton object space. -/
abbrev SOb : Type u := KSpace (VI P I)

lemma continuous_sob_apply (t : {t : A // t ≠ a₀}) : Continuous fun v : SOb P I => (show VI P I from v) t :=
  (continuous_apply t).comp continuous_kspace_val

lemma continuous_to_sob {X : Type u} [TopologicalSpace X] [UCompactlyGeneratedSpace.{u} X] {g : X → VI P I}
    (hg : ∀ t, Continuous fun x => g x t) : Continuous fun x => (show SOb P I from g x) :=
  (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff X (VI P I) _).1 (continuous_pi hg)

variable (P I) in
/-- **The singleton action** `(v g)_t = v_t g_t` of `M^I` on `V_I`. -/
def singAction : KRightAction (SOb P I) (MI P I) where
  act v g := show VI P I from actV (show VI P I from v) (show ∀ t : {t : A // t ≠ a₀}, P.M (I t) from g)
  act_one v := funext fun t => P.act_one _ _
  act_mul v g h := funext fun t => P.act_mul _ _ _ _
  continuous_mul := kContinuous_mul_kpi fun t => P.continuous_mul _
  continuous_act := by
    refine continuous_to_sob fun t => ?_
    exact continuous_act_fam _ ((continuous_sob_apply t).comp (continuous_fst.comp continuous_kspace_val))
      ((continuous_kpi_apply t).comp (continuous_snd.comp continuous_kspace_val))

variable (P I) in
/-- **The singleton action category `V_I ⋊ M^I`.** -/
abbrev singK : KArrowCat.{u} := (singAction P I).actionCat

/-! ### The inverse-pair coordinate model -/

/-- The projection on coordinate arrows. -/
def cprojMor (x : MorSp P I) : (singK P I).Mor :=
  show SOb P I × MI P I from ((show SOb P I from (show ObCoordT P I × LabCoordT P I from x).1.1),
    (show MI P I from (show ObCoordT P I × LabCoordT P I from x).2.1))

lemma continuous_cprojMor : Continuous (cprojMor (P := P) (I := I)) := by
  have hx : Continuous fun x : MorSp P I => (show ObCoordT P I × LabCoordT P I from x) := continuous_kspace_val
  refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (MorSp P I) (SOb P I × MI P I) _).1 ?_
  refine (continuous_to_sob fun t => (continuous_apply t).comp (continuous_fst.comp (continuous_fst.comp hx))).prodMk ?_
  exact continuous_toKPi _ fun t => (continuous_apply t).comp (continuous_fst.comp (continuous_snd.comp hx))

variable (P I) in
/-- **The singleton projection of the coordinate model** `(v, h) ↦ v`, `((v, h), (g, k)) ↦ (v, g)`. -/
def coordProj : KArrowFunctor (coordK P I) (singK P I) where
  obMap c := show SOb P I from (show ObCoordT P I from c).1
  morMap := cprojMor
  continuous_obMap := continuous_to_sob (X := ObSp P I) fun t => continuous_c1 t
  continuous_morMap := continuous_cprojMor
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

variable (P I) in
/-- **The section** `v ↦ (v, 1)`, `(v, g) ↦ ((v, 1), (g, 1))`. -/
def coordSec : KArrowFunctor (singK P I) (coordK P I) where
  obMap v := show ObSp P I from ((show VI P I from v), fun _ => 1)
  morMap y := show MorSp P I from (((show VI P I from (show SOb P I × MI P I from y).1), fun _ => 1),
    ((show ∀ t : {t : A // t ≠ a₀}, P.M (I t) from (show SOb P I × MI P I from y).2), fun _ => 1))
  continuous_obMap := by
    refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (SOb P I) (ObCoordT P I) _).1 ?_
    exact (continuous_pi fun t => continuous_sob_apply t).prodMk continuous_const
  continuous_morMap := by
    have hy : Continuous fun y : KSpace (SOb P I × MI P I) => (show SOb P I × MI P I from y) := continuous_kspace_val
    refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (SOb P I × MI P I)) (ObCoordT P I × LabCoordT P I) _).1 ?_
    refine Continuous.prodMk ((continuous_pi fun t => (continuous_sob_apply t).comp (continuous_fst.comp hy)).prodMk
      continuous_const) ((continuous_pi fun t => (continuous_kpi_apply t).comp (continuous_snd.comp hy)).prodMk
        continuous_const)
  src_morMap _ := rfl
  tgt_morMap y := by
    change ((_, fun T => (1 : UnitsP _) * 1) : ObCoordT P I) = (_, fun _ => 1)
    exact Prod.ext rfl (funext fun T => mul_one _)
  morMap_ident _ := rfl
  morMap_comp x y h := by
    change (show MorSp P I from (_, (_, fun _ => 1))) = (show MorSp P I from (_, (_, fun T => (1 : UnitsP _) * 1)))
    exact congrArg (fun k => (show MorSp P I from (((show VI P I from (show SOb P I × MI P I from x).1), fun _ => 1),
      ((fun t => (show ∀ t : {t : A // t ≠ a₀}, P.M (I t) from (show SOb P I × MI P I from x).2) t *
        (show ∀ t : {t : A // t ≠ a₀}, P.M (I t) from (show SOb P I × MI P I from y).2) t), k))))
      (funext fun T => (mul_one (1 : UnitsP (P.M (mu I T.1)))).symm)

variable (P I) in
/-- **The contracting transformation of the coordinate model**: `(v, h) → (v, 1)` with labels
`(1, h⁻¹)`. -/
def coordGamma : KArrowFunctor.ContNatTrans (KArrowFunctor.id (coordK P I)) ((coordProj P I).comp (coordSec P I)) where
  app c := show MorSp P I from ((show ObCoordT P I from c), ((fun _ => 1), fun T => ((show ObCoordT P I from c).2 T)⁻¹))
  continuous_app := by
    refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (ObSp P I) (ObCoordT P I × LabCoordT P I) _).1 ?_
    refine (continuous_kspace_val (Y := ObCoordT P I)).prodMk (continuous_const.prodMk (continuous_pi fun T => ?_))
    exact (continuous_inv_unitsP (M := P.M (mu I T.1))).comp (continuous_c2 T)
  src_app _ := rfl
  tgt_app c := by
    change ((actV _ fun _ => 1, fun T => (show ObCoordT P I from c).2 T * ((show ObCoordT P I from c).2 T)⁻¹) :
      ObCoordT P I) = ((show ObCoordT P I from c).1, fun _ => 1)
    exact Prod.ext (funext fun t => P.act_one _ _) (funext fun T => mul_inv_cancel _)
  naturality x := by
    show @Eq (ObCoordT P I × LabCoordT P I) _ _
    refine Prod.ext rfl (Prod.ext (funext fun t => ?_) (funext fun T => ?_))
    · show (show ObCoordT P I × LabCoordT P I from x).2.1 t * 1 = 1 * (show ObCoordT P I × LabCoordT P I from x).2.1 t
      rw [mul_one, one_mul]
    · show (show ObCoordT P I × LabCoordT P I from x).2.2 T *
        ((show ObCoordT P I × LabCoordT P I from x).1.2 T * (show ObCoordT P I × LabCoordT P I from x).2.2 T)⁻¹ =
          ((show ObCoordT P I × LabCoordT P I from x).1.2 T)⁻¹ * 1
      group

/-! ### The forward model -/

lemma continuous_vcoord (t : {t : A // t ≠ a₀}) : Continuous fun a : FwdOb P I => vcoord a t :=
  ((continuous_castV (mu_single' (I := I) t)).comp ((continuous_apply (single t)).comp
    (continuous_fst.comp continuous_fwdRec))).congr fun a => (vcoord_eq_fwdRec a t).symm

lemma singleLabel_eq (f : FwdMor P I) (t : {t : A // t ≠ a₀}) :
    (outCoord f).1 t = mcast (mu_single' (I := I) t) (f.compLabel (single t)) :=
  labelAt_mcast _ (f.comp_grade (single t)) (mu_single' t) _

lemma continuous_singleLabel (t : {t : A // t ≠ a₀}) : Continuous fun f : FwdMor P I => (outCoord f).1 t :=
  ((continuous_mcast _).comp (continuous_compLabel (single t))).congr fun f => (singleLabel_eq f t).symm

/-- The singleton projection on total arrows: source singleton points and singleton labels. -/
def fprojMor (f : FwdMor P I) : (singK P I).Mor :=
  show SOb P I × MI P I from ((show SOb P I from vcoord f.srcOb), (show MI P I from (outCoord f).1))

variable (P I) in
/-- **The singleton projection of the forward model** `a ↦ (a_{0,t})_t`, `α ↦ (src, (α_{0,t})_t)`. -/
def fwdProj : KArrowFunctor (fwdK P I) (singK P I) where
  obMap a := show SOb P I from vcoord a
  morMap := fprojMor
  continuous_obMap := continuous_to_sob (X := FwdOb P I) fun t => continuous_vcoord t
  continuous_morMap := by
    refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (FwdMor P I) (SOb P I × MI P I) _).1 ?_
    exact ((continuous_to_sob fun t => continuous_vcoord t).comp continuous_srcOb).prodMk
      (continuous_toKPi _ fun t => continuous_singleLabel t)
  src_morMap _ := rfl
  tgt_morMap f := funext fun t => (vcoord_tgt f t).symm
  morMap_ident a := congrArg (fun z : LabCoord P I => (show SOb P I × MI P I from ((show SOb P I from vcoord a),
    (show MI P I from z.1)))) (outCoord_ident a)
  morMap_comp f g h := congrArg (fun z : LabCoord P I => (show SOb P I × MI P I from ((show SOb P I from vcoord f.srcOb),
    (show MI P I from z.1)))) (outCoord_comp f g h)

variable (P I) in
/-- **The ordered-tensor section of the forward model** (through the coordinate model). -/
def fwdSec : KArrowFunctor (singK P I) (fwdK P I) :=
  (coordSec P I).comp ((coordInvFunctor P I).comp (WFunctor P I))

variable (P I) in
/-- The singleton projection of the inverse-pair model. -/
def enrProj : KArrowFunctor (enrK P I) (singK P I) := (WFunctor P I).comp (fwdProj P I)

lemma fwdProj_coordInv_ob (c : ObSp P I) :
    (fwdProj P I).obMap (W (fromSp c)) = (coordProj P I).obMap c := by
  change vcoord (show FwdOb P I from fromSp c) = (show ObCoordT P I from c).1
  exact vcoord_symm _

lemma fwdProj_coordInv_mor (x : MorSp P I) :
    (fwdProj P I).morMap (WMor (fromMorSp x)) = (coordProj P I).morMap x := by
  have h := toMorSp_fromMorSp x
  have e := congrArg (coordProj P I).morMap h
  exact e

theorem fwdSec_fwdProj : (fwdSec P I).comp (fwdProj P I) = KArrowFunctor.id _ := by
  refine functor_ext (funext fun v => ?_) (funext fun y => ?_)
  · exact (fwdProj_coordInv_ob _).trans rfl
  · exact (fwdProj_coordInv_mor _).trans rfl

/-- The forward section in coordinates: singleton points `v`, higher coordinates `1`. -/
lemma toSp_fwdSec (v : SOb P I) :
    toSp (show EnrOb P I from (fwdSec P I).obMap v) = (coordSec P I).obMap v := toSp_fromSp _

lemma vcoord_fwdSec (v : SOb P I) : vcoord ((fwdSec P I).obMap v) = (show VI P I from v) :=
  vcoord_symm _

/-- The component `γ_a : a → J P a` of the forward comparison transformation. -/
def gammaFwd (a : FwdOb P I) : FwdMor P I :=
  WMor (fromMorSp ((coordGamma P I).app (toSp (show EnrOb P I from a))))

lemma srcOb_gammaFwd (a : FwdOb P I) : (gammaFwd a).srcOb = a := by
  change W (enrSrc (fromMorSp _)) = a
  exact (congrArg W (enrSrc_fromMorSp _)).trans (fromSp_toSp (show EnrOb P I from a))

lemma tgtOb_gammaFwd (a : FwdOb P I) : (gammaFwd a).tgtOb = (fwdSec P I).obMap ((fwdProj P I).obMap a) := by
  change W (enrTgt (fromMorSp _)) = W (fromSp _)
  exact (congrArg W (enrTgt_fromMorSp _)).trans
    (congrArg (fun c => W (fromSp c)) ((coordGamma P I).tgt_app (toSp (show EnrOb P I from a))))

lemma HF_one (c : ObCoordT P I) (S : RigidSubset A a₀) (hc : ∀ T, c.2 T = 1) : HF c S = 1 := by
  unfold HF; split_ifs with h
  · rw [hc]; rfl
  · rfl

lemma Gt_one : ∀ l : List {t : A // t ≠ a₀}, Gt (P := P) (I := I) (fun _ => 1) l = 1
  | [] => rfl
  | s :: l => by rw [Gt, Gt_one l]; exact P.tM_one _ _

/-- **The component labels of `γ_a` are the forward comparison labels `L_T` of `γ_T`.** -/
theorem compLabel_gammaFwd (a : FwdOb P I) (T : RigidSubset A a₀) : (gammaFwd a).compLabel T = LabT a T := by
  refine (compLabel_fromMorSp _ T).trans ?_
  rw [LabT_eq_LF]
  change LF _ T * (mcast _ (Gt (fun _ => 1) (ordList T)) * HF (actSp _ _) T) = _
  rw [Gt_one, mcast_one, one_mul, HF_one _ _ (fun T' => mul_inv_cancel _), mul_one]
  rfl

theorem continuous_gammaFwd : Continuous (gammaFwd (P := P) (I := I)) := by
  refine continuous_to_fwdMor ?_
  have e : (fun a : FwdOb P I => arrRec (gammaFwd a)) =
      fun a => (a, (fwdSec P I).obMap ((fwdProj P I).obMap a), fun T => LabT a T) :=
    funext fun a => Prod.ext (srcOb_gammaFwd a) (Prod.ext (tgtOb_gammaFwd a) (funext fun T => compLabel_gammaFwd a T))
  rw [e]
  exact continuous_id.prodMk ((((fwdSec P I).continuous_obMap.comp (fwdProj P I).continuous_obMap)).prodMk
    (continuous_pi fun T => continuous_LabT T))

lemma LF_one (c : ObCoordT P I) (S : RigidSubset A a₀) (hc : ∀ T, c.2 T = 1) : LF c S = 1 := by
  unfold LF; split_ifs with h
  · rw [hc]; rfl
  · rfl

/-- **The component labels of the section are the ordered tensors of the singleton labels.** -/
theorem compLabel_fwdSec (y : (singK P I).Mor) (T : RigidSubset A a₀) :
    ((fwdSec P I).morMap y).compLabel T =
      mcast (mu_ordList T).symm (Gt (show ∀ t : {t : A // t ≠ a₀}, P.M (I t) from (show SOb P I × MI P I from y).2)
        (ordList T)) := by
  refine (compLabel_fromMorSp _ T).trans ?_
  rw [LF_one _ _ (fun _ => rfl), one_mul, HF_one _ _ (fun _ => mul_one _), mul_one]
  rfl

lemma fwdMor_ext {f g : FwdMor P I} (h : arrRec f = arrRec g) : f = g := by
  have h1 : f.srcOb = g.srcOb := congrArg Prod.fst h
  have h3 : f.compLabel = g.compLabel := congrArg (fun r => r.2.2) h
  apply (morCoordEquiv P I).injective
  refine Prod.ext (congrArg (obCoordEquiv P I) h1) (Prod.ext (funext fun t => ?_) (funext fun T => ?_))
  · change (outCoord f).1 t = (outCoord g).1 t
    rw [singleLabel_eq, singleLabel_eq, h3]
  · have h2 : f.tgtOb = g.tgtOb := congrArg (fun r => r.2.1) h
    change (hcoord f.srcOb T)⁻¹ * hcoord f.tgtOb T = (hcoord g.srcOb T)⁻¹ * hcoord g.tgtOb T
    rw [h1, h2]

/-- **Naturality of the forward comparison labels**: `α_T L'_T = L_T (⊗_{t ∈ T} g_t)`. -/
theorem natural_labels (f : FwdMor P I) (T : RigidSubset A a₀) :
    f.compLabel T * (gammaFwd f.tgtOb).compLabel T =
      (gammaFwd f.srcOb).compLabel T * ((fwdSec P I).morMap ((fwdProj P I).morMap f)).compLabel T := by
  rw [compLabel_gammaFwd, compLabel_gammaFwd, compLabel_fwdSec, compLabel_eq f T, mul_assoc, mul_assoc,
    (LabT_mul_InvLabT _ T).2, mul_one]
  rfl

variable (P I) in
/-- **The forward comparison transformation** `γ : 1 ⇒ J P` on the forward model, with component labels
the forward comparison labels; continuous in the forward topology. -/
def fwdGamma : KArrowFunctor.ContNatTrans (KArrowFunctor.id (fwdK P I)) ((fwdProj P I).comp (fwdSec P I)) where
  app := gammaFwd
  continuous_app := continuous_gammaFwd
  src_app := srcOb_gammaFwd
  tgt_app := tgtOb_gammaFwd
  naturality f := by
    apply fwdMor_ext
    refine Prod.ext (srcOb_gammaFwd (show FwdMor P I from f).srcOb).symm (Prod.ext ?_ (funext fun T => ?_))
    · exact (tgtOb_gammaFwd _).trans (((fwdSec P I).tgt_morMap _).trans
        (congrArg (fwdSec P I).obMap ((fwdProj P I).tgt_morMap f))).symm
    · exact (compLabel_comp _ _ _ T).trans ((natural_labels f T).trans (compLabel_comp _ _ _ T).symm)

theorem isWeak_fwdProj :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (fwdProj P I).singNerveMap ∧ StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (fwdSec P I).singNerveMap :=
  weak_of_retraction _ _ fwdSec_fwdProj (fwdGamma P I)

/-! ### The inverse-pair model and the forgetful comparison -/

variable (P I) in
/-- The section of the inverse-pair model (through the coordinate model). -/
def enrSec : KArrowFunctor (singK P I) (enrK P I) := (coordSec P I).comp (coordInvFunctor P I)

theorem enrSec_enrProj : (enrSec P I).comp (enrProj P I) = KArrowFunctor.id _ := fwdSec_fwdProj

lemma continuous_gammaEnr : Continuous fun a : EnrOb P I => fromMorSp ((coordGamma P I).app (toSp a)) :=
  continuous_fromMorSp.comp ((coordGamma P I).continuous_app.comp continuous_toSp)

variable (P I) in
/-- **The comparison transformation on the inverse-pair model**: the same records and labels as on the forward
model, continuous in the inverse-pair topology. -/
def enrGamma : KArrowFunctor.ContNatTrans (KArrowFunctor.id (enrK P I)) ((enrProj P I).comp (enrSec P I)) where
  app a := fromMorSp ((coordGamma P I).app (toSp a))
  continuous_app := continuous_gammaEnr
  src_app a := srcOb_gammaFwd (show FwdOb P I from a)
  tgt_app a := tgtOb_gammaFwd (show FwdOb P I from a)
  naturality f := (fwdGamma P I).naturality (show FwdMor P I from f)

theorem isWeak_enrProj :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (enrProj P I).singNerveMap ∧
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (enrSec P I).singNerveMap :=
  weak_of_retraction _ _ enrSec_enrProj (enrGamma P I)

/-- **The forgetful functor `W : 𝓜_I^±(A) → 𝓜_I(A)` is a weak equivalence after the singular nerve**, by two
out of three from `P_forward ∘ W = P_±`; no inversion on the forward topology is used. -/
theorem isWeak_W : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (WFunctor P I).singNerveMap := by
  have h : (WFunctor P I).singNerveMap ≫ (fwdProj P I).singNerveMap = (enrProj P I).singNerveMap :=
    (KArrowFunctor.singNerveMap_comp _ _).symm
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left isWeak_fwdProj.1 (h ▸ isWeak_enrProj.1)

/-- The strict projection square `P_forward ∘ W = P_±`. -/
theorem fwdProj_W : (WFunctor P I).comp (fwdProj P I) = enrProj P I := rfl

end StableAdams.ConnectiveComplexKTheory.MayGamma
