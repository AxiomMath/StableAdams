module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.SegalProjection.ComparisonZigzag
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLRigidRetraction
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.ContArrowCat.internalNerve TopCat.toSSet StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag StableAdams.SectionedFibrationClassification.ContArrowFunctor.nerveMap StableAdams.AlgebraicPermutativeCategories.realizedData

open CategoryTheory Opposite AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ConnectiveComplexKTheory StableAdams.PolarDeformationRetraction StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.GammaBar
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.RigidReedyU.GLTop

/-!
# The Segal projections outside the support

For `s ∉ S` and the Segal projection `d_s = FinPt.proj n s`, the realized `realFdS` lands in the empty support
(`dI_proj_out`), and the singleton projection `rigidProjGL` factors through the rigid inclusion
`E^∅_{(i_s)}(𝟏) ⟶ E^{𝟏}_{(i_s)}(𝟏)` (`inclOneF`):

* **`cmpDH_proj_out`**: `realFdS(d_s) ; cast ; cmpDHFun(d_s I, d_s S) ; cast ; incl = cmpDHFun ; d_s`, strictly, as
  continuous internal functors (both sphere coordinates are basepoints by rigidity, `sphD_ptR`; the labels are those of
  `cmpDH_proj`);
* **`cmpDH_proj_out_nerve`**, **`mayCmp_proj_out_sq`**: the same on singular nerves and as the rigid side of the
  projection zigzag (with `mayProjU`).

Together with the case `s ∈ S` (`cmpDH_proj`, `mayCmp_proj_sq`) this covers every Segal projection, inside and outside the support, as needed for the base
square of clause (2) of the sectioned fibration conditions.
-/

noncomputable section
namespace StableAdams.ArithmeticFractureSquare.FdCoord

variable {n : ℕ}

theorem dI_proj_out (I : Fin n → ℕ) (s : Fin n) {U : Finset (Fin n)} (hs : s ∉ U) :
    dI I (toPtMap (FinPt.proj n s)) U = ∅ := by
  have hpre : ∀ u, toPtMap (FinPt.proj n s) u = some 0 ↔ u = s := fun u => by
    have := congrArg (u ∈ ·) (pre_proj (n := n) s)
    simpa [PtMap.pre] using this
  ext t
  rw [Fin.fin_one_eq_zero t]
  simp only [dI, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
  rintro ⟨u, hu, hdu⟩
  exact absurd ((hpre u).1 hdu ▸ hu) hs

theorem castSph_base {a b : ℕ} (e : a = b) : castSph e (sphBase a) = sphBase b := by subst e; rfl

theorem castHomeo_ptR {a b : ℕ} (e : a = b) : castHomeo dglBlock.Xr e (dglBlock.ptR a) = dglBlock.ptR b := by
  subst e; rfl

/-- The rigid inclusion `E^∅ ⟶ E^{𝟏}` of the one-element `rigidGL`, as a continuous internal functor. -/
abbrev inclOneF (J : Fin 1 → ℕ) :
    ContArrowFunctor (rigidGL 1 J ∅).actionCat (rigidGL 1 J Finset.univ).actionCat :=
  actHomFunctorM (rigidGL 1 J ∅) (rigidGL 1 J Finset.univ) (Prod.map (rigidInclX (Finset.empty_subset _)) id)
    ((continuous_rigidInclX _).prodMap continuous_id) (MonoidHom.id _) continuous_id (fun _ _ => rfl)

theorem inclOneF_nerve (J : Fin 1 → ℕ) :
    (inclOneF J).singNerveMap = rigidInclGL (I := J) (Finset.empty_subset Finset.univ) := rfl

variable (I : Vec n) (U : RS n) (s : Fin n)

theorem Sv_imageRS_proj_out (hs : s ∉ nz U.carrier) : Sv (imageRS (FinPt.proj n s) I U) = ∅ := by
  show nz (imageRS (FinPt.proj n s) I U).carrier = _
  rw [← dI_proj_eq, dI_proj_out _ s hs]

theorem rigidGL_proj_out_eq (hs : s ∉ nz U.carrier) :
    (rigidGL 1 (Iv (MonoidGamma.push (FinPt.proj n s) I)) (Sv (imageRS (FinPt.proj n s) I U))).actionCat =
      (rigidGL 1 (singI (I := Iv I) s) ∅).actionCat := by
  rw [Iv_push_proj, Sv_imageRS_proj_out I U s hs]

private theorem caf_comp_obMap {A B C : ContArrowCat.{0}} (Φ : ContArrowFunctor A B) (Ψ : ContArrowFunctor B C)
    (a : A.Ob) : (Φ.comp Ψ).obMap a = Ψ.obMap (Φ.obMap a) := rfl

private theorem caf_comp5_obMap {A B C D E F : ContArrowCat.{0}} (f1 : ContArrowFunctor A B)
    (f2 : ContArrowFunctor B C) (f3 : ContArrowFunctor C D) (f4 : ContArrowFunctor D E) (f5 : ContArrowFunctor E F)
    (a : A.Ob) : (f1.comp (f2.comp (f3.comp (f4.comp f5)))).obMap a =
      f5.obMap (f4.obMap (f3.obMap (f2.obMap (f1.obMap a)))) := rfl

private theorem caf_comp_morMap {A B C : ContArrowCat.{0}} (Φ : ContArrowFunctor A B) (Ψ : ContArrowFunctor B C)
    (q : A.Mor) : (Φ.comp Ψ).morMap q = Ψ.morMap (Φ.morMap q) := rfl

private theorem caf_comp5_morMap {A B C D E F : ContArrowCat.{0}} (f1 : ContArrowFunctor A B)
    (f2 : ContArrowFunctor B C) (f3 : ContArrowFunctor C D) (f4 : ContArrowFunctor D E) (f5 : ContArrowFunctor E F)
    (q : A.Mor) : (f1.comp (f2.comp (f3.comp (f4.comp f5)))).morMap q =
      f5.morMap (f4.morMap (f3.morMap (f2.morMap (f1.morMap q)))) := rfl

private theorem rigid_ob_ext {J : Fin 1 → ℕ} {a b a' b' : (rigidGL 1 J Finset.univ).actionCat.Ob} (ha : a = a')
    (hb : b = b')
    (h : ((show (∀ t, (rigidFam 1 J Finset.univ).X t) × GLPlus 1 J from a').1 0).1 =
      ((show (∀ t, (rigidFam 1 J Finset.univ).X t) × GLPlus 1 J from b').1 0).1) : a = b := by
  subst ha hb
  refine Prod.ext (funext fun t => Subtype.ext ?_) (Subsingleton.elim _ _)
  obtain rfl := Fin.fin_one_eq_zero t
  exact h

private theorem rigid_mor_ext {J : Fin 1 → ℕ} {a b a' b' : (rigidGL 1 J Finset.univ).actionCat.Mor} (ha : a = a')
    (hb : b = b') (h1 : (rigidGL 1 J Finset.univ).actionCat.src a = (rigidGL 1 J Finset.univ).actionCat.src b)
    (h2 : (show (∀ t, (rigidFam 1 J Finset.univ).G t) × GLPlus 1 J from (show _ × _ from a').2).1 0 =
      (show (∀ t, (rigidFam 1 J Finset.univ).G t) × GLPlus 1 J from (show _ × _ from b').2).1 0) : a = b := by
  subst ha hb
  refine Prod.ext h1 (Prod.ext (funext fun t => ?_) (Subsingleton.elim _ _))
  obtain rfl := Fin.fin_one_eq_zero t
  exact h2

private theorem inclOneF_ob_val (J : Fin 1 → ℕ) (x : (rigidGL 1 J ∅).actionCat.Ob) (t : Fin 1) :
    ((show (∀ t, (rigidFam 1 J Finset.univ).X t) × GLPlus 1 J from (inclOneF J).obMap x).1 t).1 =
      ((show (∀ t, (rigidFam 1 J ∅).X t) × GLPlus 1 J from x).1 t).1 := rfl

private theorem projGLF_ob_val {J : Fin n → ℕ} (S : Finset (Fin n)) (s : Fin n) (x : (rigidGL n J S).actionCat.Ob)
    (t : Fin 1) :
    ((show (∀ t, (rigidFam 1 (singI (I := J) s) Finset.univ).X t) × GLPlus 1 (singI (I := J) s) from
      (projGLF S s).obMap x).1 t).1 =
      (@Prod.fst (∀ t, (rigidFam n J S).X t) (GLPlus n J) x s).1 := rfl

attribute [local semireducible] StableAdams.AlgebraicPermutativeCategories.realizedData in
private theorem cmpDH_ob_val (K : Vec n) (R : RS n) (y : OIQS dglBlock dglGroupConds (vecI K) (up (nz R.carrier)))
    (t : Fin n) :
    (@Prod.fst (∀ t, (rigidFam n (Iv K) (Sv R)).X t) (GLPlus n (Iv K)) ((cmpDHFun K R).obMap y) t).1 =
      sphD (Iv K t) (yx PD n (gradeOf (vecI K)) (dglBlock.oIFiber dglGroupConds (vecI K)
        (show OIS0 dglBlock dglGroupConds (vecI K) (up (nz R.carrier)) from y).1) (eSucc n t)) := rfl

private theorem yx_fin_one (K : Vec 1) (R : RS 1) {A : ContArrowCat.{0}} (h : A = (actDR K R).actionCat)
    (y : A.Ob) :
    yx PD 1 (gradeOf (vecI K)) (dglBlock.oIFiber dglGroupConds (vecI K)
      (show OIS0 dglBlock dglGroupConds (vecI K) (up (nz R.carrier)) from (castCAF h).obMap y).1) (eSucc 1 0) =
    yx PD (FinPt.of 1).n (gradeOf (n := (FinPt.of 1).n) (vecI K))
      (dglBlock.oIFiber (n := (FinPt.of 1).n) dglGroupConds (vecI K)
        (show OIS0 (n := (FinPt.of 1).n) dglBlock dglGroupConds (vecI K) (up (nz (n := 1) R.carrier)) from
          (castCAF (B := (actJ (n := (FinPt.of 1).n) (vecI K) (nz (n := 1) R.carrier)).actionCat) h).obMap y).1)
      (eSucc 1 0) := rfl

private theorem sph_tail {a b c : ℕ} (e : a = b) (e' : b = c) (z : dglBlock.Xr a) (hz : z = dglBlock.ptR a) :
    castSph e' (sphD b (castHomeo dglBlock.Xr e z)) = sphBase c := by
  subst e e' hz; exact sphD_ptR _

private theorem inclOneF_mor_lab (J : Fin 1 → ℕ) (p : (rigidGL 1 J ∅).actionCat.Mor) (t : Fin 1) :
    (show (∀ t, (rigidFam 1 J Finset.univ).G t) × GLPlus 1 J from (show _ × _ from (inclOneF J).morMap p).2).1 t =
      (show (∀ t, (rigidFam 1 J ∅).G t) × GLPlus 1 J from (show _ × _ from p).2).1 t := rfl

private theorem projGLF_mor_lab {J : Fin n → ℕ} (S : Finset (Fin n)) (s : Fin n) (p : (rigidGL n J S).actionCat.Mor)
    (t : Fin 1) :
    (show (∀ t, (rigidFam 1 (singI (I := J) s) Finset.univ).G t) × GLPlus 1 (singI (I := J) s) from
      (show _ × _ from (projGLF S s).morMap p).2).1 t =
      (show (∀ t, (rigidFam n J S).G t) × GLPlus n J from (show _ × _ from p).2).1 s := rfl

attribute [local semireducible] StableAdams.AlgebraicPermutativeCategories.realizedData in
private theorem cmpDH_mor_lab (K : Vec n) (R : RS n) (q : (actDR K R).actionCat.Mor) (t : Fin n) :
    (show (∀ t, (rigidFam n (Iv K) (Sv R)).G t) × GLPlus n (Iv K) from
      (show _ × _ from (cmpDHFun K R).morMap q).2).1 t =
      glG (Iv K t) ((show ∀ w, PD.G (gradeOf (vecI K) w) from
        (show _ × _ from (show _ × MJ dglBlock dglGroupConds (vecI K) from q).2).1) (eSucc n t)) := rfl

attribute [local semireducible] StableAdams.AlgebraicPermutativeCategories.realizedData in
private theorem glG_fin_one (K : Vec 1) (R : RS 1) {A : ContArrowCat.{0}} (h : A = (actDR K R).actionCat)
    (q : A.Mor) :
    glG (Iv K 0) ((show ∀ w, PD.G (gradeOf (vecI K) w) from
      (show _ × _ from (show _ × MJ dglBlock dglGroupConds (vecI K) from (castCAF h).morMap q).2).1) (eSucc 1 0)) =
    glG (vecI K 0) ((show ∀ w, PD.G (gradeOf (n := (FinPt.of 1).n) (vecI K) w) from
      (show _ × _ from (show _ × MJ (n := (FinPt.of 1).n) dglBlock dglGroupConds (vecI K) from
        (castCAF (B := (actJ (n := (FinPt.of 1).n) (vecI K) (nz (n := 1) R.carrier)).actionCat) h).morMap q).2).1)
        (slotEquiv (FinPt.of 1).n 0)) := rfl

attribute [local semireducible] StableAdams.AlgebraicPermutativeCategories.realizedData in
/-- **Γ-naturality of the D-side comparison at a Segal projection outside the support** (`s ∉ S`): `realFdS` for
`d_s` lands in the empty support, and `cmpDHFun` at the pushed grading followed by the rigid inclusion
`E^∅ ⟶ E^{𝟏}` is `cmpDHFun` followed by `d_s` on `rigidGL` — strictly, as continuous internal functors. -/
theorem cmpDH_proj_out (hs : s ∉ nz U.carrier) :
    (fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier)).comp ((castCAF (actJ_proj_eq I U s)).comp
      ((cmpDHFun (MonoidGamma.push (FinPt.proj n s) I) (imageRS (FinPt.proj n s) I U)).comp
        ((castCAF (rigidGL_proj_out_eq I U s hs)).comp (inclOneF (singI (I := Iv I) s))))) =
      (cmpDHFun I U).comp (projGLF (J := Iv I) (Sv U) s) := by
  have hd := pre_proj (n := n) s
  have hobj : ∀ y : OIQS dglBlock dglGroupConds (vecI I) (up (nz U.carrier)),
      ((fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier)).comp ((castCAF (actJ_proj_eq I U s)).comp
        ((cmpDHFun (MonoidGamma.push (FinPt.proj n s) I) (imageRS (FinPt.proj n s) I U)).comp
          ((castCAF (rigidGL_proj_out_eq I U s hs)).comp (inclOneF (singI (I := Iv I) s)))))).obMap y =
        ((cmpDHFun I U).comp (projGLF (J := Iv I) (Sv U) s)).obMap y := by
    intro y
    have h1 := yx_castJ (img_proj I s) (dI_proj_eq I U s) (actJ_proj_eq I U s)
      ((fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier)).obMap y) (eSucc 1 0)
    have hr1 := (show OIS0 dglBlock dglGroupConds (imgGrading (vecI I) (toPtMap (FinPt.proj n s)))
        (up (dI (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier))) from
          (fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier)).obMap y).2 (eSucc 1 0) (by
      show (0 : Fin 1).succ ∉ _
      rw [succ_mem_up, dI_proj_out _ s hs]; exact Finset.notMem_empty _)
    have hr2 := (show OIS0 dglBlock dglGroupConds (vecI I) (up (nz U.carrier)) from y).2 (eSucc n s) (by
      show s.succ ∉ _
      rw [succ_mem_up]; exact hs)
    have hL := (inclOneF_ob_val (singI (I := Iv I) s)
        ((castCAF (rigidGL_proj_out_eq I U s hs)).obMap
          ((cmpDHFun (MonoidGamma.push (FinPt.proj n s) I) (imageRS (FinPt.proj n s) I U)).obMap
            ((castCAF (actJ_proj_eq I U s)).obMap
              ((fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier)).obMap y)))) 0).trans <|
      (sph_castR (Iv_push_proj I s) (Sv_imageRS_proj_out I U s hs) (rigidGL_proj_out_eq I U s hs)
        ((cmpDHFun (MonoidGamma.push (FinPt.proj n s) I) (imageRS (FinPt.proj n s) I U)).obMap
          ((castCAF (actJ_proj_eq I U s)).obMap
            ((fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier)).obMap y))) 0).trans <|
      (congrArg (castSph (congrFun (Iv_push_proj I s) 0))
        ((cmpDH_ob_val (MonoidGamma.push (FinPt.proj n s) I) (imageRS (FinPt.proj n s) I U)
          ((castCAF (actJ_proj_eq I U s)).obMap
            ((fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier)).obMap y)) 0).trans
          (congrArg (sphD (Iv (MonoidGamma.push (FinPt.proj n s) I) 0))
            ((yx_fin_one (MonoidGamma.push (FinPt.proj n s) I) (imageRS (FinPt.proj n s) I U)
              (actJ_proj_eq I U s) ((fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier)).obMap y)).trans
                h1)))).trans
        (sph_tail _ (congrFun (Iv_push_proj I s) 0) _ hr1)
    have hR := (projGLF_ob_val (J := Iv I) (Sv U) s ((cmpDHFun I U).obMap y) 0).trans <|
      (cmpDH_ob_val I U y s).trans ((congrArg (sphD (Iv I s)) hr2).trans (sphD_ptR (Iv I s)))
    exact rigid_ob_ext
      (caf_comp5_obMap (fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier)) (castCAF (actJ_proj_eq I U s))
        (cmpDHFun (MonoidGamma.push (FinPt.proj n s) I) (imageRS (FinPt.proj n s) I U))
        (castCAF (rigidGL_proj_out_eq I U s hs)) (inclOneF (singI (I := Iv I) s)) y)
      (caf_comp_obMap (cmpDHFun I U) (projGLF (J := Iv I) (Sv U) s) y) (hL.trans hR.symm)
  refine caf_ext (funext hobj) (funext fun q => ?_)
  have h1 := glG_castJ (img_proj I s) (dI_proj_eq I U s) (actJ_proj_eq I U s)
    ((fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier)).morMap q) 0
  have h2 := glG_fdD (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier) q 0 s hd
  have hL := (inclOneF_mor_lab (singI (I := Iv I) s)
      ((castCAF (rigidGL_proj_out_eq I U s hs)).morMap
        ((cmpDHFun (MonoidGamma.push (FinPt.proj n s) I) (imageRS (FinPt.proj n s) I U)).morMap
          ((castCAF (actJ_proj_eq I U s)).morMap
            ((fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier)).morMap q)))) 0).trans <|
    (lab_castR (Iv_push_proj I s) (Sv_imageRS_proj_out I U s hs) (rigidGL_proj_out_eq I U s hs)
      ((cmpDHFun (MonoidGamma.push (FinPt.proj n s) I) (imageRS (FinPt.proj n s) I U)).morMap
        ((castCAF (actJ_proj_eq I U s)).morMap
          ((fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier)).morMap q))) 0).trans <|
    (congrArg (castMU (congrFun (Iv_push_proj I s) 0))
      ((cmpDH_mor_lab (MonoidGamma.push (FinPt.proj n s) I) (imageRS (FinPt.proj n s) I U)
        ((castCAF (actJ_proj_eq I U s)).morMap
          ((fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier)).morMap q)) 0).trans
        ((glG_fin_one (MonoidGamma.push (FinPt.proj n s) I) (imageRS (FinPt.proj n s) I U)
          (actJ_proj_eq I U s) ((fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier)).morMap q)).trans
          (h1.trans (congrArg (castMU (congrFun (img_proj I s) 0)) h2))))).trans
      (castMU_trans3 (a := vecI I s) _ _ _ _)
  have hR := (projGLF_mor_lab (J := Iv I) (Sv U) s ((cmpDHFun I U).morMap q) 0).trans (cmpDH_mor_lab I U q s)
  exact rigid_mor_ext
    (caf_comp5_morMap (fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier)) (castCAF (actJ_proj_eq I U s))
      (cmpDHFun (MonoidGamma.push (FinPt.proj n s) I) (imageRS (FinPt.proj n s) I U))
      (castCAF (rigidGL_proj_out_eq I U s hs)) (inclOneF (singI (I := Iv I) s)) q)
    (caf_comp_morMap (cmpDHFun I U) (projGLF (J := Iv I) (Sv U) s) q)
    ((ContArrowFunctor.src_morMap _ q).trans ((hobj _).trans (ContArrowFunctor.src_morMap _ q).symm))
    (hL.trans ((castMU_self _ _).trans hR.symm))

private theorem nerve_sq_aux {A B C D E F G : ContArrowCat.{0}} (f1 : ContArrowFunctor A B) (h2 : B = C)
    (f3 : ContArrowFunctor C D) (h4 : D = E) (f5 : ContArrowFunctor E F) (g1 : ContArrowFunctor A G)
    (g2 : ContArrowFunctor G F)
    (H : f1.comp ((castCAF h2).comp (f3.comp ((castCAF h4).comp f5))) = g1.comp g2) :
    f1.singNerveMap ≫ eqToHom (congrArg ContArrowCat.singNerve h2) ≫ f3.singNerveMap ≫
      eqToHom (congrArg ContArrowCat.singNerve h4) ≫ f5.singNerveMap = g1.singNerveMap ≫ g2.singNerveMap := by
  rw [← singNerveMap_castCAF h2, ← singNerveMap_castCAF h4, ← ContArrowFunctor.singNerveMap_comp,
    ← ContArrowFunctor.singNerveMap_comp, ← ContArrowFunctor.singNerveMap_comp,
    ← ContArrowFunctor.singNerveMap_comp, ← ContArrowFunctor.singNerveMap_comp, H]

/-- `cmpDH_proj_out` on singular nerves, against `rigidProjGL` and `rigidInclGL`. -/
theorem cmpDH_proj_out_nerve (hs : s ∉ nz U.carrier) :
    (fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier)).singNerveMap ≫
        eqToHom (congrArg ContArrowCat.singNerve (actJ_proj_eq I U s)) ≫
        (cmpDHFun (MonoidGamma.push (FinPt.proj n s) I) (imageRS (FinPt.proj n s) I U)).singNerveMap ≫
        eqToHom (congrArg ContArrowCat.singNerve (rigidGL_proj_out_eq I U s hs)) ≫
        rigidInclGL (I := singI (I := Iv I) s) (Finset.empty_subset Finset.univ) =
      (cmpDHFun I U).singNerveMap ≫ rigidProjGL (I := Iv I) (Sv U) s := by
  exact nerve_sq_aux _ (actJ_proj_eq I U s) _ (rigidGL_proj_out_eq I U s hs) (inclOneF (singI (I := Iv I) s)) _
    (projGLF (J := Iv I) (Sv U) s) (cmpDH_proj_out I U s hs)

private theorem ulift_sq_aux {A B C D E F G : SSet.{0}} (a : A ⟶ B) (b : B ⟶ G) (c : A ⟶ C) (c' : C ⟶ D) (d : D ⟶ E)
    (e : E ⟶ F) (f : F ⟶ G) (h : c ≫ c' ≫ d ≫ e ≫ f = a ≫ b) :
    SSet.uliftFunctor.{1, 0}.map a ≫ SSet.uliftFunctor.{1, 0}.map b =
      (SSet.uliftFunctor.{1, 0}.map c ≫ SSet.uliftFunctor.{1, 0}.map c') ≫ SSet.uliftFunctor.{1, 0}.map d ≫
        SSet.uliftFunctor.{1, 0}.map e ≫ SSet.uliftFunctor.{1, 0}.map f := by
  simp only [← Functor.map_comp, Category.assoc, h]

/-- **The rigid side of the projection zigzag outside the support** (`s ∉ S`). -/
theorem mayCmp_proj_out_sq (hs : s ∉ nz U.carrier) :
    mayCmpU I U ≫ SSet.uliftFunctor.{1, 0}.map (rigidProjGL (I := Iv I) (Sv U) s) =
      mayProjU I U s ≫ mayCmpU (MonoidGamma.push (FinPt.proj n s) I) (imageRS (FinPt.proj n s) I U) ≫
        SSet.uliftFunctor.{1, 0}.map (eqToHom (congrArg ContArrowCat.singNerve (rigidGL_proj_out_eq I U s hs))) ≫
        SSet.uliftFunctor.{1, 0}.map (rigidInclGL (I := singI (I := Iv I) s) (Finset.empty_subset Finset.univ)) := by
  exact ulift_sq_aux _ _ _ _ _ _ _ (cmpDH_proj_out_nerve I U s hs)

end StableAdams.ArithmeticFractureSquare.FdCoord
