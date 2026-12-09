module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.SegalProjection.DiskGLCoordinate
public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.StructureMaps
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLRigidRetraction
import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ConnectiveComplexKTheory StableAdams.PolarDeformationRetraction StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.GammaBar
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.ModP.Et

/-!
# Γ-naturality of the D-side comparison at the Segal projections

For the Segal projection `d_s = FinPt.proj n s : 𝐧 → 𝟏` and `s ∈ S`:

* `pre_proj`, `dI_proj` (`d_s⁻¹{0} = {s}`, `d_I(S) = 𝟏`); `img_proj`, `dI_proj_eq` (`vecI_push`,
  `nz_imageRS`), `Iv_push_proj`, `Sv_imageRS_proj`; `castCAF` (generic) with `singNerveMap_castCAF`, and its
  coordinates `yx_castJ`, `glG_castJ`, `sph_castR`, `lab_castR`;
* `projGLF`: the singleton projection as a continuous internal functor (`rigidProjGL_eq`);
* **`cmpDH_proj`**: the realized pointed May functor `realFdS` (`fdJ`) for `d_s`, followed by the D-side
  comparison `cmpDHFun` at the pushed grading `d_s I` and image support, equals `cmpDHFun` followed by `d_s` on
  `rigidGL` — strictly, as continuous internal functors (objects: `sph_fdD`; labels: `glG_fdD`; the higher labels
  of the one-element target are trivial);
* **`cmpDH_proj_nerve`**: the same on singular nerves, against `rigidProjGL`.
-/

noncomputable section
namespace StableAdams.ArithmeticFractureSquare.FdCoord

variable {n : ℕ}

theorem pre_proj (s : Fin n) : (toPtMap (FinPt.proj n s)).pre {0} = {s} := by
  ext t
  simp only [PtMap.pre, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, exists_eq_left]
  rw [toPtMap_eq_some]
  show (if t.succ = s.succ then (1 : Fin 2) else 0) = (0 : Fin 1).succ ↔ t = s
  by_cases h : t = s
  · subst h; simp
  · rw [ite_eq_right_iff.2 (fun e => absurd (Fin.succ_inj.1 e) h)]
    exact ⟨fun e => absurd e (by decide), fun e => absurd e h⟩

theorem dI_proj (I : Fin n → ℕ) (s : Fin n) {U : Finset (Fin n)} (hs : s ∈ U) :
    dI I (toPtMap (FinPt.proj n s)) U = Finset.univ := by
  have hpre : ∀ u, toPtMap (FinPt.proj n s) u = some 0 ↔ u = s := fun u => by
    have := congrArg (u ∈ ·) (pre_proj (n := n) s)
    simpa [PtMap.pre] using this
  ext t
  rw [Fin.fin_one_eq_zero t]
  simp only [dI, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact ⟨⟨s, hs, (hpre s).2 rfl⟩, fun u hu => Or.inl ((hpre u).1 hu ▸ hs)⟩

/-- Transport of a continuous internal functor's source/target along an equality of internal categories. -/
def castCAF {A B : ContArrowCat.{0}} (h : A = B) : ContArrowFunctor A B := h ▸ ContArrowFunctor.id A

theorem singNerveMap_castCAF {A B : ContArrowCat.{0}} (h : A = B) :
    (castCAF h).singNerveMap = eqToHom (congrArg ContArrowCat.singNerve h) := by
  subst h; exact ContArrowFunctor.singNerveMap_id


theorem yx_castJ {k : ℕ} {J J' : Fin k → ℕ} (h : J = J') {U U' : Finset (Fin k)} (hU : U = U')
    (hA : (actJ J U).actionCat = (actJ J' U').actionCat) (y : OIQS dglBlock dglGroupConds J (up U))
    (t : {t : Fin (k + 1) // t ≠ 0}) :
    yx PD k (gradeOf J') (dglBlock.oIFiber dglGroupConds J'
      (show OIS0 dglBlock dglGroupConds J' (up U') from (castCAF hA).obMap y).1) t =
      castHomeo dglBlock.Xr (congrArg (fun J => gradeOf J t) h)
        (yx PD k (gradeOf J) (dglBlock.oIFiber dglGroupConds J (show OIS0 dglBlock dglGroupConds J (up U) from y).1) t) := by
  subst h hU; rfl

theorem glG_castJ {k : ℕ} {J J' : Fin k → ℕ} (h : J = J') {U U' : Finset (Fin k)} (hU : U = U')
    (hA : (actJ J U).actionCat = (actJ J' U').actionCat) (q : (actJ J U).actionCat.Mor) (v : Fin k) :
    glG (J' v) ((show ∀ s, PD.G (gradeOf J' s) from
      (show _ × _ from (show _ × MJ dglBlock dglGroupConds J' from (castCAF hA).morMap q).2).1) (slotEquiv k v)) =
      castMU (congrFun h v) (glG (J v) ((show ∀ s, PD.G (gradeOf J s) from
        (show _ × _ from (show _ × MJ dglBlock dglGroupConds J from q).2).1) (slotEquiv k v))) := by
  subst h hU; rfl

theorem sph_castR {k : ℕ} {J J' : Fin k → ℕ} (h : J = J') {R R' : Finset (Fin k)} (hR : R = R')
    (hB : (rigidGL k J R).actionCat = (rigidGL k J' R').actionCat)
    (x : (∀ t, (rigidFam k J R).X t) × GLPlus k J) (t : Fin k) :
    ((show (∀ t, (rigidFam k J' R').X t) × GLPlus k J' from (castCAF hB).obMap x).1 t).1 =
      castSph (congrFun h t) ((x.1 t).1) := by
  subst h hR; rfl

theorem lab_castR {k : ℕ} {J J' : Fin k → ℕ} (h : J = J') {R R' : Finset (Fin k)} (hR : R = R')
    (hB : (rigidGL k J R).actionCat = (rigidGL k J' R').actionCat)
    (q : (rigidGL k J R).actionCat.Mor) (t : Fin k) :
    (show (∀ t, (rigidFam k J' R').G t) × GLPlus k J' from
      (show _ × _ from (castCAF hB).morMap q).2).1 t =
      castMU (congrFun h t) ((show (∀ t, (rigidFam k J R).G t) × GLPlus k J from (show _ × _ from q).2).1 t) := by
  subst h hR; rfl


theorem castSph_trans3 {a b c e : ℕ} (e1 : a = b) (e2 : b = c) (e3 : c = e) (x : SphT a) :
    castSph e3 (castSph e2 (castSph e1 x)) = castSph (e1.trans (e2.trans e3)) x := by
  subst e1 e2 e3; rfl

theorem castSph_self {a : ℕ} (e : a = a) (x : SphT a) : castSph e x = x := rfl

theorem castMU_trans3 {a b c e : ℕ} (e1 : a = b) (e2 : b = c) (e3 : c = e) (x : MatrixUnits a) :
    castMU e3 (castMU e2 (castMU e1 x)) = castMU (e1.trans (e2.trans e3)) x := by
  subst e1 e2 e3; rfl

theorem castMU_self {a : ℕ} (e : a = a) (x : MatrixUnits a) : castMU e x = x := rfl

/-- The singleton projection `d_s : E_I^S(𝐧)(GL) ⟶ E_{i_s}(𝟏)(GL)` as a continuous internal functor
(`rigidProjGL` is its singular nerve). -/
abbrev projGLF {J : Fin n → ℕ} (S : Finset (Fin n)) (s : Fin n) :
    ContArrowFunctor (rigidGL n J S).actionCat (rigidGL 1 (singI (I := J) s) Finset.univ).actionCat :=
  actHomFunctor (rigidGL n J S) (rigidGL 1 (singI s) Finset.univ) (Prod.map (rigidProjX S s) (fun _ => 1))
    ((continuous_rigidProjX S s).prodMap continuous_const) (rigidProjHomGL s)
    (continuous_rigidProjHomGL s)
    (fun _ _ => Prod.ext (funext fun _ => Subtype.ext rfl) (Subsingleton.elim _ _))

theorem rigidProjGL_eq {J : Fin n → ℕ} (S : Finset (Fin n)) (s : Fin n) :
    rigidProjGL (I := J) S s = (projGLF S s).singNerveMap := rfl

variable (I : Vec n) (U : RS n) (s : Fin n)

theorem img_proj : imgGrading (vecI I) (toPtMap (FinPt.proj n s)) = vecI (MonoidGamma.push (FinPt.proj n s) I) :=
  vecI_push _ I

theorem dI_proj_eq : dI (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier) =
    nz (imageRS (FinPt.proj n s) I U).carrier :=
  StableAdams.AlgebraicPermutativeCategories.FullDomain.nz_imageRS _ I U

theorem actJ_proj_eq : (actJ (imgGrading (vecI I) (toPtMap (FinPt.proj n s)))
      (dI (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier))).actionCat =
    (actDR (MonoidGamma.push (FinPt.proj n s) I) (imageRS (FinPt.proj n s) I U)).actionCat := by
  rw [img_proj, dI_proj_eq]

theorem Iv_push_proj : Iv (MonoidGamma.push (FinPt.proj n s) I) = singI (I := Iv I) s := by
  funext t
  rw [Fin.fin_one_eq_zero t]
  show vecI (MonoidGamma.push (FinPt.proj n s) I) 0 = vecI I s
  rw [← img_proj]
  exact (img_single (toPtMap (FinPt.proj n s)) (pre_proj s)).symm

theorem Sv_imageRS_proj (hs : s ∈ nz U.carrier) : Sv (imageRS (FinPt.proj n s) I U) = Finset.univ := by
  show nz (imageRS (FinPt.proj n s) I U).carrier = _
  rw [← dI_proj_eq, dI_proj _ s hs]

theorem rigidGL_proj_eq (hs : s ∈ nz U.carrier) :
    (rigidGL 1 (Iv (MonoidGamma.push (FinPt.proj n s) I)) (Sv (imageRS (FinPt.proj n s) I U))).actionCat =
      (rigidGL 1 (singI (I := Iv I) s) Finset.univ).actionCat := by
  rw [Iv_push_proj, Sv_imageRS_proj I U s hs]

set_option maxHeartbeats 4000000 in
/-- **Γ-naturality of the D-side comparison at the singleton projections**: for `s ∈ S`, the realized pointed
May functor `realFdS` for the Segal projection `d_s : 𝐧 → 𝟏`, followed by the D-side comparison `cmpDHFun` at the
pushed grading `d_s I` and image support (transported along `vecI_push`, `nz_imageRS`), is `cmpDHFun`
followed by the singleton projection `d_s` of `rigidGL` — strictly, as continuous internal functors. -/
theorem cmpDH_proj (hs : s ∈ nz U.carrier) :
    (fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier)).comp ((castCAF (actJ_proj_eq I U s)).comp
      ((cmpDHFun (MonoidGamma.push (FinPt.proj n s) I) (imageRS (FinPt.proj n s) I U)).comp
        (castCAF (rigidGL_proj_eq I U s hs)))) =
      (cmpDHFun I U).comp (projGLF (J := Iv I) (Sv U) s) := by
  have hd := pre_proj (n := n) s
  have hv : (0 : Fin 1) ∈ dI (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier) := by
    rw [dI_proj _ s hs]; exact Finset.mem_univ _
  have hobj : ∀ y : OIQS dglBlock dglGroupConds (vecI I) (up (nz U.carrier)),
      ((fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier)).comp ((castCAF (actJ_proj_eq I U s)).comp
        ((cmpDHFun (MonoidGamma.push (FinPt.proj n s) I) (imageRS (FinPt.proj n s) I U)).comp
          (castCAF (rigidGL_proj_eq I U s hs))))).obMap y = ((cmpDHFun I U).comp (projGLF (J := Iv I) (Sv U) s)).obMap y := by
    intro y
    refine Prod.ext (funext fun t => Subtype.ext ?_) (Subsingleton.elim _ _)
    obtain rfl := Fin.fin_one_eq_zero t
    refine (sph_castR (Iv_push_proj I s) (Sv_imageRS_proj I U s hs) (rigidGL_proj_eq I U s hs) _ 0).trans ?_
    have h1 := yx_castJ (img_proj I s) (dI_proj_eq I U s) (actJ_proj_eq I U s)
      ((fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier)).obMap y) (eSucc 1 0)
    have h2 := sph_fdD (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier) y 0 s hd hv
    change castSph _ (sphD (Iv (MonoidGamma.push (FinPt.proj n s) I) 0)
      (yx PD 1 (gradeOf (vecI (MonoidGamma.push (FinPt.proj n s) I)))
        (dglBlock.oIFiber dglGroupConds (vecI (MonoidGamma.push (FinPt.proj n s) I))
          (show OIS0 dglBlock dglGroupConds (vecI (MonoidGamma.push (FinPt.proj n s) I))
            (up (nz (imageRS (FinPt.proj n s) I U).carrier)) from (castCAF (actJ_proj_eq I U s)).obMap
              ((fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier)).obMap y)).1) (eSucc 1 0))) =
      sphD (Iv I s) (yx PD n (gradeOf (vecI I)) (dglBlock.oIFiber dglGroupConds (vecI I)
        (show OIS0 dglBlock dglGroupConds (vecI I) (up (nz U.carrier)) from y).1) (eSucc n s))
    rw [h1]
    refine (congrArg (castSph _) (sphD_cast (a := imgGrading (vecI I) (toPtMap (FinPt.proj n s)) 0)
      (b := Iv (MonoidGamma.push (FinPt.proj n s) I) 0) _ _)).trans ?_
    erw [h2]
    exact castSph_trans3 (a := vecI I s) _ _ _ _
  refine caf_ext (funext hobj) (funext fun q => Prod.ext ?_ (Prod.ext (funext fun t => ?_) (Subsingleton.elim _ _)))
  · exact (ContArrowFunctor.src_morMap _ q).trans ((hobj _).trans (ContArrowFunctor.src_morMap _ q).symm)
  · obtain rfl := Fin.fin_one_eq_zero t
    refine (lab_castR (Iv_push_proj I s) (Sv_imageRS_proj I U s hs) (rigidGL_proj_eq I U s hs) _ 0).trans ?_
    have h1 := glG_castJ (img_proj I s) (dI_proj_eq I U s) (actJ_proj_eq I U s)
      ((fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier)).morMap q) 0
    have h2 := glG_fdD (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier) q 0 s hd
    change castMU _ (glG (Iv (MonoidGamma.push (FinPt.proj n s) I) 0)
      ((show ∀ w, PD.G (gradeOf (vecI (MonoidGamma.push (FinPt.proj n s) I)) w) from
        (show _ × _ from (show _ × MJ dglBlock dglGroupConds (vecI (MonoidGamma.push (FinPt.proj n s) I)) from
          (castCAF (actJ_proj_eq I U s)).morMap
            ((fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier)).morMap q)).2).1) (eSucc 1 0))) =
      glG (Iv I s) ((show ∀ w, PD.G (gradeOf (vecI I) w) from
        (show _ × _ from (show _ × MJ dglBlock dglGroupConds (vecI I) from q).2).1) (eSucc n s))
    erw [h1, h2]
    exact castMU_trans3 (a := vecI I s) _ _ _ _


set_option maxHeartbeats 4000000 in
/-- **Γ-naturality of the D-side comparison at the singleton projections**, on singular nerves. -/
theorem cmpDH_proj_nerve (hs : s ∈ nz U.carrier) :
    (fdJ (vecI I) (toPtMap (FinPt.proj n s)) (nz U.carrier)).singNerveMap ≫
        eqToHom (congrArg ContArrowCat.singNerve (actJ_proj_eq I U s)) ≫
        (cmpDHFun (MonoidGamma.push (FinPt.proj n s) I) (imageRS (FinPt.proj n s) I U)).singNerveMap ≫
        eqToHom (congrArg ContArrowCat.singNerve (rigidGL_proj_eq I U s hs)) =
      (cmpDHFun I U).singNerveMap ≫ rigidProjGL (I := Iv I) (Sv U) s := by
  rw [← singNerveMap_castCAF (actJ_proj_eq I U s), ← singNerveMap_castCAF (rigidGL_proj_eq I U s hs), rigidProjGL_eq, ← ContArrowFunctor.singNerveMap_comp,
    ← ContArrowFunctor.singNerveMap_comp, ← ContArrowFunctor.singNerveMap_comp, ← ContArrowFunctor.singNerveMap_comp,
    cmpDH_proj I U s hs]

end StableAdams.ArithmeticFractureSquare.FdCoord
