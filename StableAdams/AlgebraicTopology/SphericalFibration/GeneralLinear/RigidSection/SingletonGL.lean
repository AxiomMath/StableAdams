module

public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.RationalComparison
public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.SphereCoordinates
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.SingletonComparison
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.BarModelComparison
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.SingletonNormalizer
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The singleton rigid category of `GL^top(ℂ, 𝕊)` and the action-bar factor action

For `I : Vec n` and a pointed subset `S`, the singleton rigid category `𝒞_I^S` of the forward data
`PGL` (points `v_t ∈ 𝕊^{i_t}`, basepoints outside `S`, labels `g_t ∈ GL_{i_t}`, action `v_t · g_t`)
is compared with the action category `B(X_S^I, GL^I)` of the action-bar model (`rigidFam`, `barG`),
i.e. the factorwise action of `∏_t GL_{i_t}` on `∏_t (𝕊^{i_t} or ∞)`, by continuous functors in
both directions: `psiG I S` (coordinates `toT`, reindexing along `eSucc n`) and `psiG' I S`.
-/

open CategoryTheory Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair StableAdams.PolarDeformationRetraction
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.ConnectiveComplexKTheory.ForwardMay.KSub StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
  StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.Principalization

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.GammaBar

variable {n : ℕ} (I : Vec n) (S : RS n)

/-- The action-bar factor category `B(X_S^I, GL^I)` as a continuous internal category. -/
abbrev barG : KArrowCat.{0} := toKCat (rigidFam n (Iv I) (Sv S)).piβ.actionCat

lemma memTG (v : SOb PGL (MayGamma.toNG I)) (hv : v ∈ singSet PGL (MayGamma.toNG I) S) (t : Fin n) :
    toT (Iv I t) ((show VI PGL (MayGamma.toNG I) from v) (eSucc n t)) ∈ sphSet (Iv I t) (decide (t ∈ Sv S)) := by
  by_cases h : t.succ ∈ S.carrier
  · rw [decide_eq_true ((mem_Sv S t).2 h)]
    exact Set.mem_univ _
  · rw [decide_eq_false (mt (mem_Sv S t).1 h)]
    have e := congrArg (fun w : SOb PGL (MayGamma.toNG I) => (show VI PGL (MayGamma.toNG I) from w) (eSucc n t)) hv
    have h' : ((eSucc n t : {t : Fin (n + 1) // t ≠ 0}) : Fin (n + 1)) ∉ S.carrier := h
    simp only [singReset, ite_eq_right h'] at e
    rw [← e]
    change toT _ (ptX _) ∈ ({sphBase _} : Set _)
    rw [toT_pt]
    exact Set.mem_singleton _

/-- Objects. -/
def obG (v : singSet PGL (MayGamma.toNG I) S) : ∀ t, (rigidFam n (Iv I) (Sv S)).X t :=
  fun t => ⟨toT (Iv I t) ((show VI PGL (MayGamma.toNG I) from v.1) (eSucc n t)), memTG I S v.1 v.2 t⟩

/-- Labels. -/
def labG (g : MI PGL (MayGamma.toNG I)) : ∀ t, (rigidFam n (Iv I) (Sv S)).G t :=
  fun t => (show ∀ s : {t : Fin (n + 1) // t ≠ 0}, MatrixUnits ((MayGamma.toNG I) s) from g) (eSucc n t)

theorem continuous_obG : Continuous (obG I S) :=
  continuous_pi fun t => ((continuous_toT _).comp ((continuous_sob_apply (eSucc n t)).comp
    continuous_subtype_val)).subtype_mk _

theorem continuous_labG : Continuous (labG I S) :=
  continuous_pi fun t => continuous_kpi_apply (eSucc n t)

instance instCgMorGL : UCompactlyGeneratedSpace.{0} (singRigidK PGL (MayGamma.toNG I) S).Mor :=
  (singRigidK PGL (MayGamma.toNG I) S).cgMor

instance instCgObGL : UCompactlyGeneratedSpace.{0} (singRigidK PGL (MayGamma.toNG I) S).Ob :=
  (singRigidK PGL (MayGamma.toNG I) S).cgOb

/-- **The comparison functor** `𝒞_I^S(PGL) → B(X_S^I, GL^I)`. -/
def psiG : KArrowFunctor (singRigidK PGL (MayGamma.toNG I) S) (barG I S) where
  obMap := obG I S
  morMap y := show (∀ t, (rigidFam n (Iv I) (Sv S)).X t) × (∀ t, (rigidFam n (Iv I) (Sv S)).G t) from
    (obG I S ⟨(singK PGL (MayGamma.toNG I)).src y.1, y.2.1⟩,
      labG I S (show SOb PGL (MayGamma.toNG I) × MI PGL (MayGamma.toNG I) from y.1).2)
  continuous_obMap := continuous_obG I S
  continuous_morMap := by
    have hy : Continuous fun y : (singRigidK PGL (MayGamma.toNG I) S).Mor =>
        (show SOb PGL (MayGamma.toNG I) × MI PGL (MayGamma.toNG I) from y.1) :=
      continuous_kspace_val.comp continuous_subtype_val
    refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (singRigidK PGL (MayGamma.toNG I) S).Mor
      ((∀ t, (rigidFam n (Iv I) (Sv S)).X t) × (∀ t, (rigidFam n (Iv I) (Sv S)).G t)) _).1 ?_
    refine ((continuous_obG I S).comp ?_).prodMk ((continuous_labG I S).comp (continuous_snd.comp hy))
    exact (continuous_fst.comp hy).subtype_mk _
  src_morMap _ := rfl
  tgt_morMap y := funext fun t => Subtype.ext (toT_actX _ _ _).symm
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

/-! ### The inverse -/

/-- Inverse objects. -/
def obG' (w : ∀ t, (rigidFam n (Iv I) (Sv S)).X t) : SOb PGL (MayGamma.toNG I) :=
  show VI PGL (MayGamma.toNG I) from
    Equiv.piCongrLeft (fun s : {t : Fin (n + 1) // t ≠ 0} => SphX ((MayGamma.toNG I) s)) (eSucc n)
      fun t => ofT (Iv I t) (w t).1

lemma obG'_apply (w : ∀ t, (rigidFam n (Iv I) (Sv S)).X t) (t : Fin n) :
    (show VI PGL (MayGamma.toNG I) from obG' I S w) (eSucc n t) = ofT (Iv I t) (w t).1 :=
  Equiv.piCongrLeft_apply_apply _ _ _ _

lemma obG'_mem (w : ∀ t, (rigidFam n (Iv I) (Sv S)).X t) : obG' I S w ∈ singSet PGL (MayGamma.toNG I) S := by
  funext s
  obtain ⟨t, rfl⟩ := (eSucc n).surjective s
  by_cases h : t.succ ∈ S.carrier
  · have h' : ((eSucc n t : {t : Fin (n + 1) // t ≠ 0}) : Fin (n + 1)) ∈ S.carrier := h
    exact ite_eq_left h'
  · have h' : ((eSucc n t : {t : Fin (n + 1) // t ≠ 0}) : Fin (n + 1)) ∉ S.carrier := h
    refine (ite_eq_right h').trans ?_
    refine Eq.trans ?_ (obG'_apply I S w t).symm
    rw [mem_sphSet_false (decide_eq_false (mt (mem_Sv S t).1 h)) (w t).2, ofT_base]
    rfl

/-- Inverse labels. -/
def labG' (g : ∀ t, (rigidFam n (Iv I) (Sv S)).G t) : MI PGL (MayGamma.toNG I) :=
  show ∀ s : {t : Fin (n + 1) // t ≠ 0}, MatrixUnits ((MayGamma.toNG I) s) from
    Equiv.piCongrLeft (fun s : {t : Fin (n + 1) // t ≠ 0} => MatrixUnits ((MayGamma.toNG I) s)) (eSucc n) g

lemma labG'_apply (g : ∀ t, (rigidFam n (Iv I) (Sv S)).G t) (t : Fin n) :
    (show ∀ s : {t : Fin (n + 1) // t ≠ 0}, MatrixUnits ((MayGamma.toNG I) s) from labG' I S g) (eSucc n t) = g t :=
  Equiv.piCongrLeft_apply_apply _ _ _ _

lemma labG'_ext {g h : MI PGL (MayGamma.toNG I)}
    (e : ∀ t, (show ∀ s : {t : Fin (n + 1) // t ≠ 0}, MatrixUnits ((MayGamma.toNG I) s) from g) (eSucc n t) =
      (show ∀ s : {t : Fin (n + 1) // t ≠ 0}, MatrixUnits ((MayGamma.toNG I) s) from h) (eSucc n t)) : g = h := by
  funext s
  obtain ⟨t, rfl⟩ := (eSucc n).surjective s
  exact e t

lemma obG'_ext {v w : SOb PGL (MayGamma.toNG I)}
    (e : ∀ t, (show VI PGL (MayGamma.toNG I) from v) (eSucc n t) = (show VI PGL (MayGamma.toNG I) from w) (eSucc n t)) :
    v = w := by
  funext s
  obtain ⟨t, rfl⟩ := (eSucc n).surjective s
  exact e t

theorem continuous_obG' : Continuous (obG' I S) := by
  refine continuous_to_sob fun s => ?_
  have h1 : Continuous fun w : (∀ t, (rigidFam n (Iv I) (Sv S)).X t) =>
      (fun t => ofT (Iv I t) (w t).1 : ∀ t : Fin n, SphX ((MayGamma.toNG I) (eSucc n t))) :=
    continuous_pi fun t => (continuous_ofT _).comp (continuous_subtype_val.comp (continuous_apply t))
  have h2 := (Homeomorph.piCongrLeft (Y := fun s : {t : Fin (n + 1) // t ≠ 0} => SphX ((MayGamma.toNG I) s))
    (eSucc n)).continuous.comp h1
  exact (continuous_apply s).comp h2

theorem continuous_labG' : Continuous (labG' I S) := by
  refine continuous_toKPi _ fun s => ?_
  exact (continuous_apply s).comp (Homeomorph.piCongrLeft (Y := fun s : {t : Fin (n + 1) // t ≠ 0} =>
    MatrixUnits ((MayGamma.toNG I) s)) (eSucc n)).continuous

lemma obG'_act (w : ∀ t, (rigidFam n (Iv I) (Sv S)).X t) (g : ∀ t, (rigidFam n (Iv I) (Sv S)).G t) :
    obG' I S ((rigidFam n (Iv I) (Sv S)).piβ.act w g) =
      (singAction PGL (MayGamma.toNG I)).act (obG' I S w) (labG' I S g) := by
  refine obG'_ext I fun t => ?_
  rw [obG'_apply]
  change ofT _ ((sphGL _).act (w t).1 (g t)) = actX _ _
  refine (ofT_actX _ _ _).trans ?_
  rw [obG'_apply, labG'_apply]

instance instCgMorBarGL : UCompactlyGeneratedSpace.{0} (barG I S).Mor := (barG I S).cgMor

/-- **The inverse comparison functor** `B(X_S^I, GL^I) → 𝒞_I^S(PGL)`. -/
def psiG' : KArrowFunctor (barG I S) (singRigidK PGL (MayGamma.toNG I) S) where
  obMap w := ⟨obG' I S w, obG'_mem I S w⟩
  morMap z := ⟨show SOb PGL (MayGamma.toNG I) × MI PGL (MayGamma.toNG I) from
      (obG' I S (show (∀ t, (rigidFam n (Iv I) (Sv S)).X t) × (∀ t, (rigidFam n (Iv I) (Sv S)).G t) from z).1,
        labG' I S (show (∀ t, (rigidFam n (Iv I) (Sv S)).X t) × (∀ t, (rigidFam n (Iv I) (Sv S)).G t) from z).2),
    obG'_mem I S _, by
      exact (singReset_act S _ _).trans (congrArg (fun v => (singAction PGL (MayGamma.toNG I)).act v _)
        (obG'_mem I S _))⟩
  continuous_obMap := (continuous_obG' I S).subtype_mk _
  continuous_morMap := by
    have hz : Continuous fun z : (barG I S).Mor =>
        (show (∀ t, (rigidFam n (Iv I) (Sv S)).X t) × (∀ t, (rigidFam n (Iv I) (Sv S)).G t) from z) :=
      continuous_kspace_val
    have h : Continuous fun z : (barG I S).Mor => (show (singK PGL (MayGamma.toNG I)).Mor from
        (show SOb PGL (MayGamma.toNG I) × MI PGL (MayGamma.toNG I) from
          (obG' I S (show (∀ t, (rigidFam n (Iv I) (Sv S)).X t) × (∀ t, (rigidFam n (Iv I) (Sv S)).G t) from z).1,
            labG' I S (show (∀ t, (rigidFam n (Iv I) (Sv S)).X t) × (∀ t, (rigidFam n (Iv I) (Sv S)).G t) from z).2))) :=
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (barG I S).Mor
        (SOb PGL (MayGamma.toNG I) × MI PGL (MayGamma.toNG I)) _).1
        (((continuous_obG' I S).comp (continuous_fst.comp hz)).prodMk ((continuous_labG' I S).comp
          (continuous_snd.comp hz)))
    exact h.subtype_mk _
  src_morMap _ := rfl
  tgt_morMap z := Subtype.ext (obG'_act I S _ _).symm
  morMap_ident w := Subtype.ext (Prod.ext rfl (labG'_ext I fun t => labG'_apply I S _ t))
  morMap_comp f g h := Subtype.ext (Prod.ext rfl (labG'_ext I fun t =>
    (labG'_apply I S _ t).trans (congrArg₂ (· * ·) (labG'_apply I S _ t).symm (labG'_apply I S _ t).symm)))

end StableAdams.ConnectiveComplexKTheory.GammaBar
