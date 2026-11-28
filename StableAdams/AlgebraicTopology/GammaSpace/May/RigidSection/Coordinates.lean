module

public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Coordinates
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.Topology.Compactness.CompactlyGenerated.Kification

@[expose] public section

/-!
# The literal restricted inverse-pair coordinates on a rigid section

For continuous fixed-smash action data `P` (no separation, HEP or inversion hypotheses), a finite
linearly ordered pointed set `A`, a grade `I` and a pointed subset `S`, the
`InversePair.fixObHomeomorph` identifies the fixed-record (rigid) objects of the inverse-pair May
category `𝓜_I^±(A)` with the fixed-point subtype of `V_I × H_I^±`. Here that subtype is identified
with the **literal product**
`V_I(S) × H_I^± = (∏_{t ∈ S∖0} V_{I t}) × H_I^±`, k-ified, by inserting the basepoint in every
omitted singleton coordinate (`insertPt`) and restricting (`restrictS`):

* `fixLocusHomeo`: `{c | r_S c = c} ≃ₜ KSpace (V_I(S) × H_I^±)` (the fixed locus is a continuous
  retract, hence compactly generated);
* **`rigidObHomeo S`**: `{a : EnrOb | r_S a = a} ≃ₜ KSpace (V_I(S) × H_I^±)`, with
  `rigidObHomeo_apply` (singleton points on `S`, higher coordinates `h_T = γ_T⁻¹`) and
  `toSp_rigidObHomeo_symm` (omitted singletons are basepoints);
* **`rigidMorHomeo S`**: rigid total arrows `≃ₜ KSpace ((V_I(S) × H_I^±) × (M^I × H_I^±))`, with
  `rigidMor_src`/`rigidMor_tgt`: the target of `((v, h), (g, k))` is `(v g, h k)` (restricted
  action, `rigidAct`); arrow labels keep all `g_t` (also at omitted singletons) and `k`.

The topology is the inverse-pair one (`EnrOb`); this is not a statement about the original
forward-label topology (`FwdOb`), and no forward inversion is used.
-/

noncomputable section

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.FixedSmashData Topology

universe u

namespace StableAdams.ConnectiveComplexKTheory.ForwardMay

variable {P : FixedSmashData.{u}} {A : Type} [DecidableEq A] [LinearOrder A] [Fintype A] {a₀ : A}
  {I : NatGrade A a₀}

variable (P I) in
/-- The singleton indices in `S`. -/
abbrev SIdx (S : RigidSubset A a₀) : Type := {t : {t : A // t ≠ a₀} // (t : A) ∈ S.carrier}

variable (P I) in
/-- `V_I(S) = ∏_{t ∈ S∖0} V_{I t}`. -/
abbrev VS (S : RigidSubset A a₀) : Type u := ∀ s : SIdx S, P.V (I s.1)

variable (P I) in
/-- `H_I^±`, the higher inverse-pair units. -/
abbrev HCoord : Type u := ∀ T : Higher A a₀, UnitsP (P.M (mu I T.1))

variable (P I) in
/-- The literal product `V_I(S) × H_I^±`. -/
abbrev RigidObCoord (S : RigidSubset A a₀) : Type u := VS P I S × HCoord P I

open Classical in
/-- **Basepoint insertion** at the omitted singletons. -/
def insertPt (S : RigidSubset A a₀) (v : VS P I S) : ∀ t : {t : A // t ≠ a₀}, P.V (I t) :=
  fun t => if h : (t : A) ∈ S.carrier then v ⟨t, h⟩ else P.pt (I t)

/-- Restriction to the singletons in `S`. -/
def restrictS (S : RigidSubset A a₀) (v : ∀ t : {t : A // t ≠ a₀}, P.V (I t)) : VS P I S :=
  fun s => v s.1

theorem restrictS_insertPt (S : RigidSubset A a₀) (v : VS P I S) : restrictS S (insertPt S v) = v :=
  funext fun s => by simp [restrictS, insertPt, s.2]

theorem resetSp_insert (S : RigidSubset A a₀) (p : RigidObCoord P I S) :
    resetSp S ((insertPt S p.1, p.2) : ObCoordT P I) = (insertPt S p.1, p.2) := by
  refine Prod.ext (funext fun t => ?_) rfl
  simp only [resetSp, insertPt]
  split_ifs <;> rfl

theorem insertPt_restrictS (S : RigidSubset A a₀) {c : ObCoordT P I} (hc : resetSp S c = c) :
    insertPt S (restrictS S c.1) = c.1 := funext fun t => by
  have h := congrFun (congrArg Prod.fst hc) t
  simp only [resetSp] at h
  simp only [insertPt, restrictS]
  split_ifs with ht
  · rfl
  · rw [ite_eq_right ht] at h; exact h

theorem continuous_insertPt (S : RigidSubset A a₀) : Continuous (insertPt (P := P) (I := I) S) := by
  classical
  refine continuous_pi fun t => ?_
  by_cases h : (t : A) ∈ S.carrier
  · simpa [insertPt, h] using continuous_apply (⟨t, h⟩ : SIdx S)
  · simpa [insertPt, h] using (continuous_const : Continuous fun _ : VS P I S => P.pt (I t))

theorem continuous_resetSp (S : RigidSubset A a₀) : Continuous (resetSp (P := P) (I := I) S) := by
  classical
  refine Continuous.prodMk (continuous_pi fun t => ?_) continuous_snd
  by_cases h : (t : A) ∈ S.carrier
  · exact ((continuous_apply t).comp continuous_fst).congr fun c => by simp [resetSp, h]
  · exact (continuous_const : Continuous fun _ : ObCoordT P I => P.pt (I t)).congr fun c => by
      simp [resetSp, h]

theorem resetSp_idem (S : RigidSubset A a₀) (c : ObCoordT P I) : resetSp S (resetSp S c) = resetSp S c := by
  refine Prod.ext (funext fun t => ?_) rfl
  simp only [resetSp]; split_ifs <;> rfl

variable (P I) in
/-- The fixed locus `{c | r_S c = c} ⊂ V_I × H_I^±`, with the subspace topology of the k-ification. -/
abbrev FixLocus (S : RigidSubset A a₀) : Type u :=
  {c : ObSp P I // resetSp S (show ObCoordT P I from c) = (show ObCoordT P I from c)}

/-- `r_S` on the k-ified coordinate space. -/
def resetK (S : RigidSubset A a₀) : C(ObSp P I, FixLocus P I S) :=
  ⟨fun c => ⟨show ObCoordT P I from resetSp S (show ObCoordT P I from c), resetSp_idem S _⟩,
    (show Continuous fun c : ObSp P I => (show ObSp P I from resetSp S (show ObCoordT P I from c)) from
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (ObSp P I) (ObCoordT P I) _).1
        ((continuous_resetSp S).comp continuous_kspace_val)).subtype_mk _⟩

/-- **The fixed locus is compactly generated**: it is a retract of a k-space. -/
theorem uCG_fixLocus (S : RigidSubset A a₀) : UCompactlyGeneratedSpace.{u} (FixLocus P I S) := by
  have hq : IsQuotientMap (resetK (P := P) (I := I) S) :=
    IsQuotientMap.of_inverse continuous_subtype_val (resetK S).continuous fun c =>
      Subtype.ext c.2
  exact uCompactlyGeneratedSpace_of_coinduced (resetK S).continuous hq.eq_coinduced

/-- **The fixed locus is the literal product** `V_I(S) × H_I^±`, k-ified. -/
def fixLocusHomeo (S : RigidSubset A a₀) : FixLocus P I S ≃ₜ KSpace (RigidObCoord P I S) where
  toFun c := show RigidObCoord P I S from (restrictS S (show ObCoordT P I from c.1).1,
    (show ObCoordT P I from c.1).2)
  invFun p := ⟨show ObCoordT P I from (insertPt S (show RigidObCoord P I S from p).1,
    (show RigidObCoord P I S from p).2), resetSp_insert S _⟩
  left_inv c := Subtype.ext (Prod.ext (insertPt_restrictS S c.2) rfl)
  right_inv p := Prod.ext (restrictS_insertPt S _) rfl
  continuous_toFun := by
    haveI := uCG_fixLocus (P := P) (I := I) S
    refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (FixLocus P I S) (RigidObCoord P I S) _).1 ?_
    have hc : Continuous fun c : FixLocus P I S => (show ObCoordT P I from c.1) :=
      continuous_kspace_val.comp continuous_subtype_val
    exact (continuous_pi fun s => (continuous_apply s.1).comp (continuous_fst.comp hc)).prodMk
      (continuous_snd.comp hc)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (RigidObCoord P I S)) (ObCoordT P I) _).1
      (((continuous_insertPt S).comp (continuous_fst.comp continuous_kspace_val)).prodMk
        (continuous_snd.comp continuous_kspace_val))

variable (P I) in
/-- **The restricted inverse-pair coordinate homeomorphism on objects**:
`Ob 𝓜_I^{±,S}(A) ≃ₜ V_I(S) × H_I^±`. -/
def rigidObHomeo (S : RigidSubset A a₀) :
    {a : EnrOb P I // resetEnr S a = a} ≃ₜ KSpace (RigidObCoord P I S) :=
  (fixObHomeomorph P I S).trans (fixLocusHomeo S)

/-- The coordinates: singleton points on `S` and the higher units `h_T = γ_T⁻¹`. -/
theorem rigidObHomeo_apply (S : RigidSubset A a₀) (a : {a : EnrOb P I // resetEnr S a = a}) :
    (show RigidObCoord P I S from rigidObHomeo P I S a) =
      (restrictS S (vcoord (show FwdOb P I from a.1)), fun T => show UnitsP _ from
        hcoord (show FwdOb P I from a.1) T) := rfl

/-- **Omitted singleton coordinates are inserted as basepoints.** -/
theorem toSp_rigidObHomeo_symm (S : RigidSubset A a₀) (p : KSpace (RigidObCoord P I S)) :
    (show ObCoordT P I from toSp ((rigidObHomeo P I S).symm p).1) =
      (insertPt S (show RigidObCoord P I S from p).1, (show RigidObCoord P I S from p).2) :=
  (obHomeomorph P I).apply_symm_apply _

/-! ### Arrows -/

variable (P I) in
/-- Rigid total arrows: arrows with an `S`-rigid source. -/
abbrev RigidMor (S : RigidSubset A a₀) : Type u := {f : EnrMor P I // resetEnr S (enrSrc f) = enrSrc f}

variable (P I) in
/-- The arrow coordinate product `(V_I(S) × H_I^±) × (M^I × H_I^±)`. -/
abbrev RigidMorCoord (S : RigidSubset A a₀) : Type u := RigidObCoord P I S × LabCoordT P I

/-- The restricted action `(v, h)(g, k) = (v g, h k)` on `V_I(S) × H_I^±`. -/
def rigidAct (S : RigidSubset A a₀) (p : RigidObCoord P I S) (x : LabCoordT P I) : RigidObCoord P I S :=
  (fun s => P.act _ (p.1 s) (x.1 s.1), fun T => p.2 T * x.2 T)

theorem actSp_insert (S : RigidSubset A a₀) (p : RigidObCoord P I S) (x : LabCoordT P I) :
    actSp ((insertPt S p.1, p.2) : ObCoordT P I) x =
      (insertPt S (rigidAct S p x).1, (rigidAct S p x).2) := by
  refine Prod.ext (funext fun t => ?_) rfl
  simp only [actSp, actV, insertPt, rigidAct]
  split_ifs
  · rfl
  · exact P.act_pt _ _

variable (P I) in
/-- The fixed locus of arrow coordinates. -/
abbrev FixMorLocus (S : RigidSubset A a₀) : Type u :=
  {x : MorSp P I // resetSp S (show ObCoordT P I × LabCoordT P I from x).1 =
    (show ObCoordT P I × LabCoordT P I from x).1}

/-- `r_S` on arrow coordinates. -/
def resetMorK (S : RigidSubset A a₀) : C(MorSp P I, FixMorLocus P I S) :=
  ⟨fun x => ⟨show ObCoordT P I × LabCoordT P I from
      (resetSp S (show ObCoordT P I × LabCoordT P I from x).1, (show ObCoordT P I × LabCoordT P I from x).2),
      resetSp_idem S _⟩,
    (show Continuous fun x : MorSp P I => (show MorSp P I from
        ((resetSp S (show ObCoordT P I × LabCoordT P I from x).1, (show ObCoordT P I × LabCoordT P I from x).2) :
          ObCoordT P I × LabCoordT P I)) from
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (MorSp P I) (ObCoordT P I × LabCoordT P I) _).1
        ((((continuous_resetSp S).comp continuous_fst).prodMk continuous_snd).comp
          continuous_kspace_val)).subtype_mk _⟩

theorem uCG_fixMorLocus (S : RigidSubset A a₀) : UCompactlyGeneratedSpace.{u} (FixMorLocus P I S) := by
  have hq : IsQuotientMap (resetMorK (P := P) (I := I) S) :=
    IsQuotientMap.of_inverse continuous_subtype_val (resetMorK S).continuous fun x =>
      Subtype.ext (Prod.ext x.2 rfl)
  exact uCompactlyGeneratedSpace_of_coinduced (resetMorK S).continuous hq.eq_coinduced

/-- The arrow fixed locus is the literal product. -/
def fixMorLocusHomeo (S : RigidSubset A a₀) : FixMorLocus P I S ≃ₜ KSpace (RigidMorCoord P I S) where
  toFun x := show RigidMorCoord P I S from
    ((restrictS S (show ObCoordT P I × LabCoordT P I from x.1).1.1,
      (show ObCoordT P I × LabCoordT P I from x.1).1.2), (show ObCoordT P I × LabCoordT P I from x.1).2)
  invFun p := ⟨show ObCoordT P I × LabCoordT P I from
    ((insertPt S (show RigidMorCoord P I S from p).1.1, (show RigidMorCoord P I S from p).1.2),
      (show RigidMorCoord P I S from p).2), resetSp_insert S _⟩
  left_inv x := Subtype.ext (Prod.ext (Prod.ext (insertPt_restrictS S x.2) rfl) rfl)
  right_inv p := Prod.ext (Prod.ext (restrictS_insertPt S _) rfl) rfl
  continuous_toFun := by
    haveI := uCG_fixMorLocus (P := P) (I := I) S
    refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (FixMorLocus P I S) (RigidMorCoord P I S) _).1 ?_
    have hc : Continuous fun x : FixMorLocus P I S => (show ObCoordT P I × LabCoordT P I from x.1) :=
      continuous_kspace_val.comp continuous_subtype_val
    exact ((continuous_pi fun s => (continuous_apply s.1).comp (continuous_fst.comp
      (continuous_fst.comp hc))).prodMk (continuous_snd.comp (continuous_fst.comp hc))).prodMk
        (continuous_snd.comp hc)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (RigidMorCoord P I S))
      (ObCoordT P I × LabCoordT P I) _).1 ?_
    have hc : Continuous fun p : KSpace (RigidMorCoord P I S) => (show RigidMorCoord P I S from p) :=
      continuous_kspace_val
    exact (((continuous_insertPt S).comp (continuous_fst.comp (continuous_fst.comp hc))).prodMk
      (continuous_snd.comp (continuous_fst.comp hc))).prodMk (continuous_snd.comp hc)

theorem rigidMor_iff (S : RigidSubset A a₀) (f : EnrMor P I) :
    resetEnr S (enrSrc f) = enrSrc f ↔
      resetSp S (show ObCoordT P I × LabCoordT P I from toMorSp f).1 =
        (show ObCoordT P I × LabCoordT P I from toMorSp f).1 :=
  fixed_iff_coords S (enrSrc f)

variable (P I) in
/-- **The restricted inverse-pair coordinate homeomorphism on total arrows**:
`Mor 𝓜_I^{±,S}(A) ≃ₜ (V_I(S) × H_I^±) × (M^I × H_I^±)`. -/
def rigidMorHomeo (S : RigidSubset A a₀) : RigidMor P I S ≃ₜ KSpace (RigidMorCoord P I S) :=
  ((morHomeomorph P I).subtype fun f => rigidMor_iff S f).trans (fixMorLocusHomeo S)

/-- The source of a rigid arrow in coordinates. -/
theorem rigidMor_src (S : RigidSubset A a₀) (f : RigidMor P I S) :
    (show RigidMorCoord P I S from rigidMorHomeo P I S f).1 =
      (show RigidObCoord P I S from rigidObHomeo P I S ⟨enrSrc f.1, f.2⟩) := rfl

/-- **The target of a rigid arrow is the restricted action** `(v g, h k)`. -/
theorem rigidMor_tgt (S : RigidSubset A a₀) (f : RigidMor P I S)
    (htgt : resetEnr S (enrTgt f.1) = enrTgt f.1) :
    (show RigidObCoord P I S from rigidObHomeo P I S ⟨enrTgt f.1, htgt⟩) =
      rigidAct S (show RigidMorCoord P I S from rigidMorHomeo P I S f).1
        (show RigidMorCoord P I S from rigidMorHomeo P I S f).2 := by
  have h := toSp_enrTgt (P := P) (I := I) f.1
  have hs : (show ObCoordT P I from toSp (enrSrc f.1)) =
      (insertPt S (show RigidMorCoord P I S from rigidMorHomeo P I S f).1.1,
        (show RigidMorCoord P I S from rigidMorHomeo P I S f).1.2) :=
    Prod.ext (insertPt_restrictS S ((fixed_iff_coords S _).1 f.2)).symm rfl
  change (restrictS S (show ObCoordT P I from toSp (enrTgt f.1)).1,
    (show ObCoordT P I from toSp (enrTgt f.1)).2) = _
  rw [h, hs, actSp_insert]
  exact Prod.ext (restrictS_insertPt S _) rfl

end StableAdams.ConnectiveComplexKTheory.ForwardMay
