module

public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.RigidSection
public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.CoefficientForgetting
public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.RigidSections.ForgettingHomotopyCartesian
import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CorrectedMap.KContinuous
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.PasteWeakEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.RigidSections.CoordinateRestriction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The literal coefficient-forgetting squares `J^±` and `J` at every rigid section

For a rigid subset `S` with zero section `0 = {a₀}`:

* `zeroR`, `ptIns`: basepoint insertion `B(H_I^±, M^I × H_I^±, *) → B(V_I(T) × H_I^±, M^I × H_I^±, *)`; at the zero
  section it is inverse to the projection (`V_I(0)` is a point), so `zeroCoord = ptIns ⋙ rigidCoordF 0` identifies
  `B(H_I^±, M^I × H_I^±, *)` with the actual zero section `𝓜_I^{±,0}(A)` (`isWeak_zeroCoord`);
* `zero_square`: `rigCoordF S ⋙ rigMapE (retr) = proj ⋙ zeroCoord` (strictly, before any derived fibre);
* **`jpm_square_hc`**: for every equivariant coefficient map `c : Y → *`, the square
  `diag Sing B(V_I(S) × H_I^±, M^I × H_I^±, Y) → B_sing 𝓜_I^{±,S}(A)` (forget `c`, then the literal coordinate
  identification) over the same at the zero section, vertical maps the projection and the actual rigid structure map
  `rigMapE (retr)`, is homotopy cartesian;
* **`j_square_hc`**: pasted with the actual forgetful comparison `w` (`WS`, weak at every rigid section), the square into
  the unchanged original forward May rigid sections is homotopy cartesian.
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.PrincipalizationUnitCorrection
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections (Vec RS zeroRS zeroRS_le RigSObj)

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

section Generic

variable (P : FixedSmashData.{u}) {A : Type} [DecidableEq A] [LinearOrder A] [Fintype A] {a₀ : A}
  (I : NatGrade A a₀)

variable (a₀) in
/-- The zero rigid subset `{a₀}`. -/
def zeroR : RigidSubset A a₀ := ⟨{a₀}, Finset.mem_singleton_self _⟩

/-- The basepoint of `V_I(T)`. -/
def ptVS (T : RigidSubset A a₀) : VS P I T := fun _ => P.pt _

/-- The point-coefficient bar of the higher factor. -/
abbrev highPtBar : KArrowCat.{u} := (higherAct P I).twoSidedCat (pointAction (LabCoordT P I))

omit [Fintype A] in
theorem rigidAct_pt (T : RigidSubset A a₀) (k : HighU P I) (x : LabCoordT P I) :
    rigidAct T ((ptVS P I T, k) : RigidObCoord P I T) x = (ptVS P I T, (higherAct P I).act k x) :=
  Prod.ext (funext fun _ => P.act_pt _ _) rfl

/-- **Basepoint insertion** `k ↦ (∗, k)`. -/
def ptIns (T : RigidSubset A a₀) : KArrowFunctor (highPtBar P I) (rigidPtBar P I T) where
  obMap o := show RigidObCoord P I T × PUnit.{u + 1} from
    ((ptVS P I T, (show HighU P I × PUnit.{u + 1} from o).1), PUnit.unit)
  morMap m := show RigidObCoord P I T × (LabCoordT P I × PUnit.{u + 1}) from
    ((ptVS P I T, (show HighU P I × (LabCoordT P I × PUnit.{u + 1}) from m).1),
      (show HighU P I × (LabCoordT P I × PUnit.{u + 1}) from m).2.1, PUnit.unit)
  continuous_obMap := (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (HighU P I × PUnit.{u + 1}))
    (RigidObCoord P I T × PUnit.{u + 1}) _).1
    ((continuous_const.prodMk (continuous_fst.comp continuous_kspace_val)).prodMk continuous_const)
  continuous_morMap := (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff
    (KSpace (HighU P I × (LabCoordT P I × PUnit.{u + 1})))
    (RigidObCoord P I T × (LabCoordT P I × PUnit.{u + 1})) _).1
    ((continuous_const.prodMk (continuous_fst.comp continuous_kspace_val)).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_kspace_val)).prodMk continuous_const))
  src_morMap _ := rfl
  tgt_morMap m := by
    change ((rigidAct T ((ptVS P I T, (show HighU P I × (LabCoordT P I × PUnit.{u + 1}) from m).1) :
      RigidObCoord P I T) (show HighU P I × (LabCoordT P I × PUnit.{u + 1}) from m).2.1, PUnit.unit) :
        RigidObCoord P I T × PUnit.{u + 1}) = _
    rw [rigidAct_pt]; rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

omit [DecidableEq A] [LinearOrder A] [Fintype A] in
theorem vs_zero_subsingleton (v w : VS P I (zeroR a₀)) : v = w := by
  funext s
  exact absurd (Finset.mem_singleton.1 s.2) s.1.2

/-- The projection of the zero point-coefficient bar to the higher bar. -/
abbrev zeroProj : KArrowFunctor (rigidPtBar P I (zeroR a₀)) (highPtBar P I) :=
  (KB.kExtraProj (β := pointAction (LabCoordT P I)) (rigid_hα P I (zeroR a₀))).functor

theorem ptIns_zeroProj : (ptIns P I (zeroR a₀)).comp (zeroProj P I) = KArrowFunctor.id _ := rfl

theorem zeroProj_ptIns : (zeroProj P I).comp (ptIns P I (zeroR a₀)) = KArrowFunctor.id _ := by
  refine KCK.KCorrK.functor_ext (funext fun o => ?_) (funext fun m => ?_)
  · exact Prod.ext (Prod.ext (vs_zero_subsingleton P I _ _) rfl) rfl
  · exact Prod.ext (Prod.ext (vs_zero_subsingleton P I _ _) rfl) rfl

theorem isWeak_ptIns_zero : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (ptIns P I (zeroR a₀)).singNerveMap := by
  have h1 : (ptIns P I (zeroR a₀)).singNerveMap ≫ (zeroProj P I).singNerveMap = 𝟙 _ := by
    rw [← KArrowFunctor.singNerveMap_comp, ptIns_zeroProj, KArrowFunctor.singNerveMap_id]
  have h2 : (zeroProj P I).singNerveMap ≫ (ptIns P I (zeroR a₀)).singNerveMap = 𝟙 _ := by
    rw [← KArrowFunctor.singNerveMap_comp, zeroProj_ptIns, KArrowFunctor.singNerveMap_id]
  have : IsIso (ptIns P I (zeroR a₀)).singNerveMap := ⟨⟨_, h1, h2⟩⟩
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _

/-- **The higher bar is the actual zero section** `B(H_I^±, M^I × H_I^±, *) ≅ 𝓜_I^{±,0}(A)`. -/
abbrev zeroCoord : KArrowFunctor (highPtBar P I) (rigidK P I (zeroR a₀)) :=
  (ptIns P I (zeroR a₀)).comp (rigCoordF P I (zeroR a₀))

theorem isWeak_zeroCoord : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (zeroCoord P I (a₀ := a₀)).singNerveMap := by
  rw [KArrowFunctor.singNerveMap_comp]
  exact (isWeak_ptIns_zero P I).comp (isWeak_rigCoordF P I (zeroR a₀))

omit [DecidableEq A] [LinearOrder A] [Fintype A] in
theorem zero_le (S : RigidSubset A a₀) : (zeroR a₀).carrier ⊆ S.carrier :=
  Finset.singleton_subset_iff.2 S.base_mem

/-- **The zero-section square of the coordinate identification.** -/
theorem zero_square (S : RigidSubset A a₀) :
    (rigCoordF P I S).comp (rigMapE P I (RigidSubset.retr (zero_le S))) =
      (KB.kExtraProj (β := pointAction (LabCoordT P I)) (rigid_hα P I S)).functor.comp (zeroCoord P I) := by
  rw [rigCoord_retr]
  have e : restrBar P I (zero_le S) =
      (KB.kExtraProj (β := pointAction (LabCoordT P I)) (rigid_hα P I S)).functor.comp (ptIns P I (zeroR a₀)) := by
    refine KCK.KCorrK.functor_ext (funext fun o => ?_) (funext fun m => ?_)
    · exact Prod.ext (Prod.ext (vs_zero_subsingleton P I _ _) rfl) rfl
    · exact Prod.ext (Prod.ext (vs_zero_subsingleton P I _ _) rfl) rfl
  rw [e]
  rfl

theorem zero_square_sn (S : RigidSubset A a₀) :
    (KB.kExtraProj (β := pointAction (LabCoordT P I)) (rigid_hα P I S)).functor.singNerveMap ≫
        (zeroCoord P I).singNerveMap =
      (rigCoordF P I S).singNerveMap ≫ (rigMapE P I (RigidSubset.retr (zero_le S))).singNerveMap := by
  rw [← KArrowFunctor.singNerveMap_comp, ← KArrowFunctor.singNerveMap_comp, zero_square]

end Generic

section SelfEq

variable (X : SmashPow.PtSSet.{u}) {A : Type} [DecidableEq A] [LinearOrder A] [Fintype A] {a₀ : A}
  (I : NatGrade A a₀) (S : RigidSubset A a₀) {Y : Type u} [TopologicalSpace Y]
  {β : KLeftAction (LabCoordT (selfEqFixedSmash X) I) Y} (c : C(Y, PUnit.{u + 1}))
  (hc : ∀ g y, c (β.act g y) = (pointAction (LabCoordT (selfEqFixedSmash X) I)).act g (c y))

/-- The `J^±` square commutes strictly. -/
theorem jpm_w :
    (KB.kExtraProj (β := β) (rigid_hα (selfEqFixedSmash X) I S)).functor.singNerveMap ≫
        ((KB.kCoefForget (higherAct (selfEqFixedSmash X) I) c hc).functor.singNerveMap ≫
          (zeroCoord (selfEqFixedSmash X) I).singNerveMap) =
      ((KB.kCoefForget (rigidAction (selfEqFixedSmash X) I S) c hc).functor.singNerveMap ≫
        (rigCoordF (selfEqFixedSmash X) I S).singNerveMap) ≫
          (rigMapE (selfEqFixedSmash X) I (RigidSubset.retr (zero_le S))).singNerveMap := by
  rw [← Category.assoc, (KB.kforget_proj_w (rigid_hα (selfEqFixedSmash X) I S) c hc).symm,
    Category.assoc, zero_square_sn, Category.assoc]

/-- **The literal coefficient-forgetting square `J^±` at the rigid section `S` is homotopy cartesian**: forgetting the
coefficient into the actual inverse-pair rigid section `𝓜_I^{±,S}(A)`, over the same at the zero section, with the
projection and the actual rigid structure map `rigMapE (retr)` as vertical maps. -/
theorem jpm_square_hc :
    StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.IsHomotopyCartesian StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact
      ((KB.kCoefForget (higherAct (selfEqFixedSmash X) I) c hc).functor.singNerveMap ≫
        (zeroCoord (selfEqFixedSmash X) I).singNerveMap)
      (rigMapE (selfEqFixedSmash X) I (RigidSubset.retr (zero_le S))).singNerveMap
      (KB.kExtraProj (β := β) (rigid_hα (selfEqFixedSmash X) I S)).functor.singNerveMap
      ((KB.kCoefForget (rigidAction (selfEqFixedSmash X) I S) c hc).functor.singNerveMap ≫
        (rigCoordF (selfEqFixedSmash X) I S).singNerveMap)
      (jpm_w X I S c hc) :=
  hc_paste_weak _ _ _ _ _ _ _ (KB.kforget_proj_w (rigid_hα (selfEqFixedSmash X) I S) c hc).symm
    (zero_square_sn (selfEqFixedSmash X) I S) (rigid_forget_square_hc X I S c hc)
    (isWeak_rigCoordF (selfEqFixedSmash X) I S) (isWeak_zeroCoord (selfEqFixedSmash X) I)

end SelfEq

section Gamma

variable (X : SmashPow.PtSSet.{u}) (n : ℕ) (J : Vec n) (S : RS n) {Y : Type u} [TopologicalSpace Y]
  {β : KLeftAction (LabCoordT (selfEqFixedSmash X) (StableAdams.ConnectiveComplexKTheory.MayGamma.toNG J)) Y} (c : C(Y, PUnit.{u + 1}))
  (hc : ∀ g y, c (β.act g y) = (pointAction (LabCoordT (selfEqFixedSmash X) (StableAdams.ConnectiveComplexKTheory.MayGamma.toNG J))).act g (c y))

/-- **The literal coefficient-forgetting square `J = w ∘ J^±` into the unchanged original forward May rigid sections is
homotopy cartesian** (pasting `jpm_square_hc` with the actual forgetful comparison `w`, weak at every rigid section). -/
theorem j_square_hc :
    StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.IsHomotopyCartesian StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact
      (((KB.kCoefForget (higherAct (selfEqFixedSmash X) (StableAdams.ConnectiveComplexKTheory.MayGamma.toNG J)) c hc).functor.singNerveMap ≫
        (zeroCoord (selfEqFixedSmash X) (StableAdams.ConnectiveComplexKTheory.MayGamma.toNG J)).singNerveMap) ≫
          (rigHomW (selfEqFixedSmash X)).φ n J (zeroRS n))
      (((mayRigSK (selfEqFixedSmash X)).sec n J).map (RigidSubset.retr (zeroRS_le n S)))
      (KB.kExtraProj (β := β) (rigid_hα (selfEqFixedSmash X) (StableAdams.ConnectiveComplexKTheory.MayGamma.toNG J) S)).functor.singNerveMap
      (((KB.kCoefForget (rigidAction (selfEqFixedSmash X) (StableAdams.ConnectiveComplexKTheory.MayGamma.toNG J) S) c hc).functor.singNerveMap ≫
        (rigCoordF (selfEqFixedSmash X) (StableAdams.ConnectiveComplexKTheory.MayGamma.toNG J) S).singNerveMap) ≫ (rigHomW (selfEqFixedSmash X)).φ n J S)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (rigHomW (selfEqFixedSmash X)).φ n J (zeroRS n))
        (jpm_w X (StableAdams.ConnectiveComplexKTheory.MayGamma.toNG J) S c hc)).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) ((rigHomW (selfEqFixedSmash X)).φ_natural n J
            (RigidSubset.retr (zeroRS_le n S)))).trans (Category.assoc _ _ _).symm)))) :=
  hc_paste_weak _ _ _ _ _ _ _ (jpm_w X (StableAdams.ConnectiveComplexKTheory.MayGamma.toNG J) S c hc)
    ((rigHomW (selfEqFixedSmash X)).φ_natural n J (RigidSubset.retr (zeroRS_le n S)))
    (jpm_square_hc X (StableAdams.ConnectiveComplexKTheory.MayGamma.toNG J) S c hc) (rigHomW_weak (selfEqFixedSmash X) n J S)
    (rigHomW_weak (selfEqFixedSmash X) n J (zeroRS n))

end Gamma

section Actual

variable (X : SmashPow.PtSSet.{u}) (n : ℕ) (J : Vec n) (S : RS n) (A : RigSObj.{u})

/-- **The actual `J = w ∘ J^±` square into the unchanged original forward May rigid sections.** -/
theorem actual_j_square_hc :
    StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.IsHomotopyCartesian StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact
      (((KB.kCoefForget (higherAct (selfEqFixedSmash X) (StableAdams.ConnectiveComplexKTheory.MayGamma.toNG J)) (coefToPt X J A) (fun _ _ => rfl)).functor.singNerveMap ≫
        (zeroCoord (selfEqFixedSmash X) (StableAdams.ConnectiveComplexKTheory.MayGamma.toNG J)).singNerveMap) ≫
          (rigHomW (selfEqFixedSmash X)).φ n J (zeroRS n))
      (((mayRigSK (selfEqFixedSmash X)).sec n J).map (RigidSubset.retr (zeroRS_le n S)))
      (KB.kExtraProj (β := coefAct X J A) (rigid_hα (selfEqFixedSmash X) (StableAdams.ConnectiveComplexKTheory.MayGamma.toNG J) S)).functor.singNerveMap
      (((KB.kCoefForget (rigidAction (selfEqFixedSmash X) (StableAdams.ConnectiveComplexKTheory.MayGamma.toNG J) S) (coefToPt X J A) (fun _ _ => rfl)).functor.singNerveMap ≫
        (rigCoordF (selfEqFixedSmash X) (StableAdams.ConnectiveComplexKTheory.MayGamma.toNG J) S).singNerveMap) ≫ (rigHomW (selfEqFixedSmash X)).φ n J S)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (rigHomW (selfEqFixedSmash X)).φ n J (zeroRS n))
        (jpm_w X (StableAdams.ConnectiveComplexKTheory.MayGamma.toNG J) S (β := coefAct X J A) (coefToPt X J A) (fun _ _ => rfl))).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) ((rigHomW (selfEqFixedSmash X)).φ_natural n J
            (RigidSubset.retr (zeroRS_le n S)))).trans (Category.assoc _ _ _).symm)))) :=
  j_square_hc X n J S (β := coefAct X J A) (coefToPt X J A) (fun _ _ => rfl)

end Actual

end StableAdams.SectionedFibrationClassification.CBar
