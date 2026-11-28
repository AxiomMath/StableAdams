module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.BGLHomology
public import StableAdams.AlgebraicTopology.KTheory.Connective.LevelOne.Stabilization
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.BGLToTelescope
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The localizing action on the frame and unitary-bar terms is the actual prepend-unit stabilization

* `sigmaShift f : ∐ Xₙ → ∐ Xₙ`, a summandwise map raising the index by one;
* `stabSig = sigmaShift (stabAct n).singNerveMap : ∐ W_n → ∐ W_n`, the actual prepend-unit map on frames;
* **`rightM_stab`**: `stabSig ≫ rightM = rightM ≫ Sing(shiftT)` (from `rightLeg_stab`);
* **`conj_lineAct_eq_stab`**: the line action transported to `H_q(∐ W_n)` is `H_q(stabSig)`;
* **`seqData_frameStab`**: the unit `frameUnitH q : H_q(∐ W_n) → H_q(T)` satisfies the
  sequential-colimit conditions `SeqData` for `H_q(stabSig)` and the line on `H_q(T)`;
* `stabU = sigmaShift (singBar sU)`; **`leftSig_stab`**: `stabSig ≫ leftSig = leftSig ≫ stabU`
  (`bundleProj_stab`);
* **`seqData_unitU`**: so does `unitU q : H_q(∐ singBar U(n)) → H_q(T)` (through the zigzag), for
  `H_q(stabU)`.
-/

open CategoryTheory Limits Polynomial Module Simplicial StableAdams.SectionedFibrationClassification

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- A summandwise map raising the index by one. -/
def sigmaShift {X : ℕ → SSet.{0}} (f : ∀ n, X n ⟶ X (n + 1)) : sigmaSSet X ⟶ sigmaSSet X where
  app K := TypeCat.ofHom fun p => ⟨p.1 + 1, (f p.1).app K p.2⟩
  naturality K L θ := by
    ext ⟨n, x⟩
    change (⟨n + 1, (f n).app L ((X n).map θ x)⟩ : (sigmaSSet X).obj L) = ⟨n + 1, (X (n + 1)).map θ ((f n).app K x)⟩
    rw [NatTrans.naturality_apply]

theorem sigmaShift_app {X : ℕ → SSet.{0}} (f : ∀ n, X n ⟶ X (n + 1)) (K : SimplexCategoryᵒᵖ) (n : ℕ)
    (x : (X n).obj K) : (sigmaShift f).app K ⟨n, x⟩ = ⟨n + 1, (f n).app K x⟩ := rfl

/-- **The prepend-unit stabilization on `∐ W_n`.** -/
noncomputable def stabSig : WSig ⟶ WSig := sigmaShift fun n => (stabAct n).singNerveMap

theorem rightM_stab : stabSig ≫ rightM = rightM ≫ TopCat.toSSet.map (TopCat.ofHom (shItC 1)) := by
  ext K ⟨n, x⟩
  have h := congrArg (fun φ => (TopCat.toSSetObjEquiv _ K) (φ.app K x)) (rightLeg_stab n)
  apply (TopCat.toSSetObjEquiv (TopCat.of MSig) K).injective
  refine ContinuousMap.ext fun t => ?_
  have ht := congrArg (fun g : C(_, Ginf (n + 1)) => g t) h
  exact congrArg (Sigma.mk (n + 1)) ht

/-- `H_q(stabSig)`. -/
noncomputable def stabWH (q : ℕ) : HW q →ₗ[ℤ] HW q := (SSet.homologyMap stabSig (ModuleCat.of ℤ ℤ) q).hom

/-- **The transported line action on `H_q(∐ W_n)` is `H_q` of the actual stabilization.** -/
theorem conj_lineAct_eq_stab (q : ℕ) : (eWM q).symm.conj (lineActH q) = stabWH q := by
  apply LinearMap.ext
  intro x
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.symm_apply_eq]
  change (hZ q lineSumC).hom ((SSet.homologyMap rightM (ModuleCat.of ℤ ℤ) q).hom x) =
    (SSet.homologyMap rightM (ModuleCat.of ℤ ℤ) q).hom ((SSet.homologyMap stabSig (ModuleCat.of ℤ ℤ) q).hom x)
  rw [← hZ_shift]
  change (SSet.homologyMap rightM (ModuleCat.of ℤ ℤ) q ≫
      SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (shItC 1))) (ModuleCat.of ℤ ℤ) q).hom x =
    (SSet.homologyMap stabSig (ModuleCat.of ℤ ℤ) q ≫ SSet.homologyMap rightM (ModuleCat.of ℤ ℤ) q).hom x
  rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp, rightM_stab]

theorem seqData_frameStab (q : ℕ) : SeqData (stabWH q) (lineTelH q) (frameUnitH q) := by
  have h := (seqData_unitH q).transportEquiv (eWM q)
  rw [conj_lineAct_eq_stab] at h
  exact h

/-! ### The unitary-bar term and `jMap` -/

/-- **Prepend-unit on `∐ singBar U(n)`.** -/
noncomputable def stabU : sigmaSSet (fun n => singBar (UG (Fin n))) ⟶ sigmaSSet (fun n => singBar (UG (Fin n))) :=
  sigmaShift fun n => singBarMap (sU n) (continuous_sU n)

theorem leftSig_stab : stabSig ≫ leftSig = leftSig ≫ stabU := by
  ext K ⟨n, x⟩
  exact congrArg (Sigma.mk (n + 1)) (congrArg (fun φ => φ.app K x) (bundleProj_stab n))

/-- `H_q(∐ singBar U(n); ℤ)`. -/
abbrev HU (q : ℕ) : Type :=
  ((sigmaSSet (fun n => singBar (UG (Fin n)))).homology (ModuleCat.of ℤ ℤ) q : ModuleCat.{0} ℤ)

instance isIso_hZ_leftSig (q : ℕ) : IsIso (SSet.homologyMap leftSig (ModuleCat.of ℤ ℤ) q) :=
  isIso_hZmap_of_weak leftSig bglTelZigzag.2.2.1 q

/-- `H_q(∐ W_n) ≃ H_q(∐ singBar U(n))`. -/
noncomputable def eWU (q : ℕ) : HW q ≃ₗ[ℤ] HU q :=
  (asIso (SSet.homologyMap leftSig (ModuleCat.of ℤ ℤ) q)).toLinearEquiv

/-- `H_q(stabU)`. -/
noncomputable def stabUH (q : ℕ) : HU q →ₗ[ℤ] HU q := (SSet.homologyMap stabU (ModuleCat.of ℤ ℤ) q).hom

theorem conj_stab_eq_stabU (q : ℕ) : (eWU q).conj (stabWH q) = stabUH q := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := (eWU q).surjective y
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  change (SSet.homologyMap stabSig (ModuleCat.of ℤ ℤ) q ≫ SSet.homologyMap leftSig (ModuleCat.of ℤ ℤ) q).hom x =
    (SSet.homologyMap leftSig (ModuleCat.of ℤ ℤ) q ≫ SSet.homologyMap stabU (ModuleCat.of ℤ ℤ) q).hom x
  rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp, leftSig_stab]

/-- The induced map `H_q(∐ singBar U(n)) → H_q(T)` through the zigzag. -/
noncomputable def unitU (q : ℕ) : HU q →ₗ[ℤ] HT q := frameUnitH q ∘ₗ (eWU q).symm.toLinearMap

theorem seqData_unitU (q : ℕ) : SeqData (stabUH q) (lineTelH q) (unitU q) := by
  have h := (seqData_frameStab q).transportEquiv (eWU q).symm
  rw [LinearEquiv.symm_symm, conj_stab_eq_stabU] at h
  exact h

end StableAdams.ConnectiveComplexKTheory.KGeom
