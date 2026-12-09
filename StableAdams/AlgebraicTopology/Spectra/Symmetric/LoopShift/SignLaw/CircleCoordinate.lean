module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.SignLaw.RealizedStructureMap
public import StableAdams.Topology.Homotopy.HomotopyGroup.SphereTranspositionReflection
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized circle coordinate of the retained structure maps

The realized circle coordinate `circR u` of `realStruct_native` (the realized
`ptCircleToSph1 ∘ quot` applied to `u ∈ I`, in the native sphere `C_t^{∧1}`) is the native class of `u`:

* **`circR_eq`**: `circR u = cubeQ (fun _ => u) = powMk (fun _ => [u])`;
* **`circR_symm`**: `circR (1 - u) = reflC 0 (circR u)`: reversing the retained loop coordinate is the
  reflection of the native circle coordinate.
-/

open CategoryTheory Opposite Simplicial Topology

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.CircR

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RealizedSmashPower StableAdams.SectionedFibrationClassification.TopSp
open StableAdams.ConnectiveComplexKTheory.SymStab.RealFreeStruct StableAdams.ConnectiveComplexKTheory.SymStab.SphereRot
open StableAdams.ConnectiveComplexKTheory.SymStab.ReflSwap

/-- **The realized circle coordinate is the native class of `u`.** -/
theorem circR_eq (u : unitInterval) : circR u = cubeQ (fun _ : Fin 1 => u) := by
  obtain ⟨m, s, t, hs⟩ := exists_simplex (Spectrum.intervalHomeo.{0} u)
  have hu : Spectrum.intervalHomeo.{0}.symm (simplex s t) = u := by
    rw [hs, Homeomorph.symm_apply_apply]
  unfold circR
  rw [← hs, simplex_naturality, simplex_naturality, simplex_naturality]
  erw [portSphereLevelHomeo_simplex_mk]
  change powMk _ = powMk _
  congr 1
  funext i
  have h1 := circleRealHomeoU_zero_S1
    (SSet.toTop.map SymSp.circleIsoSSet.inv (simplex (CircleQuotient.quot.app (op ⦋m⦌) s) t))
  rw [← TopCat.comp_app, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    TopCat.id_app, simplex_naturality] at h1
  have h2 := circleRealHomeoU_quot.{0} (simplex s t)
  rw [simplex_naturality, hu] at h2
  exact h1.symm.trans h2

/-- **Reversing the loop coordinate reflects the native circle coordinate.** -/
theorem circR_symm (u : unitInterval) :
    circR (unitInterval.symm u) = reflC (0 : Fin 1) (circR u) := by
  rw [circR_eq, circR_eq]
  change _ = reflQ 0 (cubeQ _)
  rw [reflQ_cubeQ]
  congr 1
  funext i
  fin_cases i
  simp [reflY]

/-! ### Reflection through the ordered concatenation -/

/-- The ordered insertion `C_t^{∧1} ∧ C_t^{∧n} → C_t^{∧(n+1)}` of the native structure maps
(Topology `nativeSeqStructure_gen`). -/
def insMap (n : ℕ) (c : powObj Cir (Fin 1)) (d : powObj Cir (Fin n)) : powObj Cir (Fin (n + 1)) :=
  TopSp.powReindex PtCGWH.circle (SymSp.ordCast n).toEquiv
    (StableAdams.SectionedFibrationClassification.SphereConcatenationCoherence.nativeAppend 1 n (PtCGWH.sm c d))

lemma ordCast_toEquiv (n : ℕ) : (SymSp.ordCast n).toEquiv = finCongr (Nat.add_comm 1 n) := rfl

lemma insMap_cubeQ (n : ℕ) (y1 : Fin 1 → unitInterval) (y : Fin n → unitInterval) :
    insMap n (cubeQ y1) (powMk (fun k => cmk (y k))) =
      cubeQ ((Sum.elim y1 y) ∘ finSumFinEquiv.symm ∘ (finCongr (Nat.add_comm 1 n)).symm) := by
  change TopSp.powReindex PtCGWH.circle (SymSp.ordCast n).toEquiv
    (TopSp.powReindex PtCGWH.circle finSumFinEquiv
      (TopSp.powAppend PtCGWH.circle (Fin 1) (Fin n) (PtCGWH.sm (powMk _) (powMk _)))) = _
  rw [powAppend_mk, powReindex_mk, powReindex_mk, ordCast_toEquiv]
  change powMk _ = powMk _
  congr 1
  funext k
  simp only [Function.comp_apply]
  rcases h : finSumFinEquiv.symm ((finCongr (Nat.add_comm 1 n)).symm k) with a | a <;> rfl

lemma sumElim_reflY (n : ℕ) (y1 : Fin 1 → unitInterval) (y : Fin n → unitInterval) :
    (Sum.elim (reflY 0 y1) y) ∘ finSumFinEquiv.symm ∘ (finCongr (Nat.add_comm 1 n)).symm =
      reflY (0 : Fin (n + 1)) ((Sum.elim y1 y) ∘ finSumFinEquiv.symm ∘ (finCongr (Nat.add_comm 1 n)).symm) := by
  funext k
  induction k using Fin.cases with
  | zero =>
    have h0 : (finCongr (Nat.add_comm 1 n)).symm (0 : Fin (n + 1)) = Fin.castAdd n (0 : Fin 1) :=
      Fin.ext rfl
    have e0 : ((Sum.elim y1 y) ∘ finSumFinEquiv.symm ∘ (finCongr (Nat.add_comm 1 n)).symm) 0 = y1 0 := by
      rw [Function.comp_apply, Function.comp_apply, h0, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]
    rw [Function.comp_apply, Function.comp_apply, h0, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]
    unfold reflY
    rw [Function.update_self, Function.update_self, e0]
  | succ j =>
    have h1 : (finCongr (Nat.add_comm 1 n)).symm (Fin.succ j) = Fin.natAdd 1 j :=
      Fin.ext (by rw [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_succ, Fin.val_natAdd,
        Nat.add_comm])
    have hne : (Fin.succ j : Fin (n + 1)) ≠ 0 := Fin.succ_ne_zero j
    rw [Function.comp_apply, Function.comp_apply, h1, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]
    unfold reflY
    rw [Function.update_of_ne hne, Function.comp_apply, Function.comp_apply, h1,
      finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]

/-- **Reflecting the inserted circle coordinate is reflecting coordinate `0` of the output.** -/
theorem insMap_refl (n : ℕ) (c : powObj Cir (Fin 1)) (d : powObj Cir (Fin n)) :
    insMap n (reflC 0 c) d = reflC (0 : Fin (n + 1)) (insMap n c d) := by
  obtain ⟨y1, rfl⟩ := cubeQ_surjective c
  induction d using pow_ind with
  | hpt =>
    have hp : ∀ c' : powObj Cir (Fin 1), insMap n c' (powObj Cir (Fin n)).pt =
        (powObj Cir (Fin (n + 1))).pt := fun c' => by
      unfold insMap
      rw [PtCGWH.mk_pt_right]
      exact (congrArg _ (PtCGWH.map_pt' _)).trans (PtCGWH.map_pt' _)
    rw [hp, hp]
    exact (reflC_pt (0 : Fin (n + 1))).symm
  | hmk x =>
    have hx : x = fun k => cmk (Function.surjInv cmk_surjective (x k)) :=
      funext fun k => (Function.surjInv_eq cmk_surjective (x k)).symm
    rw [hx]
    change insMap n (reflQ 0 (cubeQ y1)) _ = reflQ (0 : Fin (n + 1)) (insMap n (cubeQ y1) _)
    rw [reflQ_cubeQ, insMap_cubeQ, insMap_cubeQ, reflQ_cubeQ, sumElim_reflY]

end StableAdams.ConnectiveComplexKTheory.SymStab.CircR
