module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.QuillenTheorem.HomologyComparison
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homology comparison `H_q(Tel) → H_q(B_sing 𝒯)` and the factorization of `sCompare` through `𝒯`

Integral homology, every degree `q`.

* **`seqDesc`** (generic): if `u : M → N` presents `N` as the sequential colimit of `M →φ M →φ ⋯`
  (`SeqData φ ψ u`), every cocone of legs `L k : M → P` with `L k = L (k+1) ∘ φ` descends to a unique linear map
  `N → P` (**`seqDesc_spec`**: `seqDesc y = L k x` whenever `ψ^k y = u x`; **`seqDesc_unique`**). No line action on
  `P` is needed;
* **`tDesc q : H_q(Sing T) → H_q(B_sing 𝒯)`**: the descent of the stage legs `H(stageT k)` along the
  presentation `uLineLoc` of `H_q(T)`. **`sDesc q : H_q(Sing T) → H_q(B_sing S⁻¹𝒰)`** is the same for `H(stageF k)`;
* **`tValH_tDesc`**: `H(𝒯 ⊂ S⁻¹𝒰) ∘ tDesc = sDesc`;
* **`sDesc_eq`**: `sDesc` is the underlying map of the canonical `ℤ[X]`-comparison `sCompare`. Hence
  **`sCompare_bijective_iff`**: `sCompare q` is bijective iff `sDesc q` is;
* **`sQuillen_of_tel`**: localization for `S⁻¹𝒰` in degree `q` follows from bijectivity of `tDesc q`
  (Quillen for the telescope subcategory) and of `H_q(B_sing 𝒯) → H_q(B_sing S⁻¹𝒰)`.
-/

noncomputable section

open CategoryTheory Limits Polynomial Module StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

/-! ### Descent along a sequential colimit -/

section Generic

variable {R : Type} [CommRing R] {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {φ : M →ₗ[R] M} {ψ : N →ₗ[R] N} {u : M →ₗ[R] N} (hS : SeqData φ ψ u)
  (L : ℕ → M →ₗ[R] P) (hL : ∀ k, L k = L (k + 1) ∘ₗ φ)

include hL in
theorem legs_pow (k j : ℕ) (x : M) : L k x = L (k + j) ((φ ^ j) x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [ih, hL (k + j), LinearMap.comp_apply, pow_succ', Module.End.mul_apply]
    rfl

include hS in
theorem pow_shift {y : N} {k : ℕ} {x : M} (h : (ψ ^ k) y = u x) (j : ℕ) :
    (ψ ^ (k + j)) y = u ((φ ^ j) x) := by
  rw [add_comm, pow_add, Module.End.mul_apply, h, SeqLoc.u_pow_apply u hS.1]

include hS hL in
theorem seqDesc_wd {y : N} {k j : ℕ} {x x' : M} (h1 : (ψ ^ k) y = u x) (h2 : (ψ ^ j) y = u x') :
    L k x = L j x' := by
  have e1 := pow_shift hS h1 j
  have e2 := pow_shift hS h2 k
  rw [Nat.add_comm j k] at e2
  obtain ⟨m, hm⟩ := hS.2.2.2 _ _ (e1.symm.trans e2)
  rw [legs_pow L hL k j x, legs_pow L hL j k x', legs_pow L hL (k + j) m, legs_pow L hL (j + k) m, Nat.add_comm j k,
    hm]

/-- The descended function. -/
def seqDescFun (y : N) : P :=
  L (Classical.choose (hS.2.2.1 y)) (Classical.choose (Classical.choose_spec (hS.2.2.1 y)))

include hL in
theorem seqDescFun_spec {y : N} {k : ℕ} {x : M} (h : (ψ ^ k) y = u x) : seqDescFun hS L y = L k x :=
  seqDesc_wd hS L hL (Classical.choose_spec (Classical.choose_spec (hS.2.2.1 y))) h

/-- **Descent of a cocone along a sequential colimit.** -/
def seqDesc : N →ₗ[R] P where
  toFun := seqDescFun hS L
  map_add' y y' := by
    obtain ⟨k, x, hx⟩ := hS.2.2.1 y
    obtain ⟨j, x', hx'⟩ := hS.2.2.1 y'
    have h1 := pow_shift hS hx j
    have h2 := pow_shift hS hx' k
    rw [Nat.add_comm j k] at h2
    have h : (ψ ^ (k + j)) (y + y') = u ((φ ^ j) x + (φ ^ k) x') := by rw [map_add, map_add, h1, h2]
    rw [seqDescFun_spec hS L hL h, seqDescFun_spec hS L hL h1, seqDescFun_spec hS L hL h2, map_add]
  map_smul' c y := by
    obtain ⟨k, x, hx⟩ := hS.2.2.1 y
    have h : (ψ ^ k) (c • y) = u (c • x) := by rw [map_smul, map_smul, hx]
    rw [seqDescFun_spec hS L hL h, seqDescFun_spec hS L hL hx, map_smul, RingHom.id_apply]

theorem seqDesc_spec {y : N} {k : ℕ} {x : M} (h : (ψ ^ k) y = u x) : seqDesc hS L hL y = L k x :=
  seqDescFun_spec hS L hL h

theorem seqDesc_u (x : M) : seqDesc hS L hL (u x) = L 0 x := seqDesc_spec hS L hL rfl

/-- **Uniqueness of the descent.** -/
theorem seqDesc_unique (g : N →ₗ[R] P) (hg : ∀ y k x, (ψ ^ k) y = u x → g y = L k x) : g = seqDesc hS L hL := by
  ext y
  obtain ⟨k, x, hx⟩ := hS.2.2.1 y
  rw [hg y k x hx, seqDesc_spec hS L hL hx]

end Generic

/-! ### The stage legs -/

/-- Integral homology of `B_sing 𝒯`. -/
abbrev HTc (q : ℕ) : ModuleCat ℤ := telCat.singNerve.homology (ModuleCat.of ℤ ℤ) q

/-- The `k`-th stage leg into `H_q(B_sing 𝒯)`. -/
def tLeg (q k : ℕ) : HU q →ₗ[ℤ] HTc q := (SSet.homologyMap (stageT k).singNerveMap (ModuleCat.of ℤ ℤ) q).hom

/-- The `k`-th stage leg into `H_q(B_sing S⁻¹𝒰)`. -/
def sLeg (q k : ℕ) : HU q →ₗ[ℤ] HS q := (SSet.homologyMap (stageF k).singNerveMap (ModuleCat.of ℤ ℤ) q).hom

/-- `H_q` of the inclusion `𝒯 ⊂ S⁻¹𝒰`. -/
def tValH (q : ℕ) : HTc q →ₗ[ℤ] HS q := (SSet.homologyMap telValF.singNerveMap (ModuleCat.of ℤ ℤ) q).hom

theorem tLeg_succ (q k : ℕ) : tLeg q k = tLeg q (k + 1) ∘ₗ uLineHq q := by
  have e := SSet.Homotopy.congr_homologyMap (stageHomotopyT k) (ModuleCat.of ℤ ℤ) q
  rw [ContArrowFunctor.singNerveMap_comp, SSet.homologyMap_comp] at e
  exact congrArg ModuleCat.Hom.hom e

theorem sLeg_succ (q k : ℕ) : sLeg q k = sLeg q (k + 1) ∘ₗ uLineHq q :=
  congrArg ModuleCat.Hom.hom (homologyMap_stage_succ (ModuleCat.of ℤ ℤ) k q)

theorem tValH_tLeg (q k : ℕ) : tValH q ∘ₗ tLeg q k = sLeg q k := by
  have e := congrArg (fun Φ => SSet.homologyMap (ContArrowFunctor.singNerveMap Φ) (ModuleCat.of ℤ ℤ) q)
    (stageT_comp k)
  simp only [ContArrowFunctor.singNerveMap_comp, SSet.homologyMap_comp] at e
  exact congrArg ModuleCat.Hom.hom e

/-! ### The comparisons -/

/-- **The homology comparison `H_q(Sing T) → H_q(B_sing 𝒯)`.** -/
def tDesc (q : ℕ) : HT q →ₗ[ℤ] HTc q := seqDesc (seqData_uLine q) (tLeg q) (tLeg_succ q)

/-- **The homology comparison `H_q(Sing T) → H_q(B_sing S⁻¹𝒰)`, in colimit form.** -/
def sDesc (q : ℕ) : HT q →ₗ[ℤ] HS q := seqDesc (seqData_uLine q) (sLeg q) (sLeg_succ q)

theorem tDesc_spec (q : ℕ) {y : HT q} {k : ℕ} {x : HU q} (h : (lineTelH q ^ k) y = uLineLoc q x) :
    tDesc q y = tLeg q k x := seqDesc_spec _ _ _ h

theorem sDesc_spec (q : ℕ) {y : HT q} {k : ℕ} {x : HU q} (h : (lineTelH q ^ k) y = uLineLoc q x) :
    sDesc q y = sLeg q k x := seqDesc_spec _ _ _ h

/-- **`tDesc` extends the zeroth stage.** -/
theorem tDesc_unit (q : ℕ) (x : HU q) : tDesc q (uLineLoc q x) = tLeg q 0 x := seqDesc_u _ _ _ x

/-- **`sCompare` factors through `𝒯`**, in colimit form. -/
theorem tValH_tDesc (q : ℕ) : tValH q ∘ₗ tDesc q = sDesc q :=
  seqDesc_unique _ _ _ _ fun y k x h => by
    rw [LinearMap.comp_apply, tDesc_spec q h, ← LinearMap.comp_apply, tValH_tLeg]

/-! ### Identification with the canonical comparison -/

theorem sLeg_zero (q : ℕ) : sLeg q 0 = sUnitH q := by
  unfold sLeg sUnitH
  rw [stageF_zero]

theorem sLine_sLeg_succ (q k : ℕ) : sLineH q ∘ₗ sLeg q (k + 1) = sLeg q k := by
  have e1 := homologyMap_stage_succ' (ModuleCat.of ℤ ℤ) k q
  have e2 := SSet.Homotopy.congr_homologyMap lineHomotopy_right (ModuleCat.of ℤ ℤ) q
  rw [SSet.homologyMap_id, SSet.homologyMap_comp] at e2
  have e : SSet.homologyMap (stageF (k + 1)).singNerveMap (ModuleCat.of ℤ ℤ) q ≫
      SSet.homologyMap (trF (1, 0)).singNerveMap (ModuleCat.of ℤ ℤ) q =
        SSet.homologyMap (stageF k).singNerveMap (ModuleCat.of ℤ ℤ) q := by
    rw [e1, Category.assoc, ← e2, Category.comp_id]
  exact congrArg ModuleCat.Hom.hom e

theorem sLine_pow_sLeg (q k : ℕ) (x : HU q) : (sLineH q ^ k) (sLeg q k x) = sUnitH q x := by
  induction k with
  | zero => rw [pow_zero, Module.End.one_apply, sLeg_zero]
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ← LinearMap.comp_apply (sLineH q), sLine_sLeg_succ, ih]

/-- **`sDesc` is the canonical comparison `sCompare`.** -/
theorem sDesc_eq (q : ℕ) (y : HT q) :
    AEval'.of (sLineH q) (sDesc q y) = sCompare q (AEval'.of (lineTelH q) y) := by
  obtain ⟨k, x, hx⟩ := (seqData_uLine q).2.2.1 y
  rw [sDesc_spec q hx]
  obtain ⟨z, hz⟩ := (AEval'.of (sLineH q)).surjective (sCompare q (AEval'.of (lineTelH q) y))
  rw [← hz]
  congr 1
  have h1 : (X ^ k : ℤ[X]) • sCompare q (AEval'.of (lineTelH q) y) = AEval'.of (sLineH q) (sUnitH q x) := by
    rw [← map_smul, SeqLoc.X_pow_smul_of', hx, sCompare_of]
  rw [← hz, SeqLoc.X_pow_smul_of'] at h1
  have h2 := (AEval'.of (sLineH q)).injective h1
  rw [← sLine_pow_sLeg q k x] at h2
  rw [Module.End.pow_apply, Module.End.pow_apply] at h2
  exact ((sLineH_bijective q).iterate k).1 h2.symm

theorem sCompare_coe (q : ℕ) :
    ⇑(sCompare q) = AEval'.of (sLineH q) ∘ sDesc q ∘ (AEval'.of (lineTelH q)).symm := by
  funext m
  obtain ⟨y, rfl⟩ := (AEval'.of (lineTelH q)).surjective m
  simp only [Function.comp_apply, LinearEquiv.symm_apply_apply]
  exact (sDesc_eq q y).symm

/-- **The canonical comparison is bijective iff its colimit form is.** -/
theorem sCompare_bijective_iff (q : ℕ) : Function.Bijective (sCompare q) ↔ Function.Bijective (sDesc q) := by
  rw [sCompare_coe]
  constructor
  · intro h
    have := (AEval'.of (sLineH q)).symm.bijective.comp (h.comp (AEval'.of (lineTelH q)).bijective)
    convert this using 1
    funext y
    simp
  · intro h
    exact (AEval'.of (sLineH q)).bijective.comp (h.comp (AEval'.of (lineTelH q)).symm.bijective)

/-! ### Reductions -/

/-- **Quillen for `S⁻¹𝒰` from Quillen for `𝒯` and the inclusion.** -/
theorem sQuillen_of_tel (q : ℕ) (ht : Function.Bijective (tDesc q)) (hv : Function.Bijective (tValH q)) :
    IsLocalizedModule (Submonoid.powers (X : ℤ[X])) (sUnitX q) := by
  refine (sQuillen_iff_bijective q).2 ((sCompare_bijective_iff q).2 ?_)
  rw [← tValH_tDesc, LinearMap.coe_comp]
  exact hv.comp ht

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
