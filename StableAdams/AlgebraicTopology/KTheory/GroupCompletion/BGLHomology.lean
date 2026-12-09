module

public import StableAdams.AlgebraicTopology.KTheory.Connective.LevelOne.Zigzag
public import StableAdams.AlgebraicTopology.KTheory.Connective.OrthogonalProjectionLevelOne
public import StableAdams.Algebra.Module.LocalizedModule.SequentialColimit
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeLocalization
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.BGLToTelescope
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Integral homology of the frame-bundle middle term and the colimit conditions of the unit

Along the right leg of the zigzag
`BGL^top(ℂ)(𝟏) ≅ ∐ singBar GL_n ← ∐ singBar U(n) ← ∐ W_n → ∐ Sing G∞(n) ≅ Sing M`:

* `isIso_hZmap_of_weak`: a weak equivalence induces an iso on `H_q(-; ℤ)` (Kan–Quillen weak
  equivalences are integral quasi-isomorphisms,
  `StableAdams.ArithmeticFractureSquare.SimplicialModel.simplicial_weak_equivalences_induce_homology_isomorphisms`);
* `SeqData`, `SeqData.transportEquiv`, `SeqData.isLocalizedModule`: the three colimit conditions on
  a triple `(φ, ψ, u)` move along linear equivalences and make the intertwiner of `u` a localization
  at the powers of `X`; `seqData_unitH`: they hold for the unit `unitH q` with the line actions
  `lineActH q` and `lineTelH q`;
* `rightM : ∐ W_n → Sing M` and `eWM q : H_q(∐ W_n) ≃ H_q(Sing M)` (right leg);
* `frameUnitH q : H_q(∐ W_n) → H_q(T)`, the unit on the frame-bundle term.
-/

open CategoryTheory Limits Polynomial Module StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- **Weak equivalences induce integral homology isomorphisms.** -/
theorem isIso_hZmap_of_weak {X Y : SSet.{0}} (f : X ⟶ Y) (hf : SSetW.IsWeakEquivalence f) (q : ℕ) :
    IsIso (SSet.homologyMap f (ModuleCat.of ℤ ℤ) q) := by
  have := StableAdams.ArithmeticFractureSquare.SimplicialModel.simplicial_weak_equivalences_induce_homology_isomorphisms ℤ f hf
  exact (quasiIsoAt_iff_isIso_homologyMap _ q).1 inferInstance

/-- The three colimit conditions. -/
def SeqData {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : M →ₗ[R] M) (ψ : N →ₗ[R] N) (u : M →ₗ[R] N) : Prop :=
  u ∘ₗ φ = ψ ∘ₗ u ∧ Function.Bijective ψ ∧ (∀ y, ∃ k x, (ψ ^ k) y = u x) ∧
    ∀ x x', u x = u x' → ∃ k, (φ ^ k) x = (φ ^ k) x'

section
variable {R M M' N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup N] [Module R N]

theorem conj_symm_pow_apply (e : M' ≃ₗ[R] M) (φ : M →ₗ[R] M) (k : ℕ) (x : M') :
    ((e.symm.conj φ) ^ k) x = e.symm ((φ ^ k) (e x)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply, LinearEquiv.conj_apply_apply]
    simp

/-- **Transport of the colimit conditions** along `e : M' ≃ M`. -/
theorem SeqData.transportEquiv {φ : M →ₗ[R] M} {ψ : N →ₗ[R] N} {u : M →ₗ[R] N} (h : SeqData φ ψ u)
    (e : M' ≃ₗ[R] M) : SeqData (e.symm.conj φ) ψ (u ∘ₗ e.toLinearMap) := by
  obtain ⟨hu, hψ, hs, hi⟩ := h
  refine ⟨?_, hψ, fun y => ?_, fun x x' hx => ?_⟩
  · apply LinearMap.ext
    intro x
    have := LinearMap.congr_fun hu (e x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply] at this ⊢
    exact this
  · obtain ⟨k, x, hx⟩ := hs y
    exact ⟨k, e.symm x, by simp [hx]⟩
  · obtain ⟨k, hk⟩ := hi (e x) (e x') hx
    exact ⟨k, by rw [conj_symm_pow_apply, conj_symm_pow_apply, hk]⟩

theorem SeqData.isLocalizedModule {φ : M →ₗ[R] M} {ψ : N →ₗ[R] N} {u : M →ₗ[R] N} (h : SeqData φ ψ u) :
    IsLocalizedModule (Submonoid.powers (X : R[X])) (SeqLoc.intertwineX u h.1) :=
  SeqLoc.isLocalizedModule_X u h.1 h.2.1 h.2.2.1 h.2.2.2
end

/-- The colimit conditions for `jT : M → T`. -/
theorem seqData_unitH (q : ℕ) : SeqData (lineActH q) (lineTelH q) (unitH q) :=
  ⟨unitH_comm q, lineTelH_bijective q, unitH_surj q, unitH_eq q⟩

/-! ### The right leg -/

/-- `∐ W_n → Sing M`. -/
noncomputable def rightM : WSig ⟶ TopCat.toSSet.obj (TopCat.of MSig) :=
  rightSig ≫ sigmaSing (fun n => TopCat.of (Ginf n))

instance isIso_hZ_rightM (q : ℕ) : IsIso (SSet.homologyMap rightM (ModuleCat.of ℤ ℤ) q) := by
  have := isIso_hZmap_of_weak rightSig bglTelZigzag.2.2.2.1 q
  unfold rightM
  rw [SSet.homologyMap_comp]
  infer_instance

/-- `H_q(∐ W_n; ℤ)`. -/
abbrev HW (q : ℕ) : Type := (WSig.homology (ModuleCat.of ℤ ℤ) q : ModuleCat.{0} ℤ)

/-- `H_q(BGL^top(ℂ)(𝟏); ℤ)`. -/
abbrev HB (q : ℕ) : Type :=
  ((PtSSet.toSSet.obj (BGLnat.obj.obj (FinPt.of 1))).homology (ModuleCat.of ℤ ℤ) q : ModuleCat.{0} ℤ)

/-- `H_q(∐ W_n) ≃ H_q(Sing M)`. -/
noncomputable def eWM (q : ℕ) : HW q ≃ₗ[ℤ] HM q :=
  (asIso (SSet.homologyMap rightM (ModuleCat.of ℤ ℤ) q)).toLinearEquiv

/-- The unit on the frame-bundle term, `H_q(sigTel ∘ rightSig)`. -/
noncomputable def frameUnitH (q : ℕ) : HW q →ₗ[ℤ] HT q := unitH q ∘ₗ (eWM q).toLinearMap

end StableAdams.ConnectiveComplexKTheory.KGeom
