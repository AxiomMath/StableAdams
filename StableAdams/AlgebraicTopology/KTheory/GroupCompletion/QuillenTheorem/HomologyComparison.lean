module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.QuillenTheorem.AppendLine
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.QuillenTheorem.LineAction
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The canonical comparison `H_q(Tel) → H_q(B_sing S⁻¹𝒰)`, in every degree

* `units_of_bijective` (generic): if `ψ` is bijective, every power of `X` acts invertibly on `AEval' ψ`;
* **`sCompare q : AEval' (lineTelH q) →ₗ[ℤ[X]] AEval' (sLineH q)`**: the unique `ℤ[X]`-linear map, i.e. intertwining the
  Tel line with the `S⁻¹𝒰` line, with **`sCompare_comp`**: `sCompare ∘ uLineLoc = sUnitH`. It comes from the
  universal property (`IsLocalizedModule.lift`) of the localization `H_q(B_sing 𝒰) → H_q(T)`;
* **`sCompare_of`**: on underlying elements, `sCompare (uLineLoc x) = sUnitH x`;
* **`sQuillen_iff_bijective`**: for every `q`, localization for `S⁻¹𝒰` in degree `q` holds iff
  `sCompare q` is bijective.
-/

noncomputable section

open CategoryTheory Limits Polynomial Module StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

/-- Powers of `X` act invertibly on `AEval' ψ` when `ψ` is bijective. -/
theorem units_of_bijective {N : Type} [AddCommGroup N] [Module ℤ N] (ψ : N →ₗ[ℤ] N) (hψ : Function.Bijective ψ) :
    ∀ x : Submonoid.powers (X : ℤ[X]), IsUnit (algebraMap ℤ[X] (Module.End ℤ[X] (AEval' ψ)) x) := by
  rintro ⟨_, k, rfl⟩
  rw [Module.End.isUnit_iff]
  have : ⇑(algebraMap ℤ[X] (Module.End ℤ[X] (AEval' ψ)) (X ^ k)) =
      AEval'.of ψ ∘ (ψ ^ k) ∘ (AEval'.of ψ).symm := by
    funext m
    obtain ⟨y, rfl⟩ := (AEval'.of ψ).surjective m
    rw [Module.algebraMap_end_apply, SeqLoc.X_pow_smul_of']
    simp only [Function.comp_apply, LinearEquiv.symm_apply_apply]
  rw [this, Module.End.coe_pow]
  exact (AEval'.of ψ).bijective.comp ((hψ.iterate k).comp (AEval'.of ψ).symm.bijective)

theorem seqData_uLine (q : ℕ) : SeqData (uLineH q) (lineTelH q) (uLineLoc q) := seqData_uLineLoc q

/-- The localization `uLineLoc`, with the line written `uLineH`. -/
abbrev uLoc (q : ℕ) : AEval' (uLineH q) →ₗ[ℤ[X]] AEval' (lineTelH q) :=
  SeqLoc.intertwineX (uLineLoc q) (seqData_uLine q).1

instance uLoc_isLocalizedModule (q : ℕ) : IsLocalizedModule (Submonoid.powers (X : ℤ[X])) (uLoc q) :=
  (seqData_uLine q).isLocalizedModule

/-- The `S⁻¹𝒰` homology unit as a map of `ℤ[X]`-modules. -/
abbrev sUnitX (q : ℕ) : AEval' (uLineH q) →ₗ[ℤ[X]] AEval' (sLineH q) := SeqLoc.intertwineX (sUnitH q) (sUnitH_comm q)

/-- **The canonical comparison** `H_q(T) → H_q(B_sing S⁻¹𝒰)`. -/
def sCompare (q : ℕ) : AEval' (lineTelH q) →ₗ[ℤ[X]] AEval' (sLineH q) :=
  IsLocalizedModule.lift (Submonoid.powers (X : ℤ[X])) (uLoc q) (sUnitX q)
    (units_of_bijective (sLineH q) (sLineH_bijective q))

/-- **The comparison extends the unit**: `sCompare ∘ uLineLoc = sUnitH`. -/
theorem sCompare_comp (q : ℕ) : sCompare q ∘ₗ uLoc q = sUnitX q :=
  IsLocalizedModule.lift_comp _ _ _ _

theorem sCompare_of (q : ℕ) (x) :
    sCompare q (AEval'.of (lineTelH q) (uLineLoc q x)) = AEval'.of (sLineH q) (sUnitH q x) := by
  have h := LinearMap.congr_fun (sCompare_comp q) (AEval'.of (uLineH q) x)
  rw [LinearMap.comp_apply, SeqLoc.intertwineX_of, SeqLoc.intertwineX_of] at h
  exact h

/-- **theorem for `S⁻¹𝒰` in degree `q` is the bijectivity of the canonical comparison.** -/
theorem sQuillen_iff_bijective (q : ℕ) :
    IsLocalizedModule (Submonoid.powers (X : ℤ[X])) (sUnitX q) ↔ Function.Bijective (sCompare q) := by
  constructor
  · intro hS
    let back : AEval' (sLineH q) →ₗ[ℤ[X]] AEval' (lineTelH q) :=
      IsLocalizedModule.lift (Submonoid.powers (X : ℤ[X])) (sUnitX q) (uLoc q)
        (IsLocalizedModule.map_units (uLoc q))
    have hback : back ∘ₗ sUnitX q = uLoc q := IsLocalizedModule.lift_comp _ _ _ _
    have h1 : back ∘ₗ sCompare q = LinearMap.id := by
      have e1 := IsLocalizedModule.lift_unique (Submonoid.powers (X : ℤ[X])) (uLoc q) (uLoc q)
        (IsLocalizedModule.map_units (uLoc q)) (back ∘ₗ sCompare q)
        (by rw [LinearMap.comp_assoc, sCompare_comp, hback])
      have e2 := IsLocalizedModule.lift_unique (Submonoid.powers (X : ℤ[X])) (uLoc q) (uLoc q)
        (IsLocalizedModule.map_units (uLoc q)) LinearMap.id (LinearMap.id_comp _)
      exact e1.symm.trans e2
    have h2 : sCompare q ∘ₗ back = LinearMap.id := by
      have e1 := IsLocalizedModule.lift_unique (Submonoid.powers (X : ℤ[X])) (sUnitX q) (sUnitX q)
        (IsLocalizedModule.map_units (sUnitX q)) (sCompare q ∘ₗ back)
        (by rw [LinearMap.comp_assoc, hback, sCompare_comp])
      have e2 := IsLocalizedModule.lift_unique (Submonoid.powers (X : ℤ[X])) (sUnitX q) (sUnitX q)
        (IsLocalizedModule.map_units (sUnitX q)) LinearMap.id (LinearMap.id_comp _)
      exact e1.symm.trans e2
    exact ⟨fun a b hab => by
        have := congrArg back hab
        simpa using (LinearMap.congr_fun h1 a).symm.trans (this.trans (LinearMap.congr_fun h1 b)),
      fun y => ⟨back y, LinearMap.congr_fun h2 y⟩⟩
  · intro hb
    rw [← sCompare_comp]
    exact (IsLocalizedModule.comp_iff_of_bijective_left (Submonoid.powers (X : ℤ[X])) (sCompare q) hb).2 inferInstance

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
