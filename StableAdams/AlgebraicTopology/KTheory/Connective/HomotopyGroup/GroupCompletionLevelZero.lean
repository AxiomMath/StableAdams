module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Recognition.StableHomotopyGroupIso
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.OmegaSpectrum
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Recognition.Reduction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `π_q(kuGeom)` is the level-zero homotopy group of the group completion `sku`

* `isIso_stableDiagram_succ`, **`omegaStableIso`**: for an `Ω`-spectrum `E` the stable diagram `k ↦ π_{s₀+k+2}|E_{n₀+k}|`
  has invertible transitions (`RelativeCategoryHammocks.bijective_suspMap`), so its first group *is* `π_q^{seq} E`;
* **`sku_isOmegaSpectrum`**: `sku = ∇(sGamma)` is an `Ω`-spectrum (Segal delooping
  `GrouplikeOmegaSpectrum.nabla_isOmegaSpectrum_of_grouplike` with `sGamma_isSpecial`, `sSp_grouplike`);
* **`kuStableIso q : π_q(kuGeom) ≅ π_{s₀+2}(|sku_{n₀}|)`** through the unit `sUnitSpec`
  (`stableGroupIso`, from `sUnitSpec_isStableWeakEquivalence`); for `q = 2` the target is `π₂(|sku₀|, ∗)`
  (`kuStableIso_two_obj`).

This is the first link of the telescope/zeroth-space comparison; the remaining links (`sku₀ ≅ sGamma(𝟏)`,
`frZigzag_weak`, `π_q |Sing Tel| ≅ π_q Tel ≅ K̃(S^q)`) are not proved here.
-/

noncomputable section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

variable {E : Spectrum.{0}}

theorem isIso_stableDiagram_succ (hE : E.IsOmegaSpectrum) (q : ℤ) (k : ℕ) :
    IsIso ((E.stableDiagram q).map (homOfLE (Nat.le_succ k))) := by
  unfold Spectrum.stableDiagram
  erw [Functor.ofSequence_map_homOfLE_succ]
  exact (ConcreteCategory.isIso_iff_bijective _).2
    (RelativeCategoryHammocks.bijective_suspMap hE (stableN0 q + k) (stableS0 q + k + 1))

theorem isIso_stableDiagram_zero (hE : E.IsOmegaSpectrum) (q : ℤ) :
    ∀ k : ℕ, IsIso ((E.stableDiagram q).map (homOfLE (Nat.zero_le k)))
  | 0 => by
    rw [show homOfLE (Nat.zero_le 0) = 𝟙 (0 : ℕ) from rfl, CategoryTheory.Functor.map_id]
    infer_instance
  | k + 1 => by
    have e : homOfLE (Nat.zero_le (k + 1)) = homOfLE (Nat.zero_le k) ≫ homOfLE (Nat.le_succ k) := rfl
    rw [e, Functor.map_comp]
    have := isIso_stableDiagram_zero hE q k
    have := isIso_stableDiagram_succ hE q k
    infer_instance

theorem isEventuallyConstantFrom_zero (hE : E.IsOmegaSpectrum) (q : ℤ) :
    (E.stableDiagram q).IsEventuallyConstantFrom 0 := fun j f => by
  rw [show f = homOfLE (Nat.zero_le j) from rfl]
  exact isIso_stableDiagram_zero hE q j

/-- **For an `Ω`-spectrum the first group of the stable diagram is `π_q^{seq}`.** -/
def omegaStableIso (hE : E.IsOmegaSpectrum) (q : ℤ) :
    (E.stableDiagram q).obj 0 ≅ E.stableHomotopyGroup q :=
  @asIso _ _ _ _ (colimit.ι (E.stableDiagram q) 0)
    ((isEventuallyConstantFrom_zero hE q).isIso_ι_of_isColimit (colimit.isColimit (E.stableDiagram q)))

theorem omegaStableIso_hom (hE : E.IsOmegaSpectrum) (q : ℤ) :
    (omegaStableIso hE q).hom = colimit.ι (E.stableDiagram q) 0 := rfl

/-- **`sku = ∇(sGamma)` is an `Ω`-spectrum** (Segal delooping, grouplike case). -/
theorem sku_isOmegaSpectrum : sku.IsOmegaSpectrum :=
  GrouplikeOmegaSpectrum.nabla_isOmegaSpectrum_of_grouplike sGamma_isSpecial sSp_grouplike

/-- **`π_q(kuGeom) ≅ π_{s₀+2}(|sku_{n₀}|)`** through the actual unit `sUnitSpec`. -/
def kuStableIso (q : ℤ) : kuGeom.stableHomotopyGroup q ≅ (sku.stableDiagram q).obj 0 :=
  stableGroupIso q ≪≫ (omegaStableIso sku_isOmegaSpectrum q).symm

theorem kuStableIso_hom (q : ℤ) :
    (kuStableIso q).hom = Spectrum.stableHomotopyGroupMap sUnitSpec q ≫ (omegaStableIso sku_isOmegaSpectrum q).inv := rfl

/-- For `q = 2`: `π₂(kuGeom) ≅ π₂(|sku₀|, ∗)`. -/
theorem kuStableIso_two_obj :
    (sku.stableDiagram 2).obj 0 = AddCommGrpCat.of (Additive
      (HomotopyGroup (Fin 2) (SSet.toTop.obj (PtSSet.toSSet.obj (sku.E 0))) (sku.rb 0))) := rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
