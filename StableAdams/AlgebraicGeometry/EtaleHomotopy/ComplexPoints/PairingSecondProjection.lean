module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.LiftNaturalPairing
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The second-projection law for the completion pairing

For a lax monoidal monad `T` on simplicial sets whose product map is compatible with the second
projection (`pm T X Y ≫ T(snd) = snd`):

* `iterProd_snd`: the iterated products `m^{(r)}` satisfy `m^{(r)} ≫ T^r(snd) = snd`;
* `productMap_snd`: the cosimplicial product map followed by the resolution of `snd` is `snd`;
* `totProdIso_inv_snd`: `(Tot(Z ⊗ W) ≅ Tot Z ⊗ Tot W)⁻¹ ≫ Tot(snd) = snd`.

For the affine monad `A_{ZMod p}` the hypothesis is `Amap_snd_mprod` (`simplicialMonad_pm_snd`), so:

* **`sndCompatible_completion`**:
  `SndCompatibleP (completionFunctor₀ p) (completionNaturalPairing₀ p)`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  Simplicial MonoidalClosed

namespace StableAdams.EtaleHomotopyType

namespace EtaLift

open StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.Affine

section generic

variable (T : Monad SSet.{u}) [T.toFunctor.LaxMonoidal]
  (hT : ∀ X Y : SSet.{u}, pm T X Y ≫ T.map (snd X Y) = snd _ _)

include hT in
lemma iterProd_snd (X Y : SSet.{u}) (r : ℕ) :
    iterProd T X Y r ≫ pwMap T r (snd X Y) = snd _ _ := by
  induction r with
  | zero => exact Category.id_comp _
  | succ r ih =>
    change (pm T _ _ ≫ T.map (iterProd T X Y r)) ≫ T.map (pwMap T r (snd X Y)) = _
    rw [Category.assoc, ← T.map_comp, ih, hT]

variable [NatTrans.IsMonoidal T.η] [NatTrans.IsMonoidal T.μ] in
include hT in
lemma productMap_snd (X Y : SSet.{u}) :
    productMap T X Y ≫ resolutionMap T (snd X Y) = snd _ _ := by
  refine NatTrans.ext (funext fun x => ?_)
  exact iterProd_snd T hT X Y _

end generic

lemma totProdIso_inv_snd (Z W : CosimplicialObject SSet.{u}) :
    (totProdIso Z W).inv ≫ Tot.map (snd Z W) = snd _ _ := by
  refine NatTrans.ext (funext fun r => ?_)
  ext z
  change (lift z.1 z.2 : _ ⟶ Z ⊗ W) ≫ snd Z W = z.2
  exact lift_snd _ _

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
lemma simplicialMonad_pm_snd (X Y : SSet.{0}) :
    pm (simplicialMonad (ZMod p)) X Y ≫ (simplicialMonad (ZMod p)).map (snd X Y) = snd _ _ := by
  ext n ⟨a, b⟩
  exact Amap_snd_mprod a b

/-- **The second-projection law for completion pairing.** -/
theorem sndCompatible_completion :
    SndCompatibleP (completionFunctor₀ p) (completionNaturalPairing₀ p) := fun A B => by
  change (totProdIso _ _).inv ≫ Tot.map (productMap _ A B) ≫
    Tot.map (resolutionMap (simplicialMonad (ZMod p)) (snd A B)) = _
  rw [← Tot.map_comp, productMap_snd _ (simplicialMonad_pm_snd p), totProdIso_inv_snd]
  rfl

end EtaLift

end StableAdams.EtaleHomotopyType
