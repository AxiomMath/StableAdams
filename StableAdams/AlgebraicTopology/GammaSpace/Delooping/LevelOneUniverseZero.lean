module

public import StableAdams.AlgebraicTopology.GammaSpace.Delooping.TwoShiftIdentity
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The swap `τ` and the comparison `ν` of the bar construction

For a Γ-space `A`:

* `tauB_tauB`, `isIso_tauB`: the swap `τ : ∇(B_A)₁ → ∇(B_A)₁` is an involution, hence an
  isomorphism; `tauB_base`: its realization fixes the base point;
* `isIso_nuB`: the level-one comparison `ν : ∇A₁ → ∇(B_A)₀` is an isomorphism;
* `shiftNat_unitG_oneIso`: `u_A` at `𝟏 ∧ -` is `u_A` under `oneIso`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory
open scoped unitInterval

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.DeloopingAssemblyMap

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum
  StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification

variable (A : GammaSpace.{u})

/-! ### The swap and the comparison `ν` are isomorphisms -/

lemma tauB_tauB : tauB A ≫ tauB A = 𝟙 _ := by
  ext K y
  exact (GammaSpace.act_comp A _ _ K y).symm.trans
    ((congrArg (fun f => A.act f K y) (FinPt.braid _ _).hom_inv_id).trans (GammaSpace.act_id A K y))

instance isIso_tauB : IsIso (tauB A) := ⟨⟨tauB A, tauB_tauB A, tauB_tauB A⟩⟩

lemma tauB_base : SSet.toTop.map (tauB A) (b1 (Bar A)) = b1 (Bar A) := by
  change SSet.toTop.map (tauB A) (SSet.toTop.map (basepoint ((Bar A).nablaLevel 1))
    (stdSimplexHomeo 0 default)) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  apply toTop_map_const_eq_realBase
  intro K a
  change A.act _ K ((basepoint ((Bar A).nablaLevel 1)).app K a) = _
  exact GammaSpace.act_point A _ K

instance isIso_nuB : IsIso (nuB A) :=
  Iso.isIso_hom (toSSet.mapIso (ComponentMonoidGroupCompletion.nablaOneIso A).symm ≪≫
    toSSet.mapIso (Bar A).nablaZeroIso.symm)

/-! ### The unit at `𝟏 ∧ -` -/

/-- `u_{A}` at `𝟏 ∧ -` is `u_A` under `oneIso`. -/
lemma shiftNat_unitG_oneIso :
    shiftNat (unitG A) (FinPt.of 1) ≫ (ComponentMonoidGroupCompletion.oneIso (GAs A)).hom =
      (ComponentMonoidGroupCompletion.oneIso A).hom ≫ unitG A :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => ((unitG A).hom.naturality _).symm))

end StableAdams.GammaSpaceHomotopyTheory.DeloopingAssemblyMap
