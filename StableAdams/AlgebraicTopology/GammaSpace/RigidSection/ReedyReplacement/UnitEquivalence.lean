module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.IsReedyReplacement
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.Functor
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.BaseIso
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The universe-polymorphic rigid Reedy replacement and its unit

* **`R_isRigidReedyReplacementU`**: the universe-polymorphic replacement `RF.{u}`, `ηR.{u}`
  satisfies the contract
  `StableAdams.ArithmeticFractureSquare.RigidReedy.IsRigidReedyReplacement` in every universe `u`;
* units are equivalences (`isEquiv_ηR`), `RF` preserves equivalences (`isEquiv_RF_map`, through the
  naturality squares `ηR_φ_square` of the unit on rigid sections), and endomorphisms commute with
  `η` (`ηR_equivariant`).
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr

/-- **The universe-polymorphic replacement satisfies the original contract in every universe.** -/
theorem R_isRigidReedyReplacementU : StableAdams.ArithmeticFractureSquare.RigidReedy.IsRigidReedyReplacement.{u} RF.{u} ηR.{u} :=
  let h := R_isRigidReedyReplacement.{u}
  ⟨h.base_fibrant, h.base_cof, h.base_weak, h.reedy_fibrant, h.reedy_cof, h.reedy_weak, h.proj_fib, h.eta_cof,
    h.eta_weak⟩

theorem isEquiv_ηR (A : RigSObj.{u}) : RigSObj.IsEquiv (ηR.app A) := fun n I S => R_reedy_weak A n I S

theorem ηR_φ_square {A B : RigSObj.{u}} (f : A ⟶ B) (n : ℕ) (I : Vec n) (S : RS n) :
    (show RigSHom A.X B.X from f).φ n I S ≫ (show RigSHom B.X (RF.obj B).X from ηR.app B).φ n I S =
      (show RigSHom A.X (RF.obj A).X from ηR.app A).φ n I S ≫
        (show RigSHom (RF.obj A).X (RF.obj B).X from RF.map f).φ n I S :=
  congrArg (fun h : A ⟶ RF.obj B => (show RigSHom A.X (RF.obj B).X from h).φ n I S) (ηR.naturality f)

/-- **The replacement preserves equivalences.** -/
theorem isEquiv_RF_map {A B : RigSObj.{u}} {f : A ⟶ B} (hf : RigSObj.IsEquiv f) : RigSObj.IsEquiv (RF.map f) :=
  fun n I S => SSetW.IsWeakEquivalence.of_comp_right (isEquiv_ηR A n I S)
    ((ηR_φ_square f n I S) ▸ (hf n I S).comp (isEquiv_ηR B n I S))

/-- **Every endomorphism commutes with the unit.** -/
theorem ηR_equivariant {A : RigSObj.{u}} (ψ : A ⟶ A) : ψ ≫ ηR.app A = ηR.app A ≫ RF.map ψ := ηR.naturality ψ

end StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
