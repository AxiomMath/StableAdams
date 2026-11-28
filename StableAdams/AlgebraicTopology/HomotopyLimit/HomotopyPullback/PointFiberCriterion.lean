module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Fiber.MappingPathFiber
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.FiberModelInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison
open StableAdams.ArithmeticFractureSquare.CanonicalFibreSource StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u v w z

namespace StableAdams.SectionedFibrationInvariance

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

theorem strict_cartesian_iff
    {E : Type u} {B : Type v} {E' : Type w} {B' : Type z}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace E'] [TopologicalSpace B']
    (p : C(E, B)) (q : C(E', B')) (a : C(E, E')) (g : C(B, B'))
    (hsq : q.comp a = g.comp p)
    (hp : ∀ b, IsWeakHomotopyEquivalence (strictToHofib p b))
    (hq : ∀ b, IsWeakHomotopyEquivalence (strictToHofib q b)) :
    IsOrdHomotopyCartesian p q a g hsq ↔
      ∀ b, IsCubicalWeakEquivalence (strictMapAt p q a g hsq b (g b) rfl) := by
  rw [isOrdHomotopyCartesian_iff]
  apply forall_congr'
  intro b
  rw [← isWeakHomotopyEquivalence_iff_isCubical]
  have he := strictToHofib_square p q a g hsq b (g b) rfl
  have hd : derivedMapAt p q a g hsq b (g b) rfl =
      ordDerivedFibreMap p q a g hsq b := by
    ext x <;> rfl
  rw [hd] at he
  exact (IsWeakHomotopyEquivalence.comp_iff_right (hp b)).symm.trans
    ((congrArg IsWeakHomotopyEquivalence he).to_iff.trans
      (IsWeakHomotopyEquivalence.comp_iff_left (hq (g b))))

theorem simplicial_strict_cartesian_iff
    {E B E' B' : SSet.{u}} (p : E ⟶ B) (q : E' ⟶ B')
    (a : E ⟶ E') (g : B ⟶ B') (hsq : p ≫ g = a ≫ q)
    (hp : ∀ b, IsWeakHomotopyEquivalence (strictToHofib (rz p) b))
    (hq : SSet.modelCategoryQuillen.J.rlp q) :
    ProperModelDerivedPullback.IsHomotopyCartesian ProperModelDerivedPullback.sSetFact g q p a hsq ↔
      ∀ b, IsCubicalWeakEquivalence
        (strictMapAt (rz p) (rz q) (rz a) (rz g) (rz_w p q a g hsq) b (rz g b) rfl) := by
  rw [isHomotopyCartesian_iff_realized]
  exact strict_cartesian_iff _ _ _ _ _ hp
    (isWeakHomotopyEquivalence_fibre_to_hofib (realized_kan_serre q hq))

end StableAdams.SectionedFibrationInvariance
