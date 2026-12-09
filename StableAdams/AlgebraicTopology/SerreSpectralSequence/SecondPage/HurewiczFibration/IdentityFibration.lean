module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.HurewiczFibration.HomologyTransport
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FiberTransport.IdentityFibration
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.HurewiczFibration.IdentityFibration

/-!
# The augmentation of the fibres of the identity fibration

Over the identity fibration `id : B → B` the fibre over `b` is a single point, so `H_0` of a fibre
is identified with the coefficient module `M` by the augmentation `H_0(F_b; M) ⟶ M`, and this
identification is natural for every map between two fibres.  In particular the augmentations form a
family of maps out of the homology of the fibres that is compatible with every transport.

## Main definitions and results

* `homology₀ε_naturality_of_connected`: the augmentation `H_0(X; A) ⟶ A` of a connected simplicial
  set is natural for maps out of a connected simplicial set, in every universe.
* `idFiberAug`: the augmentation `H_0(F_b; M) ⟶ M` of the one point fibre `F_b` of the identity
  fibration over `b`; it is an isomorphism (`isIso_idFiberAug`).
* `homologyMap_comp_idFiberAug`: every simplicial map between the singular sets of two fibres of
  the identity is compatible with the augmentations.
* `isTransportInvariant_idFiberAug`: the augmentations form a transport invariant family
  (`IsTransportInvariant`) for the identity fibration.
* `isIso_homology₀ε_sing`: the augmentation `H_0(Sing B; M) ≅ M` of a path connected space `B`.
-/

@[expose] public section

open CategoryTheory Limits Simplicial
open StableAdams.EtaleHomotopyType.OddSphere.Fibration

noncomputable section

universe u

namespace StableAdams.EtaleHomotopyType.OddSphere.Serre

open StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.FiberTriv
local notation "Sing" W:max => TopCat.toSSet.obj (TopCat.of W)

section Augmentation

variable {C : Type*} [Category* C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]

/-- **Naturality of the augmentation `H₀(X; A) ⟶ A` of a connected simplicial set**: for a map
`f : X ⟶ Y` with `X` connected, `H₀(f; A)` followed by the augmentation of `Y` is the augmentation
of `X`. -/
theorem homology₀ε_naturality_of_connected {X Y : SSet.{u}} [X.IsConnected] (f : X ⟶ Y) (A : C) :
    SSet.homologyMap f A 0 ≫ Y.homology₀ε A = X.homology₀ε A :=
  homologyMap_comp_homology₀ε_of_isIso A f (Classical.arbitrary _)

end Augmentation

section IdentityFibre

variable {R : Type u} [Ring R] (M : ModuleCat.{u} R) (B : Type u) [TopologicalSpace B]

/-- The augmentation `H_0(Sing (fiber id b); M) ⟶ M` of the one point fibre of `id : B → B` over
`b`. -/
def idFiberAug (b : B) : SSet.homology (Sing (fiber (ContinuousMap.id B) b)) M 0 ⟶ M :=
  SSet.homology₀ε (Sing (fiber (ContinuousMap.id B) b)) M

/-- The augmentation of the one point fibre of the identity fibration is an isomorphism
`H_0(F_b; M) ≅ M`: the fibre is a single point, hence path connected, so its singular set is a
connected simplicial set. -/
instance isIso_idFiberAug (b : B) : IsIso (idFiberAug M B b) :=
  inferInstanceAs (IsIso (SSet.homology₀ε (Sing (fiber (ContinuousMap.id B) b)) M))

/-- Any simplicial map between the singular sets of two fibres of the identity is compatible with
the augmentations: the source fibre is connected, so the augmentation is natural for the map. -/
theorem homologyMap_comp_idFiberAug {b b' : B}
    (g : Sing (fiber (ContinuousMap.id B) b) ⟶ Sing (fiber (ContinuousMap.id B) b')) :
    SSet.homologyMap g M 0 ≫ idFiberAug M B b' = idFiberAug M B b :=
  homology₀ε_naturality_of_connected g M

/-- The augmentations form a transport invariant family for the identity fibration: transport along
a path induces a map between one point fibres, which commutes with the augmentations onto `M`. -/
theorem isTransportInvariant_idFiberAug :
    IsTransportInvariant M (idLifting B) 0 (idFiberAug M B) :=
  fun _ => homologyMap_comp_idFiberAug M B _

/-- The augmentation `H_0(Sing B; M) ⟶ M` of the singular set of a path connected space is an
isomorphism (`H_0(B; M) ≅ M`). -/
instance isIso_homology₀ε_sing [PathConnectedSpace B] :
    IsIso (SSet.homology₀ε (Sing B) M) :=
  inferInstance

end IdentityFibre

end StableAdams.EtaleHomotopyType.OddSphere.Serre
