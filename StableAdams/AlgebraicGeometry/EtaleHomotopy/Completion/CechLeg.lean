module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.SimplicialZigzag
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.SimplicialProMorphism
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.LeftAdjoint
import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.Fibrant
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.WithBaseTerminal
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Čech leg of the completed zigzag is a weak equivalence

For a simplicial scheme `X` with locally noetherian terms, the index functor of the Čech leg,
`G₀ : HRRₚ(X) ⥤ P(X)` (degree-`0` simplicial rigid cover, in the poset model), has a
**right adjoint** `R = withBaseS ∘ rep` (`G₀_unit`, `G₀_counit`): a pointed rigid hypercover `S`
whose degree-`0` covers map to `T` maps uniquely to `withBaseS T`, by
`RigidHypercover.exists_mapOver_withBase`. So every comma category `G₀/T` has the terminal
object `withBaseS T`, and its nerve is contractible. This uses more than initiality of `G₀`
(`cover₀_initial`), which only makes the commas connected.

Consequences, for any coefficient functor `C : SSet.{u} ⥤ SSet.{u}`:

* `cechToMid_isWeakEquivalence`: the Čech leg `cechToMid : ét_C(X) ⟶ midEtC(X)` is a weak
  equivalence, given that anodyne extensions are weak equivalences in `SSet.{u+1}` (proved in
  `StableAdams.GammaSpaceHomotopyTheory.KanQuillen`);
* `etC_kanComplex`: when `C` takes values in Kan complexes, `ét_C(X)` is a Kan complex.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace SimplicialRigidHypercover

variable {Ω : Type u} [Field Ω] {X : SimplicialObject Scheme.{u}} [∀ n, IsLocallyNoetherian (X.obj n)]

instance isThin : Quiver.IsThin (SimplicialRigidHypercover Ω X) := fun _ _ => inferInstance

/-- **`withBaseS T` is terminal over `T`**: a pointed rigid hypercover whose degree-`0` covers map
to `T` maps to `withBaseS T`. -/
def toWithBaseS (S : SimplicialRigidHypercover Ω X) (T : StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover Ω X)
    (h : cover₀.obj S ⟶ T) : S ⟶ withBaseS T :=
  ⟨fun n => RigidHypercover.MapOver.toHom (RigidHypercover.exists_mapOver_withBase (S.pointed n)
    (T.cover n) (StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.ofHom (h.app n))).some⟩

variable (Ω X) in
/-- `withBaseS` as a functor `RC(X) ⥤ HRRₚ(X)`. -/
def withBaseSFunctor : StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover Ω X ⥤ SimplicialRigidHypercover Ω X where
  obj := withBaseS
  map {T T'} f := toWithBaseS (withBaseS T) T' (withBaseSHom T ≫ f)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

end SimplicialRigidHypercover

namespace SimplicialZigzag

open HoLim SimplicialRigidHypercover

variable {Ω : Type u} [Field Ω] {X : SimplicialObject Scheme.{u}} [∀ n, IsLocallyNoetherian (X.obj n)]

variable (Ω X) in
/-- **The right adjoint of `G₀`**: `T ↦ withBaseS (rep T)`. -/
def R₀ : PS Ω X ⥤ SimplicialRigidHypercover Ω X :=
  fromSkeleton _ ⋙ withBaseSFunctor Ω X

variable (Ω X) in
/-- The unit `S ⟶ R₀ (G₀ S)`. -/
def G₀_unit : 𝟭 (SimplicialRigidHypercover Ω X) ⟶ G₀ Ω X ⋙ R₀ Ω X where
  app S := toWithBaseS S _ (rep S).inv
  naturality _ _ _ := Subsingleton.elim _ _

variable (Ω X) in
/-- The counit `G₀ (R₀ T) ⟶ T`. -/
def G₀_counit : R₀ Ω X ⋙ G₀ Ω X ⟶ 𝟭 (PS Ω X) where
  app T := (fromSkeleton _).preimage ((rep ((R₀ Ω X).obj T)).hom ≫ withBaseSHom _)
  naturality _ _ _ := Subsingleton.elim _ _

variable (C : SSet.{u} ⥤ SSet.{u})

variable (Ω X) in
/-- **The Čech leg is a weak equivalence**, given that anodyne extensions in `SSet.{u+1}` are weak
equivalences (`StableAdams.GammaSpaceHomotopyTheory.KanQuillen.anodyneExtensions_le_weakEquivalences`). -/
theorem cechToMid_isWeakEquivalence
    (hA : SSet.anodyneExtensions.{u + 1} ≤ SSetW.weakEquivalences) :
    SSetW.IsWeakEquivalence (cechToMid Ω C X) :=
  holimRestrict_isWeakEquivalence (G₀ Ω X) (R₀ Ω X) (G₀_unit Ω X) (G₀_counit Ω X)
    (retS Ω X ⋙ C) hA

variable [hC : ∀ K, SSet.KanComplex (C.obj K)]
include hC

variable (Ω X) in
/-- **`ét_C(X)` is a Kan complex** when `C` takes values in Kan complexes. -/
theorem etC_kanComplex : SSet.KanComplex (etC Ω C X) :=
  holim_kanComplex _ (hF := fun _ => hC _)

end SimplicialZigzag

/-! ### Rigid covers of a scheme -/

namespace RigidWithBase

open HoLim

variable {Ω : Type u} [Field Ω] {X : AlgebraicGeometry.Scheme.{u}} [IsLocallyNoetherian X]

instance isThin_rigidCover : Quiver.IsThin (StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X) := fun _ _ => inferInstance

variable (C : SSet.{u} ⥤ SSet.{u})

end RigidWithBase

end StableAdams.EtaleHomotopyType
