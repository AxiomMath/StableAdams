module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.Basic
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.Simplicial
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The completed hypercover/Čech zigzag for simplicial schemes

Fix a field `Ω` and any coefficient functor `C : SSet ⥤ SSet` (e.g. a completion
functor; no homotopical property of `C` is used). For a simplicial scheme `X` with locally
noetherian terms, write `G₀ : HRRₚ(X) ⥤ P(X)` for the degree-`0` simplicial rigid cover followed
by the poset model, and

* `hypEtC Ω C X = holim_{HRRₚ(X)} C(diag π₀ U_{•,•})`, the completed hypercover type;
* `midEtC Ω C X = holim_{HRRₚ(X)} C(X_ret ∘ G₀)`;
* `etC Ω C X = holim_{P(X)} C(X_ret)`.

In the **zigzag** `hypEtC X ⟶ midEtC X ⟵ etC X`, the left leg is induced by the comparison `τ` of
diagrams on `HRRₚ(X)` (built from `toCech`), and the right leg is `cechToMid` (restriction along
`G₀`). No weak equivalence is asserted in this file.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite Simplicial MonoidalCategory

namespace StableAdams.EtaleHomotopyType

namespace SimplicialZigzag

open HoLim SimplicialRigidHypercover

variable (Ω : Type u) [Field Ω] (C : SSet.{u} ⥤ SSet.{u})

/-- The degree-`0` simplicial rigid cover in the poset model. -/
abbrev G₀ (X : SimplicialObject Scheme.{u}) : SimplicialRigidHypercover Ω X ⥤ PS Ω X :=
  cover₀ ⋙ toSkeletonFunctor _

variable {Ω} {X Y : SimplicialObject Scheme.{u}}

/-- The representative of `G₀ S` is the degree-`0` cover of `S`. -/
def rep (S : SimplicialRigidHypercover Ω X) :
    (fromSkeleton _).obj ((G₀ Ω X).obj S) ≅ cover₀.obj S :=
  fromSkeletonToSkeletonIso _

variable [∀ n, IsLocallyNoetherian (X.obj n)] [∀ n, IsLocallyNoetherian (Y.obj n)]

variable (Ω X) in
/-- The comparison `diag π₀ U ⟶ X_ret ∘ G₀` on `HRRₚ(X)`. -/
def τ : hyperType Ω X ⟶ G₀ Ω X ⋙ retS Ω X where
  app S := (toCech Ω X).app S ≫
    (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω X).map (rep S).inv
  naturality S S' h := by
    have hn := (toCech Ω X).naturality h
    rw [← Category.assoc, hn, Category.assoc, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    exact ((StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω X).map_comp _ _).symm.trans
      ((congrArg (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω X).map
        (Subsingleton.elim _ _)).trans
        ((StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω X).map_comp _ _))

lemma τ_app (S : SimplicialRigidHypercover Ω X) :
    (τ Ω X).app S = (toCech Ω X).app S ≫
      (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.rigidCechType Ω X).map (rep S).inv :=
  rfl

variable (Ω X) in
/-- **The completed simplicial hypercover type** `holim_{HRRₚ(X)} C(diag π₀ U)`. -/
abbrev hypEtC : SSet.{u + 1} :=
  (holim (SimplicialRigidHypercover Ω X)).obj (hyperType Ω X ⋙ C)

variable (Ω X) in
/-- The middle type `holim_{HRRₚ(X)} C(X_ret ∘ G₀)`. -/
abbrev midEtC : SSet.{u + 1} :=
  (holim (SimplicialRigidHypercover Ω X)).obj (G₀ Ω X ⋙ retS Ω X ⋙ C)

variable (Ω X) in
/-- **The Čech leg of the zigzag**, from `ét_C(X)`. -/
def cechToMid : etC Ω C X ⟶ midEtC Ω C X :=
  holimRestrict (G₀ Ω X) (retS Ω X ⋙ C)

variable (f : Y ⟶ X)

end SimplicialZigzag

end StableAdams.EtaleHomotopyType
