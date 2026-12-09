module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.Simplicial
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functoriality of the rigid Cech etale type
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.AlgebraicPermutativeCategories

variable {Ω : Type u} [Field Ω]

attribute [reassoc] RigidCover.HomOver.w RigidCover.HomOver.pt

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

namespace SimplicialRigidCover

variable {Ω : Type u} [Field Ω] {X Y Z : SimplicialObject Scheme.{u}}

/-- The unit isomorphism for pullback of simplicial rigid covers. -/
noncomputable def pullbackIdIso [∀ n, IsLocallyNoetherian (X.obj (op n))] :
    𝟭 (SimplicialRigidCover Ω X) ≅ pullbackFunctor (𝟙 X) :=
  NatIso.ofComponents
    (fun S => ⟨⟨fun n => ((RigidCover.pullbackId Ω).app (S.cover n)).hom⟩,
      ⟨fun n => ((RigidCover.pullbackId Ω).app (S.cover n)).inv⟩,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩)
    (fun _ => Subsingleton.elim _ _)

/-- The composition isomorphism for pullback of simplicial rigid covers. -/
noncomputable def pullbackCompIso [∀ n, IsLocallyNoetherian (Y.obj (op n))]
    [∀ n, IsLocallyNoetherian (Z.obj (op n))] (φ : Y ⟶ X) (ψ : Z ⟶ Y) :
    pullbackFunctor (Ω := Ω) φ ⋙ pullbackFunctor ψ ≅ pullbackFunctor (ψ ≫ φ) :=
  NatIso.ofComponents
    (fun S => ⟨⟨fun n => ((RigidCover.pullbackComp (φ.app (op n)) (ψ.app (op n))).app
        (S.cover n)).hom⟩,
      ⟨fun n => ((RigidCover.pullbackComp (φ.app (op n)) (ψ.app (op n))).app (S.cover n)).inv⟩,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩)
    (fun _ => Subsingleton.elim _ _)

/-- The paper's hypotheses: schemes locally of finite type over a field are locally
Noetherian, so the above applies to simplicial complex schemes locally of finite type. -/
theorem isLocallyNoetherian_of_locallyOfFiniteType_field (K : Type u) [Field K]
    (X : Scheme.{u}) (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] : IsLocallyNoetherian X :=
  LocallyOfFiniteType.isLocallyNoetherian s

end SimplicialRigidCover

end StableAdams.AlgebraicPermutativeCategories
