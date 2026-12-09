module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.Basic
public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.TrivialIndex
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCech.EGal
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.DiscreteSimplicialScheme
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homotopy-limit étale types of `Spec k` and of discrete simplicial schemes

For `k` algebraically closed, the poset models `P(Spec k)` and `P(X_k)` (`X_k = ∐_{X_n} Spec k`)
have a single object, and the homotopy limit over a trivial index category is the value of the
diagram. Hence, for any coefficient functor `C`,

* `ét_C(Spec k) ≅ C(EGal)` (lifted to `SSet.{u+1}`),
* `ét_C(X_k) ≅ C(EGal ⊗ X)`.

These are the identifications `ét_p(Spec ℂ) ≃ EGal(ℂ)^∧_p` and
`ét_p(X(ℂ)_ℂ) ≃ (EGal(ℂ) × X(ℂ))^∧_p` of the paper, as isomorphisms for the poset model.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory

namespace StableAdams.EtaleHomotopyType

open StableAdams.AlgebraicPermutativeCategories HoLim

variable {k : Type u} [Field k] [IsAlgClosed k] {Ω : Type u} [Field Ω] (C : SSet.{u} ⥤ SSet.{u})

/-- A skeleton of a thin category with an object and maps between any two objects has exactly
one object. -/
@[instance_reducible]
noncomputable def uniqueSkeleton {D : Type*} [Category D] [Quiver.IsThin D] (d₀ : D)
    (h : ∀ a b : D, Nonempty (a ⟶ b)) : Unique (Skeleton D) where
  default := toSkeleton d₀
  uniq _ := skeleton_skeletal D ⟨(fromSkeleton D).preimageIso
    { hom := (h _ _).some, inv := (h _ _).some, hom_inv_id := Subsingleton.elim _ _,
      inv_hom_id := Subsingleton.elim _ _ }⟩

noncomputable instance uniquePSSpec : Unique (PS Ω (constSpec k)) :=
  uniqueSkeleton (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.canonical)
    (fun S T => ⟨⟨fun n => StableAdams.AlgebraicPermutativeCategories.RigidCover.homSpecField k Ω (S.cover n) (T.cover n)⟩⟩)

noncomputable instance uniquePSDiscrete (X : SSet.{u}) : Unique (PS Ω (discreteSimplicial k X)) :=
  uniqueSkeleton (DiscreteRigid.canonicalSimplicial X)
    (fun S T => ⟨⟨fun n => DiscreteRigid.homOf (S.cover n) (T.cover n)⟩⟩)

/-- **`ét_C(Spec k) ≅ C(EGal)`.** -/
noncomputable def etSpecIso :
    etC Ω C (constSpec k) ≅ SSet.uliftFunctor.{u + 1, u}.obj (C.obj (egal k Ω)) :=
  holimTrivialIso (retS Ω (constSpec k) ⋙ C) ≪≫
    SSet.uliftFunctor.mapIso (C.mapIso (rigidCechType_specField_iso _))

/-- **`ét_C(X_k) ≅ C(EGal ⊗ X)`** for the discrete simplicial scheme `X_k`. -/
noncomputable def etDiscreteIso (X : SSet.{u}) :
    etC Ω C (discreteSimplicial k X) ≅ SSet.uliftFunctor.{u + 1, u}.obj (C.obj (egal k Ω ⊗ X)) :=
  holimTrivialIso (retS Ω (discreteSimplicial k X) ⋙ C) ≪≫
    SSet.uliftFunctor.mapIso (C.mapIso (rigidCechType_discrete_iso X _))

end StableAdams.EtaleHomotopyType
