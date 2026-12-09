module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.GaloisAction.Equivariance
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the uncompleted comparison from complex points

For a map `f : X ⟶ Y` of simplicial schemes over `Spec k` (`k` algebraically closed), the
natural maps of rigid-cover diagrams `pointsToRet : EGal ⊗ X(k) ⟶ X_ret` are natural in `X`:
for every simplicial rigid cover `S` of `Y`,

`pointsToRet_X(f^* S) ≫ (f_ret)_S = (EGal ◁ f(k)) ≫ pointsToRet_Y(S)`,

where `f_ret : X_ret ∘ f^* ⟶ Y_ret` is the pullback map. This is the naturality clause
of the comparison `η`, before completion.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory

namespace StableAdams.EtaleHomotopyType

open StableAdams.AlgebraicPermutativeCategories

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω]
  {X Y : SimplicialObject Scheme.{u}}
  {πX : X ⟶ (SimplicialObject.const Scheme.{u}).obj (Spec (.of k))}
  {πY : Y ⟶ (SimplicialObject.const Scheme.{u}).obj (Spec (.of k))}

/-- The map of `k`-points induced by a map over `Spec k`. -/
noncomputable def complexPointsMap (f : X ⟶ Y) (hf : f ≫ πY = πX) :
    complexPoints k X πX ⟶ complexPoints k Y πY where
  app n := TypeCat.ofHom fun s => ⟨s.1 ≫ f.app n, by
    obtain ⟨s, hs⟩ := s
    rw [Category.assoc, ← NatTrans.comp_app, hf]
    exact hs⟩
  naturality {n m} α := by
    ext ⟨s, hs⟩
    apply Subtype.ext
    change (s ≫ X.map α) ≫ f.app m = (s ≫ f.app n) ≫ Y.map α
    rw [Category.assoc, f.naturality, Category.assoc]

lemma taut_naturality (f : X ⟶ Y) (hf : f ≫ πY = πX) :
    Functor.whiskerRight (complexPointsMap (k := k) f hf) (discreteFunctor k) ≫ taut Y πY =
      taut X πX ≫ f := by
  ext n : 2
  refine Sigma.hom_ext _ _ fun s => ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app]
  erw [ι_discreteFunctor_map_assoc, ι_taut, ι_taut_assoc]
  rfl

/-- Under `tuples ≅ EGal ⊗ P`, the tuple map of a map of discrete simplicial schemes induced by
a map of simplicial sets is `EGal ◁ -`. -/
lemma tupleMap_discreteFunctor {P Q : SSet.{u}} (g : P ⟶ Q) :
    tupleMap k Ω (Functor.whiskerRight g (discreteFunctor k)) ≫ (tupleSSetIso Q).hom =
      (tupleSSetIso P).hom ≫ (egal k Ω ◁ g) := by
  ext n a
  · apply Subtype.ext
    funext j
    exact ptSpec_comp_discreteFunctor_map _ _
  · exact ptIdx_comp_discreteFunctor_map _ _

variable [IsAlgClosed k] [∀ n, IsLocallyNoetherian (X.obj (op n))]

end StableAdams.EtaleHomotopyType
