module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.FixedObjectSimplicialCategory
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.SimplicialInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Transferring two-sided Grothendieck invariance along isomorphisms

Generic layer for `degreewise-hammock-relative-homotopy-invariance`.

* `kappa`: a natural map `N 𝒬(F_k, G_k) ⟶ N H_k` of bisimplicial sets from levelwise functors
  commuting strictly with the simplex operators;
* `transfer`: if the two-sided Grothendieck invariance theorem
  (`TwoSidedGrothendieckInvariance.FixedObj.simplicial_two_sided_grothendieck_invariance`) applies and its map is
  identified, by levelwise isomorphisms of nerves, with a map `α` of bisimplicial sets, then the
  diagonal of `α` is weak;
* `qMap_comp_eq`: equal composites of maps of data give equal composites of the change-of-data
  functors.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance.HamInv

open StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.TwoSided StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.TwoSided
  StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.TwoSidedBar StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

variable {O : Type u} {U V : SCat O} {F : FCoeff U} {G : GCoeff U} {F' : FCoeff V}
  {G' : GCoeff V}

/-- The natural map `N 𝒬(F_k, G_k) ⟶ N H_k` built from levelwise functors. -/
def kappa (H : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}) (K : ∀ k, Obj (F.F k) (G.G k) ⥤ H.obj k)
    (nat : ∀ {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k'),
      qMap (trF U θ) (F.φ θ) (G.ψ θ) ⋙ K k' = K k ⋙ (H.map θ).toFunctor) :
    family U F G ⋙ nerveQFunctor.{u} ⟶ H ⋙ nerveFunctor where
  app k := nerveMap (K k)
  naturality _ _ θ := congrArg nerveMap (nat θ)

/-- **Transfer of two-sided invariance.** -/
theorem transfer (f : SFun U V) (mF : FMap f F F') (mG : GMap f G G')
    {A A' : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (α : A ⟶ A') (κ : family U F G ⋙ nerveQFunctor.{u} ⟶ A)
    (κ' : family V F' G' ⋙ nerveQFunctor.{u} ⟶ A') (hκ : ∀ k, IsIso (κ.app k))
    (hκ' : ∀ k, IsIso (κ'.app k))
    (sq : κ ≫ α = Functor.whiskerRight (familyHom f mF mG) nerveQFunctor ≫ κ')
    (hU : ∀ a b : O, SSetW.IsWeakEquivalence (f.app a b))
    (hF : ∀ z : O, SSetW.IsWeakEquivalence (diag.map (NFmap mF z)))
    (hG : ∀ z : O, SSetW.IsWeakEquivalence (diag.map (NGmap mG z))) :
    SSetW.IsWeakEquivalence (diag.map α) := by
  have h := simplicial_two_sided_grothendieck_invariance f mF mG hU hF hG
  have : IsIso κ := NatIso.isIso_of_isIso_app κ
  have : IsIso κ' := NatIso.isIso_of_isIso_app κ'
  have e : diag.map α = inv (diag.map κ) ≫
      diag.map (Functor.whiskerRight (familyHom f mF mG) nerveQFunctor) ≫ diag.map κ' := by
    rw [IsIso.eq_inv_comp, ← diag.map_comp, ← diag.map_comp, sq]
  rw [e]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp (h.comp (SSetW.isWeakEquivalence_of_isIso _))

/-- Equal composites of change-of-data functors (stated through `TSData.Hom`). -/
lemma qMap_comp_eq {D₁ D₂ D₃ D₄ : TSData.{u}} (f : D₁ ⟶ D₂) (g : D₂ ⟶ D₄) (f' : D₁ ⟶ D₃)
    (g' : D₃ ⟶ D₄) (h : f ≫ g = f' ≫ g') :
    qMap (TSData.Hom.v f) (TSData.Hom.φ f) (TSData.Hom.ψ f) ⋙
        qMap (TSData.Hom.v g) (TSData.Hom.φ g) (TSData.Hom.ψ g) =
      qMap (TSData.Hom.v f') (TSData.Hom.φ f') (TSData.Hom.ψ f') ⋙
        qMap (TSData.Hom.v g') (TSData.Hom.φ g') (TSData.Hom.ψ g') := by
  rw [← qMap_comp, ← qMap_comp, h]

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance.HamInv
