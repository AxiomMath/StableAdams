module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Combinatorics.Quiver.ReducedWalkGroupoid
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.FreeFactor
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.FreeCategory.PositivePathComma
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.DegreewiseInvariance.Concatenation
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The nerve of a free category maps weakly to the nerve of its groupoid completion

Let `A` be a category (`Type u`, `Category.{u}`) with an isomorphism of categories
`Φ : Path(M ⊔ E) ≅ A` from a free category (`Cf M E`, generators in `Type u`), and let
`W` contain every arrow of `A`. Then **`nerve_loc_weak_of_free`**: `N(Q) : N(A) → N(A[W⁻¹])` is a
weak equivalence. Proof: `FreeCategoryGroupoidCompletion.nerve_Q_weak` for the quiver `M ⊔ E`, transported along the
strictly commuting square `Φ ⋙ Q_W = Q ⋙ β` of isomorphisms of categories, where
`β : RedGpd (M ⊔ E) ⥤ A[W⁻¹]` and its inverse come from the two universal properties.
-/

open CategoryTheory Quiver

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion

open StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.SignedPathRed

variable {O : Type u} {M E : O → O → Type u} {A : Type u} [Category.{u} A]
  (Φ : Cf M E ⥤ A) (Ψ : A ⥤ Cf M E) (W : MorphismProperty A)

/-- `Φ ⋙ Q_W` inverts every arrow when `W` contains every arrow. -/
lemma inverts_Phi_Q (hW : ∀ ⦃X Y : A⦄ (f : X ⟶ Y), W f) :
    (⊤ : MorphismProperty (Paths (MEQ M E))).IsInvertedBy (Φ ⋙ W.Q) :=
  fun _ _ _ _ => MorphismProperty.Q_inverts W _ (hW _)

/-- `Ψ ⋙ Q` inverts `W` (its target is a groupoid). -/
lemma inverts_Psi_Q : W.IsInvertedBy (Ψ ⋙ Q (MEQ M E)) := fun _ _ _ _ => inferInstance

/-- `β : RedGpd (M ⊔ E) ⥤ A[W⁻¹]`. -/
def betaF (hW : ∀ ⦃X Y : A⦄ (f : X ⟶ Y), W f) : RedGpd (MEQ M E) ⥤ W.Localization :=
  lift (Φ ⋙ W.Q) (inverts_Phi_Q Φ W hW)

/-- `β⁻¹ : A[W⁻¹] ⥤ RedGpd (M ⊔ E)`. -/
def betaInv : W.Localization ⥤ RedGpd (MEQ M E) :=
  Localization.Construction.lift (Ψ ⋙ Q (MEQ M E)) (inverts_Psi_Q Ψ W)

variable (hΦΨ : Φ ⋙ Ψ = 𝟭 _) (hΨΦ : Ψ ⋙ Φ = 𝟭 _) (hW : ∀ ⦃X Y : A⦄ (f : X ⟶ Y), W f)

include hΦΨ in
lemma beta_betaInv : betaF Φ W hW ⋙ betaInv Ψ W = 𝟭 _ := by
  refine uniq _ _ ?_
  rw [← Functor.assoc, betaF, fac, Functor.assoc, betaInv, Localization.Construction.fac,
    ← Functor.assoc, hΦΨ, Functor.id_comp, Functor.comp_id]

include hΨΦ in
lemma betaInv_beta : betaInv Ψ W ⋙ betaF Φ W hW = 𝟭 _ := by
  refine Localization.Construction.uniq _ _ ?_
  rw [← Functor.assoc, betaInv, Localization.Construction.fac, Functor.assoc, betaF, fac,
    ← Functor.assoc, hΨΦ, Functor.id_comp, Functor.comp_id]

include hΦΨ hΨΦ hW in
/-- **The nerve of the localization of a free category at all arrows is weak.** -/
theorem nerve_loc_weak_of_free : SSetW.IsWeakEquivalence (nerveMap W.Q) := by
  have hsq : Φ ⋙ W.Q = Q (MEQ M E) ⋙ betaF Φ W hW := (fac _ _).symm
  have h1 : IsIso (nerveMap Φ) := DegreewiseHammockInvariance.HamInv.isIso_nerveMap_of_inv Φ Ψ hΨΦ hΦΨ
  have h2 : IsIso (nerveMap (betaF Φ W hW)) :=
    DegreewiseHammockInvariance.HamInv.isIso_nerveMap_of_inv _ (betaInv Ψ W) (betaInv_beta Φ Ψ W hΨΦ hW)
      (beta_betaInv Φ Ψ W hΦΨ hW)
  have e : nerveMap Φ ≫ nerveMap W.Q = nerveMap (Q (MEQ M E)) ≫ nerveMap (betaF Φ W hW) :=
    congrArg nerveMap hsq
  have h3 : SSetW.IsWeakEquivalence (nerveMap Φ ≫ nerveMap W.Q) := by
    rw [e]; exact (nerve_Q_weak (MEQ M E)).comp (SSetW.isWeakEquivalence_of_isIso _)
  exact SSetW.IsWeakEquivalence.of_comp_right (SSetW.isWeakEquivalence_of_isIso _) h3

end StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion
