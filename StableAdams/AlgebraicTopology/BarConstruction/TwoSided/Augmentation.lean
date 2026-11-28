module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.DiagonalActionIso
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.RealizationComparison
public import StableAdams.AlgebraicTopology.BarConstruction.Principal.Naturality
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Bisimplicial.SingularDiagonalComparison
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.BarConstruction.Principal.SerreFibration
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubeLiftingProperty
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The coefficient principal-bar augmentation `|B(E, H, X)| → E ×_H X`

Everything is transported from the principal-bar augmentation of the coefficient bundle
`E ×ₖ X → E ×_H X` (`coefBundle`) along `|B(E, H, X)| ≃ₜ |B(E ×ₖ X, H, *)|` (`barHomeo`) and the
comparison of the two ordinary realizations (`realQHomeo`):

* `coefAug_mk`, `coefAug_toLevel₂`: the formula `[e, h₁, …, hₙ, x; t] ↦ [e, h₁ ⋯ hₙ x]`;
* `isWeak_coefAug`: the augmentation is a weak homotopy equivalence;
* `VH`: the fiber `V_H = |B(H, H, *)|`, nonempty and contractible;
* naturality (`coefAug_natural`, `balProj_balMap`) for an equivariant map of principal bundles
  with a continuous homomorphism and a compatible map of coefficient spaces.
-/

open CategoryTheory Opposite Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre
open scoped Simplicial

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.DerivedBar

open StableAdams.ArithmeticFractureSquare.Bar

variable {E B H X : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace H] [Group H]
  [TopologicalSpace X]

variable [ContinuousInv H] (P : PrincipalBundle E B H) (β : ContLeftAction H X)

/-! ### The augmentation -/

/-- The homeomorphism `|B(E, H, X)| ≃ₜ |B(E ×ₖ X, H, *)|`. -/
def totHomeo : StableAdams.SimplicialSpaceRealization.Q (coefBar P β) ≃ₜ (coefBundle P β).Tot :=
  (barHomeo P β).trans (realQHomeo _).symm

/-- **The coefficient augmentation** `a : |B(E, H, X)| → E ×_H X`. -/
def coefAug : C(StableAdams.SimplicialSpaceRealization.Q (coefBar P β), Bal P β) :=
  (coefBundle P β).aug.comp (totHomeo P β : C(_, _))

/-- On a simplex, `a [F; t]` is the class of the `0`-th vertex of `F`. -/
theorem coefAug_mk (n : ℕ) (F : (coefBarCat P β).Level n) (t : StableAdams.SimplicialSpaceRealization.Δ.{u} ⦋n⦌) :
    coefAug P β (StableAdams.SimplicialSpaceRealization.mk ⦋n⦌ F t) =
      bmk (show E × X from F.obj 0).1 (show E × X from F.obj 0).2 := rfl

theorem spprod_zero {n : ℕ} (h : Fin n → H) : ContRightAction.spprod h 0 = (List.ofFn h).prod := by
  simp [ContRightAction.spprod]

/-- **The augmentation formula** `[e, h₁, …, hₙ, x; t] ↦ [e, h₁ ⋯ hₙ x]`. -/
theorem coefAug_toLevel₂ (n : ℕ) (e : E) (h : Fin n → H) (x : X) (t : StableAdams.SimplicialSpaceRealization.Δ.{u} ⦋n⦌) :
    coefAug P β (StableAdams.SimplicialSpaceRealization.mk ⦋n⦌ (P.α.toLevel₂ β (e, h, x)) t) =
      bmk e (β.act (List.ofFn h).prod x) := by
  rw [coefAug_mk]
  change bmk (P.α.act e (ContRightAction.pprod h 0)) (β.act (ContRightAction.spprod h 0) x) = _
  rw [ContRightAction.pprod_zero, P.α.act_one, spprod_zero]

theorem coefAug_eq (z : StableAdams.SimplicialSpaceRealization.Q (coefBar P β)) :
    coefAug P β z = (coefBundle P β).aug (totHomeo P β z) := rfl

/-! ### The weak equivalence -/

/-- **The augmentation is a weak homotopy equivalence.** -/
theorem isWeak_coefAug : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (coefAug P β) :=
  ((StableAdams.SimplicialSpaceRealization.isWeak_iff_cubical _).2 (coefBundle P β).isCubicalWeakEquivalence_aug).comp
    (StableAdams.SimplicialSpaceRealization.isWeak_of_homeomorph (totHomeo P β))

/-! ### The fiber `V_H` -/

/-- **The fiber** `V_H = |B(H, H, *)|` (ordinary coend). -/
abbrev VH : Type u := StableAdams.SimplicialSpaceRealization.Q (bar P.Hmul)

instance : ContractibleSpace (VH P) := (realQHomeo _).symm.contractibleSpace

instance : Nonempty (VH P) := ⟨realQHomeo _ (Classical.arbitrary P.VH)⟩

/-! ### Local CGWH charts -/

theorem kifyHomeomorph_prodCongr_symm_fst {A A' T T' : Type*} [TopologicalSpace A]
    [TopologicalSpace A'] [TopologicalSpace T] [TopologicalSpace T'] (e₁ : A ≃ₜ A') (e₂ : T ≃ₜ T')
    (p : kProd.{u} A' T') :
    (WithGeneratedByTopology.equiv ((kifyHomeomorph.{u} (e₁.prodCongr e₂)).symm p)).1 =
      e₁.symm (WithGeneratedByTopology.equiv p).1 := rfl

/-! ### Naturality -/

section Natural

variable {E' B' H' X' : Type u} [TopologicalSpace E'] [TopologicalSpace B'] [TopologicalSpace H']
  [Group H'] [TopologicalSpace X'] [ContinuousInv H']
  {P β} {P' : PrincipalBundle E' B' H'} {β' : ContLeftAction H' X'}
  (Ψ : PrincipalBundle.Hom P P') (fX : C(X, X'))
  (hfX : ∀ h x, fX (β.act h x) = β'.act (Ψ.φ h) (fX x))

/-- The induced map `B(E, H, X) → B(E', H', X')`, `(e, h, x) ↦ (Φ e, φ h, f x)`. -/
def coefBarMap : ContArrowFunctor (coefBarCat P β) (coefBarCat P' β') :=
  StableAdams.SimplicialSpaceRealization.BarSingular.barFunctor P.α β P'.α β' Ψ.Φ Ψ.φ Ψ.continuous_φ fX Ψ.Φ_act hfX

/-- The induced map `E ×_H X → E' ×_{H'} X'`, `[e, x] ↦ [Φ e, f x]`. -/
def balMap : C(Bal P β, Bal P' β') where
  toFun := Quot.lift (fun q : kProd.{u} E X =>
      bmk (P := P') (β := β') (Ψ.Φ (WithGeneratedByTopology.equiv q).1)
        (fX (WithGeneratedByTopology.equiv q).2)) fun a b hab => by
    obtain ⟨e, g, x, rfl, rfl⟩ := hab
    change bmk (Ψ.Φ (P.α.act e g)) (fX x) = bmk (Ψ.Φ e) (fX (β.act g x))
    rw [Ψ.Φ_act, bmk_act, hfX]
  continuous_toFun := continuous_quot_lift _
    (continuous_quot_mk.comp (kifyMap.{u} ⟨Prod.map Ψ.Φ fX, Ψ.Φ.continuous.prodMap fX.continuous⟩).continuous)

@[simp] theorem balMap_bmk (e : E) (x : X) : balMap Ψ fX hfX (bmk e x) = bmk (Ψ.Φ e) (fX x) := rfl

/-- **Naturality of the augmentation**: `a' ∘ |Φ, φ, f| = [Φ, f] ∘ a`, on the actual maps. -/
theorem coefAug_natural :
    (coefAug P' β').comp (StableAdams.SimplicialSpaceRealization.map (coefBarMap Ψ fX hfX).nerveMap) =
      (balMap Ψ fX hfX).comp (coefAug P β) := by
  ext z
  obtain ⟨n, F, t, rfl⟩ := StableAdams.SimplicialSpaceRealization.mk_surjective z
  rfl

/-- The base square `π' ∘ [Φ, f] = f_B ∘ π`. -/
theorem balProj_balMap : (balProj P' β').comp (balMap Ψ fX hfX) = Ψ.f.comp (balProj P β) := by
  ext y
  induction y using Quot.ind with
  | mk q => exact Ψ.π_Φ _

end Natural

end StableAdams.ArithmeticFractureSquare.DerivedBar
