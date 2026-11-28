module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.AnalyticPoints
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.DiagonalBasepoint
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.PointedOrdinaryType
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The pointed analytic middle object

Let `X : SimplicialObject (Over Spec ℂ)` have locally noetherian terms, and let
`x₀ : Spec ℂ ⟶ X_0` be a `ℂ`-point over `ℂ` (`hx₀ : x₀ ≫ X_0 ⟶ Spec ℂ = 𝟙`). The rigid hypercover
`V` carries the marked lift `gP x₀ V : Spec ℂ ⟶ V_{0,0}` of `x₀`. That lift is a `ℂ`-point of
`V_{0,0}` over `ℂ`, and the constant singular `0`-simplex at it is Friedlander's basepoint of
`S_h(X, x)(V)`.

* `analyticShP Ω X x₀ hx₀ : HRRₚ ⥤ PSSet`: the pointed middle object;
* `analyticρP : analyticShP ⟶ hyperP ℂ (Xs X) x₀`: the component map preserves basepoints. The
  constant simplex goes to the component of the mark, which is the basepoint `ptP`;
* `singXP`: `diag Sing (X^{an})`, pointed at the constant simplex at `x₀`;
* `analyticτP : analyticShP ⟶ const singXP`: the augmentation preserves basepoints (`gP_aug`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial SSet

namespace StableAdams.EtaleHomotopyType

namespace AnalyticMiddle

open StableAdams.AlgebraicPermutativeCategories LiftOver FatSimplicial

variable (X : SimplicialObject (Over SpecC)) [∀ n, IsLocallyNoetherian ((Xs X).obj n)]
  (x₀ : SpecC ⟶ (Xs X).obj (op ⦋0⦌)) (hx₀ : x₀ ≫ (X.obj (op ⦋0⦌)).hom = 𝟙 _)

instance : Subsingleton (SpecC : Scheme.{0}) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))

include hx₀ in
/-- The mark of a hypercovering, as a `ℂ`-point of `V_{0,0}` over `ℂ`. -/
lemma gP_over (S : SimplicialRigidHypercover ℂ (Xs X)) :
    gP x₀ S ≫ (((hypOverF.obj S).obj (op ⦋0⦌)).obj (op ⦋0⦌)).hom = 𝟙 _ := by
  change gP x₀ S ≫ ((S.hc ⦋0⦌).W.obj (op ⦋0⦌)).hom ≫ (X.obj (op ⦋0⦌)).hom = 𝟙 _
  rw [← Category.assoc, OrdSimpHypercover.gP_aug, hx₀]

/-- **The basepoint of `S_h(V)`**: the constant singular `0`-simplex at the mark. -/
def shBase (S : SimplicialRigidHypercover ℂ (Xs X)) : ((analyticSh ℂ X).obj S) _⦋0⦌ :=
  constSimplex (Y := ptFunctor.obj (((hypOverF.obj S).obj (op ⦋0⦌)).obj (op ⦋0⦌))) (op ⦋0⦌)
    (⟨gP x₀ S, gP_over X x₀ hx₀ S⟩ : Pt _)

lemma shBase_map {S S' : SimplicialRigidHypercover ℂ (Xs X)} (f : S ⟶ S') :
    ((analyticSh ℂ X).map f).app _ (shBase X x₀ hx₀ S) = shBase X x₀ hx₀ S' := by
  refine (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun z => Subtype.ext ?_)
  exact gP_comp x₀ f

end AnalyticMiddle

end StableAdams.EtaleHomotopyType
