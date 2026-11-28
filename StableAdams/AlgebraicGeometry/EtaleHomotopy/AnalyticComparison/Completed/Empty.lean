module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.ArtinComparisonHypercoverCech
public import StableAdams.AlgebraicTopology.Completion.Product.Pairing
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.EmptyDiagram
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual completed comparisons when `X_0` is empty

If the scheme `X_0` is empty, no value of the four actual diagrams has a vertex:

* `singX_isEmpty`: a vertex of `diag Sing(X^{an})` is a complex point of `X_0`;
* `retS_isEmpty`: a vertex of the rigid Čech type of a cover lies over `X_0`;
* `analyticSh_isEmpty`, `singRetS_isEmpty`, `hyperType_isEmpty` follow along the actual maps
  `analyticτh`, `augMid` and `τ` into these.

Hence (`completion₀_isEmpty`, `holim_map_isIso_of_empty`) the literal completed maps are
isomorphisms, and in particular weak equivalences:

* **`rhoGoal_of_empty`**, **`compMidGoal_of_empty`**: no point, coefficient, stage or finiteness
  hypothesis.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Simplicial HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.AlgebraicPermutativeCategories AnalyticMiddle LiftOver SimplicialZigzag HoLim StableAdams.ArithmeticFractureSquare.Totalization

section empty

variable (X : SimplicialObject (Over SpecC))

lemma singX_isEmpty (hX : IsEmpty (X.obj (op ⦋0⦌)).left) : IsEmpty ((singX ptFunctor X) _⦋0⦌) := by
  refine ⟨fun s => ?_⟩
  change (TopCat.toSSet.obj (ptFunctor.obj (X.obj (op ⦋0⦌)))).obj (op ⦋0⦌) at s
  let g := (TopCat.toSSetObjEquiv _ _) s
  let x : Pt (X.obj (op ⦋0⦌)).hom := g (Convexity.StdSimplex.single 0)
  obtain ⟨z⟩ := (inferInstance : Nonempty SpecC.carrier)
  exact hX.elim (x.1.base z)

variable [∀ n, IsLocallyNoetherian ((Xs X).obj n)]

omit [∀ n, IsLocallyNoetherian ((Xs X).obj n)] in
lemma retS_isEmpty (hX : IsEmpty (X.obj (op ⦋0⦌)).left) (V : SimplicialRigidHypercover ℂ (Xs X)) :
    IsEmpty (((G₀ ℂ (Xs X) ⋙ retS ℂ (Xs X)).obj V) _⦋0⦌) := by
  refine ⟨fun c => ?_⟩
  let S := (fromSkeleton _).obj ((G₀ ℂ (Xs X)).obj V)
  have e := SimplicialRigidCover.rigidCechType_obj S 0
  change ((SimplicialRigidCover.rigidCechType ℂ (Xs X)).obj S).obj (op ⦋0⦌) at c
  rw [e] at c
  obtain ⟨w, -⟩ := _root_.ConnectedComponents.surjective_coe c
  exact hX.elim ((Limits.WidePullback.base (C := Scheme.{0})
    (fun _ : Fin (0 + 1) => (S.cover ⦋0⦌).totalMap)).base w)

lemma analyticSh_isEmpty (hX : IsEmpty (X.obj (op ⦋0⦌)).left) (V : SimplicialRigidHypercover ℂ (Xs X)) :
    IsEmpty (((analyticSh ℂ X).obj V) _⦋0⦌) :=
  isEmpty_of_hom ((analyticτh ℂ X).app V) (singX_isEmpty X hX)

omit [∀ n, IsLocallyNoetherian ((Xs X).obj n)] in
lemma singRetS_isEmpty (hX : IsEmpty (X.obj (op ⦋0⦌)).left) (V : SimplicialRigidHypercover ℂ (Xs X)) :
    IsEmpty (((G₀ ℂ (Xs X) ⋙ SimplicialRigidCover.singRetS ℂ X).obj V) _⦋0⦌) :=
  isEmpty_of_hom ((augMid X).app V) (singX_isEmpty X hX)

lemma hyperType_isEmpty (hX : IsEmpty (X.obj (op ⦋0⦌)).left) (V : SimplicialRigidHypercover ℂ (Xs X)) :
    IsEmpty (((SimplicialRigidHypercover.hyperType ℂ (Xs X)).obj V) _⦋0⦌) :=
  isEmpty_of_hom ((τ ℂ (Xs X)).app V) (retS_isEmpty X hX V)

variable (p : ℕ) [Fact p.Prime]

/-- **The literal completed `ρ` goal when `X_0` is empty.** -/
theorem rhoGoal_of_empty (hX : IsEmpty (X.obj (op ⦋0⦌)).left) :
    SSetW.IsWeakEquivalence ((holim (SimplicialRigidHypercover ℂ (Xs X))).map
      (Functor.whiskerRight (analyticρh ℂ X) (completionFunctor₀ p))) := by
  have := holim_map_isIso_of_empty (Functor.whiskerRight (analyticρh ℂ X) (completionFunctor₀ p))
    (fun V => completion₀_isEmpty p _ (analyticSh_isEmpty X hX V))
    (fun V => completion₀_isEmpty p _ (hyperType_isEmpty X hX V))
  exact SSetW.isWeakEquivalence_of_isIso _

omit [∀ n, IsLocallyNoetherian ((Xs X).obj n)] in
/-- **The literal completed `compMid` goal when `X_0` is empty.** -/
theorem compMidGoal_of_empty (hX : IsEmpty (X.obj (op ⦋0⦌)).left) :
    SSetW.IsWeakEquivalence ((holim (SimplicialRigidHypercover ℂ (Xs X))).map
      (Functor.whiskerRight (compMid X) (completionFunctor₀ p))) := by
  have := holim_map_isIso_of_empty (Functor.whiskerRight (compMid X) (completionFunctor₀ p))
    (fun V => completion₀_isEmpty p _ (singRetS_isEmpty X hX V))
    (fun V => completion₀_isEmpty p _ (retS_isEmpty X hX V))
  exact SSetW.isWeakEquivalence_of_isIso _

end empty

end HolimTot

end StableAdams.EtaleHomotopyType
