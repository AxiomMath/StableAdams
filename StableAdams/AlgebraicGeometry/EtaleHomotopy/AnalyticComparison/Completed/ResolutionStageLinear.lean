module

public import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.AffineStage
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.ArtinComparisonHypercoverCech
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.Pointed
import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.ResolutionStage
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coherent points of the actual diagrams and the linear form of the stage premises

For `X` with locally noetherian terms and a `ℂ`-point `x₀` of `X_0` over `ℂ`:

* `shBaseCoh`: `V ↦ shBase X x₀ hx₀ V` is a coherent point of `analyticSh ℂ X` (`shBase_map`);
* `rhoCoh`: its image under `analyticρh` is a coherent point of `hyperType` (naturality of `ρ`);
* `muCoh`: its image under `μS` is a coherent point of `G₀ ⋙ singRetS`;
* `compMidCoh`: the image of `muCoh` under `compMid` is a coherent point of `G₀ ⋙ retS`.
  `ρ` and `compMid` are pointed for these.

Generic: **`stage_isWeak_iff_kStage`**. For a pointed `α` between coherently pointed diagrams, the
stage premise `holim (stageMap p α s)` is weak iff `holim` of the underlying map of the
augmentation-kernel module map `kStageMap α s` is weak (transport along `stageIso`).

Actual: **`rhoGoal_of_kStages`** and **`compMidGoal_of_kStages`**. The literal goals follow from the
linear stage premises on the augmentation-kernel module diagrams
`V ↦ KMod (ZMod p) (A^s S_h(V))` and its companions.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Simplicial HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.AlgebraicPermutativeCategories AnalyticMiddle LiftOver SimplicialZigzag HoLim StableAdams.ArithmeticFractureSquare.Totalization

section generic

variable {I : Type 1} [Category.{0} I] (p : ℕ)

/-- **The stage premise in linear form.** -/
theorem stage_isWeak_iff_kStage {F G : I ⥤ SSet.{0}} (bF : CoherentPoint F) (bG : CoherentPoint G)
    (α : F ⟶ G) (hα : ∀ i, (α.app i).app _ (bF.pt i) = bG.pt i) (s : ℕ) :
    SSetW.IsWeakEquivalence ((holim I).map (stageMap p α ⦋s⦌)) ↔
      SSetW.IsWeakEquivalence ((holim I).map (Functor.whiskerRight (kStageMap (R := ZMod p) α s)
        ((Functor.whiskeringRight _ _ _).obj (forget (ModuleCat.{0} (ZMod p)))))) := by
  have sq := congrArg (fun φ => (holim I).map φ) (stageIso_naturality (ZMod p) bF bG α hα s)
  simp only [Functor.map_comp] at sq
  have hF := @SSetW.isWeakEquivalence_of_isIso _ _ _
    (Functor.map_isIso (holim I) (stageIso (ZMod p) F bF s).hom)
  have hG := @SSetW.isWeakEquivalence_of_isIso _ _ _
    (Functor.map_isIso (holim I) (stageIso (ZMod p) G bG s).hom)
  constructor
  · intro h
    have h2 : SSetW.IsWeakEquivalence ((holim I).map (Functor.whiskerRight (kStageMap (R := ZMod p) α s)
        ((Functor.whiskeringRight _ _ _).obj (forget (ModuleCat.{0} (ZMod p))))) ≫
        (holim I).map (stageIso (ZMod p) G bG s).hom) := by
      rw [sq]; exact hF.comp h
    exact SSetW.IsWeakEquivalence.of_comp_left hG h2
  · intro h
    have h2 : SSetW.IsWeakEquivalence ((holim I).map (stageIso (ZMod p) F bF s).hom ≫
        (holim I).map (stageMap p α ⦋s⦌)) := by
      rw [← sq]; exact h.comp hG
    exact SSetW.IsWeakEquivalence.of_comp_right hF h2

end generic

section actual

variable (X : SimplicialObject (Over SpecC)) [∀ n, IsLocallyNoetherian ((Xs X).obj n)]
  (x₀ : SpecC ⟶ (Xs X).obj (op ⦋0⦌)) (hx₀ : x₀ ≫ (X.obj (op ⦋0⦌)).hom = 𝟙 _)

/-- The coherent point `shBase` of `S_h`. -/
def shBaseCoh : CoherentPoint (analyticSh ℂ X) :=
  ⟨fun V => shBase X x₀ hx₀ V, fun f => shBase_map X x₀ hx₀ f⟩

/-- Its image in the hypercover types. -/
def rhoCoh : CoherentPoint (SimplicialRigidHypercover.hyperType ℂ (Xs X)) :=
  ⟨fun V => ((analyticρh ℂ X).app V).app _ (shBase X x₀ hx₀ V), fun {V V'} f => by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app ((analyticρh ℂ X).naturality f) _)
      (shBase X x₀ hx₀ V)
    change _ = ((analyticρh ℂ X).app V').app _ (shBase X x₀ hx₀ V')
    rw [← shBase_map X x₀ hx₀ f]
    exact h.symm⟩

/-- Its image in the Čech singular objects. -/
def muCoh : CoherentPoint (G₀ ℂ (Xs X) ⋙ SimplicialRigidCover.singRetS ℂ X) :=
  ⟨fun V => ((μS X).app V).app _ (shBase X x₀ hx₀ V), fun {V V'} f => by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app ((μS X).naturality f) _)
      (shBase X x₀ hx₀ V)
    change _ = ((μS X).app V').app _ (shBase X x₀ hx₀ V')
    rw [← shBase_map X x₀ hx₀ f]
    exact h.symm⟩

/-- Its image in the Čech component objects. -/
def compMidCoh : CoherentPoint (G₀ ℂ (Xs X) ⋙ retS ℂ (Xs X)) :=
  ⟨fun V => ((compMid X).app V).app _ ((muCoh X x₀ hx₀).pt V), fun {V V'} f => by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app ((compMid X).naturality f) _)
      ((muCoh X x₀ hx₀).pt V)
    change _ = ((compMid X).app V').app _ ((muCoh X x₀ hx₀).pt V')
    rw [← (muCoh X x₀ hx₀).nat f]
    exact h.symm⟩

variable (p : ℕ)

include hx₀ in
/-- **The literal `ρ` goal from the linear stage premises.** -/
theorem rhoGoal_of_kStages
    (hs : ∀ s : ℕ, SSetW.IsWeakEquivalence ((holim (SimplicialRigidHypercover ℂ (Xs X))).map
      (Functor.whiskerRight (kStageMap (R := ZMod p) (analyticρh ℂ X) s)
        ((Functor.whiskeringRight _ _ _).obj (forget (ModuleCat.{0} (ZMod p))))))) :
    SSetW.IsWeakEquivalence ((holim (SimplicialRigidHypercover ℂ (Xs X))).map
      (Functor.whiskerRight (analyticρh ℂ X) (completionFunctor₀ p))) :=
  rhoGoal_of_stages X p x₀ hx₀ fun s =>
    (stage_isWeak_iff_kStage p (shBaseCoh X x₀ hx₀) (rhoCoh X x₀ hx₀) (analyticρh ℂ X)
      (fun _ => rfl) s.len).2 (hs s.len)

include hx₀ in
/-- **The literal `compMid` goal from the linear stage premises.** -/
theorem compMidGoal_of_kStages
    (hs : ∀ s : ℕ, SSetW.IsWeakEquivalence ((holim (SimplicialRigidHypercover ℂ (Xs X))).map
      (Functor.whiskerRight (kStageMap (R := ZMod p) (compMid X) s)
        ((Functor.whiskeringRight _ _ _).obj (forget (ModuleCat.{0} (ZMod p))))))) :
    SSetW.IsWeakEquivalence ((holim (SimplicialRigidHypercover ℂ (Xs X))).map
      (Functor.whiskerRight (compMid X) (completionFunctor₀ p))) :=
  compMidGoal_of_stages X p x₀ hx₀ fun s =>
    (stage_isWeak_iff_kStage p (muCoh X x₀ hx₀) (compMidCoh X x₀ hx₀) (compMid X)
      (fun _ => rfl) s.len).2 (hs s.len)

end actual

end HolimTot

end StableAdams.EtaleHomotopyType
