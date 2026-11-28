module

public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.SerreFibration.HomotopySequence
public import StableAdams.Topology.Homotopy.HomotopyGroup.MapHom
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.FiniteLimits
import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Collapse
import StableAdams.AlgebraicTopology.Spectra.Sequential.FiberSequence.RealizedFiber
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped unitInterval Topology Topology.Homotopy Simplicial
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.GammaSpaceHomotopyTheory.Whitehead

noncomputable section
universe u

namespace StableAdams.FiberQuotientStableEquivalence

theorem fibration_factor_surjective
    {E B Q : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace Q]
    (p : C(E, B)) (b : B) (e : fiber p b) (hp : IsSerreFibration p)
    (j : C(E, Q)) (c : Q) (r : C(Q, B))
    (hj : ∀ x ∈ fiber p b, j x = c) (hr : r c = b) (hw : r.comp j = p) (n : ℕ) :
    Function.Surjective (StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup.HomotopyGroup.map
      (N := Fin (n + 1)) r hr) := by
  intro β
  obtain ⟨α, hα⟩ := project_surjective p e hp n β
  refine ⟨collapse (fiber p b) e c j hj α, ?_⟩
  have hc : StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup.HomotopyGroup.map r hr
      (collapse (fiber p b) e c j hj α) = project p e α := by
    induction α using Quotient.inductionOn with
    | h α =>
      apply congrArg (Quotient.mk _)
      apply GenLoop.ext
      intro z
      exact congrArg (fun h : C(E, B) ↦ h (α.val z)) hw
  exact hc.trans hα

theorem realized_collapse_const {P E T Q : SSet.{u}}
    (i : P ⟶ E) (t : P ⟶ T) (j : E ⟶ Q) (c : T ⟶ Q)
    (hT : IsTerminal T) (hw : i ≫ j = t ≫ c) (t₀ : |T|) :
    ∀ x ∈ Set.range (SSet.toTop.map i).hom,
      SSet.toTop.map j x = SSet.toTop.map c t₀ := by
  rintro _ ⟨z, rfl⟩
  have hmap : SSet.toTop.map i ≫ SSet.toTop.map j =
      SSet.toTop.map t ≫ SSet.toTop.map c := by
    rw [← SSet.toTop.map_comp, ← SSet.toTop.map_comp, hw]
  have he := congrArg (fun f : SSet.toTop.obj P ⟶ SSet.toTop.obj Q ↦ f z) hmap
  change SSet.toTop.map j (SSet.toTop.map i z) =
    SSet.toTop.map c (SSet.toTop.map t z) at he
  rw [he]
  exact congrArg (SSet.toTop.map c)
    (cg_terminal_elements (hT.isTerminalObj StableAdams.GammaSpaceHomotopyTheory.CGLimits.realCG _) t₀ _)

end StableAdams.FiberQuotientStableEquivalence
