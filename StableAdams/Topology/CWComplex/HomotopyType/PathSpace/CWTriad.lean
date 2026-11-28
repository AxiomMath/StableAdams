module

public import StableAdams.Topology.CWComplex.HomotopyType.Domination
public import StableAdams.Topology.CWComplex.HomotopyType.PathSpace.TriadEquivalence
import StableAdams.Topology.CWComplex.HomotopyType.PathSpace.CWTriadReplacement
import StableAdams.Topology.CWComplex.HomotopyType.PathSpace.MetricRealizationTriad
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Endpoint path spaces of CW triads have CW homotopy type

Let `Y ⊆ Z` be a Hausdorff CW complex
(`Z` Hausdorff) with subcomplexes `U, V`. In the ordinary compact-open topology the actual mapping
subspace `{γ : I → Y | γ 0 ∈ U, γ 1 ∈ V}` (`Triad.PathSpace`) has Hausdorff CW homotopy type,
including all path components and the empty case, with no local finiteness or countability
hypothesis.

Proof: the CW-triad weak simplicial replacement
(`CWTriadReplacement.cw_triad_weak_simplicial_replacement`) gives an actual triad homotopy
equivalence `(Y; U, V) ≃ (P_w K; P_w L₀, P_w L₁)`; postcomposition gives a
homotopy equivalence of endpoint path spaces (`Triad.TriadHtpyEquiv.pathHomotopyEquiv`); the weak
endpoint path space has CW type (`MetricTriadPathCW.weak_triad_hasCWType`, via the weak/metric
comparison, interpolation, nerve domination and the singular-counit domination theorem); transport
along the homotopy equivalence finishes. The singular counit of the path space is then also a
homotopy equivalence (`counit_of_hasCWType`).
-/

open Set Topology
open scoped unitInterval

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.CWFinitePathTriad

open StableAdams.ArithmeticFractureSquare.Realization StableAdams.ArithmeticFractureSquare.Triad

variable {Z : Type u} [TopologicalSpace Z] [T2Space Z] {Y : Set Z} [Topology.CWComplex Y]

/-- The part of `Y` lying in a subcomplex. -/
abbrev part (U : Topology.CWComplex.Subcomplex Y) : Set Y := {y : Y | (y : Z) ∈ (U : Set Z)}

/-- The ordinary compact-open endpoint path space of a Hausdorff CW
triad has Hausdorff CW homotopy type, and its singular counit is a homotopy equivalence. -/
theorem cw_finite_path_triad_type (U V : Topology.CWComplex.Subcomplex Y) :
    StableAdams.ArithmeticFractureSquare.CWHEP.HasCWType (PathSpace (part U) (part V)) ∧
      ∃ e : ContinuousMap.HomotopyEquiv
          (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of (PathSpace (part U) (part V)))))
          (TopCat.of (PathSpace (part U) (part V))),
        e.toFun = StableAdams.ArithmeticFractureSquare.CWDomination.counit (TopCat.of (PathSpace (part U) (part V))) := by
  obtain ⟨J, K, L₀, L₁, h₀, h₁, f, g, H, G, hf₀, hf₁, -, hg₀, hg₁, -, hH₀, hH₁, -, hG₀, hG₁, -⟩ :=
    CWTriadReplacement.cw_triad_weak_simplicial_replacement U V
  have e₀ := MetricTriadPathCW.weakSub_eq_range_incl K h₀
  have e₁ := MetricTriadPathCW.weakSub_eq_range_incl K h₁
  let E : TriadHtpyEquiv (part U) (part V) (MetricTriadPathCW.weakSub K L₀)
      (MetricTriadPathCW.weakSub K L₁) :=
    { f := f
      g := g
      f_U := e₀ ▸ hf₀
      f_V := e₁ ▸ hf₁
      g_U := e₀ ▸ hg₀
      g_V := e₁ ▸ hg₁
      left := H
      right := G
      left_U := fun s y hy => hH₀ s y hy
      left_V := fun s y hy => hH₁ s y hy
      right_U := fun s x hx => e₀ ▸ hG₀ s x (e₀ ▸ hx)
      right_V := fun s x hx => e₁ ▸ hG₁ s x (e₁ ▸ hx) }
  have hcw : StableAdams.ArithmeticFractureSquare.CWHEP.HasCWType (PathSpace (part U) (part V)) :=
    MetricTriadPathCW.hasCWType_of_homotopyEquiv E.pathHomotopyEquiv
      (MetricTriadPathCW.weak_triad_hasCWType K L₀ L₁)
  exact ⟨hcw, MetricTriadPathCW.counit_of_hasCWType hcw⟩

end StableAdams.ArithmeticFractureSquare.CWFinitePathTriad
