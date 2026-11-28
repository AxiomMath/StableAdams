module

public import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.EdgeLoopGenerators
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Edge loops in the realization of the nerve of a group

Realized simplices are natural in the simplicial set (`simplex_naturality`), and the standard
`1`-simplex is parametrized by its second coordinate (`eq_seg`, `eq_segP`). For a group `G`,
`edg g` is the edge of `N(B G)` with label `g`, and `E g = edgeLoop (edg g)` is its edge loop in
`π₁ |N(B G)|`.
-/

open CategoryTheory Simplicial Opposite
open scoped unitInterval Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.EdgePathPresentation.EdgePres

open SSet RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.KanCx StableAdams.GammaSpaceHomotopyTheory.SingularCube GroupNerveKanComplex.GroupNerve
  StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.EdgePath

/-! ### Naturality of realized simplices and edge loops -/

lemma simplex_naturality {K L : SSet.{u}} (f : K ⟶ L) {n : ℕ} (s : K _⦋n⦌) :
    simplex (f.app _ s) = (SSet.toTop.map f).hom.comp (simplex s) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (sSetTopAdj.unit.naturality f)
    (op ⦋n⦌)) s
  unfold simplex
  erw [h]
  rfl

/-! ### The orientation of the chosen homeomorphism `Δ¹ ≅ I¹` -/

lemma eq_seg (z : stdSimplex ℝ (Fin 2)) : z = SingularMul.seg (coord1 z) := by
  apply Subtype.ext
  funext k
  fin_cases k
  · have h := z.2.2
    rw [Fin.sum_univ_two] at h
    change z.1 0 = 1 - z.1 1
    linarith
  · rfl

lemma segP01 (s : I) : segP (0 : Fin 2) 1 s = SingularMul.seg s := by
  have : (![0, 1] : Fin 2 → Fin 2) = id := by
    funext k; fin_cases k <;> rfl
  rw [segP_apply, this, stdSimplex.map_id_apply]

lemma eq_segP (z : stdSimplex ℝ (Fin 2)) : z = segP 0 1 (coord1 z) := by
  rw [segP01]; exact eq_seg z

/-! ### The nerve of a group -/

section Nerve

variable {G : Type u} [Group G]

/-- The edge of `N(B G)` with label `g`. -/
def edg (g : G) : (nerve (SingleObj G)) _⦋1⦌ :=
  ComposableArrows.mk₁ (show SingleObj.star G ⟶ SingleObj.star G from g)

lemma lab_edg (g : G) : lab (edg g) 0 1 (Fin.zero_le _) = g := rfl

/-- **The edge loop of the label `g`** in `π₁ |N(B G)|`. -/
def E (g : G) : FundamentalGroup |nerve (SingleObj G)| (vertex (star0 (G := G))) :=
  edgeLoop eq_star0 (edg g)

end Nerve

end StableAdams.GammaSpaceHomotopyTheory.EdgePathPresentation.EdgePres
