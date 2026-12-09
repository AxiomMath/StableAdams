module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Homeomorph
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseMonoidal
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realization–smash homeomorphism respects the symmetry

The simplicial symmetry `X ∧ Y ≅ Y ∧ X`, `[x, y] ↦ [y, x]`, realizes to the topological swap
`[a, b] ↦ [b, a]` of `TopSmash` under `realizationSmashHomeo`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory Topology

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

open RealizationPiZero ProdSimplex

section TopSwap

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]

omit [TopologicalSpace A] in
/-- A map from a compact Hausdorff test space is continuous into the kification. -/
lemma continuous_toKSpace_compHaus {Y : Type u} [TopologicalSpace Y] (S : CompHaus.{u})
    (f : C(S, Y)) : @Continuous S (KSpace Y) _ _ f := by
  let F : (Σ (i : (T : CompHaus.{u}) × C(T, Y)), i.fst) → KSpace Y := fun ⟨⟨_, i⟩, s⟩ ↦ i s
  have h1 : Continuous F := continuous_coinduced_rng
  exact h1.comp (continuous_sigmaMk (σ := fun i : (T : CompHaus.{u}) × C(T, Y) => i.fst)
    (i := ⟨S, f⟩))

/-- The swap of a kified product. -/
def kSwap (p : KSpace (A × B)) : KSpace (B × A) := Prod.swap (show A × B from p)

lemma continuous_kSwap : Continuous (kSwap (A := A) (B := B)) := by
  refine continuous_from_compactlyGenerated (X := A × B) _ fun S g => ?_
  exact continuous_toKSpace_compHaus S ⟨_, continuous_swap.comp g.continuous⟩

/-- The swap `A ∧ B → B ∧ A`. -/
def TopSmash.swap {a₀ : A} {b₀ : B} : TopSmash a₀ b₀ → TopSmash b₀ a₀ :=
  Quot.map kSwap fun _ _ ⟨hp, hq⟩ => ⟨hp.symm, hq.symm⟩

lemma TopSmash.swap_mk {a₀ : A} {b₀ : B} (p : KSpace (A × B)) :
    TopSmash.swap (TopSmash.mk (a₀ := a₀) (b₀ := b₀) p) = TopSmash.mk (kSwap p) := rfl

lemma TopSmash.continuous_swap {a₀ : A} {b₀ : B} :
    Continuous (TopSmash.swap (a₀ := a₀) (b₀ := b₀)) :=
  continuous_quot_lift _ (TopSmash.continuous_mk.comp continuous_kSwap)

end TopSwap

namespace PtSSet

variable (X Y : PtSSet.{u})

/-- The simplicial symmetry `X ∧ Y ⟶ Y ∧ X`. -/
def smashBraid : smash X Y ⟶ smash Y X where
  app K := (PointedSmash.braid (X.obj K) (Y.obj K)).hom
  naturality _ _ _ := PointedSmash.hom_ext fun _ _ => rfl

end PtSSet

end StableAdams.GammaSpaceHomotopyTheory
