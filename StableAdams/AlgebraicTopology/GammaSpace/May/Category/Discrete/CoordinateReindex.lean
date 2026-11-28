module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Discrete.CoordinateEquiv
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Discrete.Reindex
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# Coordinates of reindexed May data: the ordered-fiber and conjugation formulas

  `C_S = b_S⁻¹ σ_d(S) c_A`,  `b_S⁻¹ = ⊗_{s ∈ S} c_{A_s}⁻¹`,

where `σ_d(S)` is the comparison coordinate of the reindexed standard object `d_*(std x)`: an arrow
`⊗_{s ∈ S} w_{A_s} ⟶ w_A` depending only on the singleton objects `x` (the block permutation from
the concatenated ordered fibers to the total order). The singleton label of a reindexed arrow
`(o, g) ⟶ (o', g')` at `s` is the conjugate `c_{A_s}⁻¹ (⊗_{t ∈ A_s} g_t) c'_{A_s}`, with `c'` the
coordinates of the target, i.e. of the current source acted on.
-/

universe u

open Classical

namespace StableAdams.AlgebraicPermutativeCategories

open StrictPermCat

variable {𝒜 : StrictPermCat.{u}} {m n : ℕ}

lemma reindex_sing (d : PtMap m n) (a : MayOb 𝒜 m) (s : Fin n) : (a.reindex d).sing s = a.a (d.pre {s}) := rfl

/-- The singleton objects of a reindexed May object are the fiber objects `a_{A_s}`. -/
theorem reindex_coord_x (d : PtMap m n) (a : MayOb 𝒜 m) (s : Fin n) :
    (MayCoord.ofOb (a.reindex d)).x s = a.a (d.pre {s}) := rfl

/-- The singleton label at `s` of a
reindexed May arrow is the conjugate `c_{A_s}⁻¹ (⊗_{t ∈ A_s} g_t) c'_{A_s}` of the fiber labels by
the source and target coordinates. -/
theorem reindex_label (d : PtMap m n) {a b : MayOb 𝒜 m} (f : MayHom a b) (s : Fin n) :
    (f.reindex d).α {s} = 𝒜.cmp (𝒜.cmp (𝒜.invM ((MayCoord.ofOb a).e (d.pre {s})))
      (fT (MayHom.toLab f).1 (sl (d.pre {s})))) ((MayCoord.ofOb b).e (d.pre {s})) := by
  show f.α (d.pre {s}) = 𝒜.cmp (𝒜.cmp (𝒜.invM (𝒜.invM (a.γ (d.pre {s})))) (fT (MayHom.toLab f).1 (sl (d.pre {s}))))
    (𝒜.invM (b.γ (d.pre {s})))
  rw [invM_invM (a.iso_γ _)]
  conv_lhs => rw [← MayHom.ofLab_toLab f]
  rw [MayHom.ofLab_α]

end StableAdams.AlgebraicPermutativeCategories
