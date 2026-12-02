module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Discrete.CoordinateEquiv
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Discrete.Reindex
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# Coordinates of reindexed May data: the singleton formulas

For a pointed map `d` and a May object `a`, the singleton objects of the reindexed object
`a.reindex d` are the fibre objects `a_{A_s}`, `A_s = d^*{s}` (`reindex_coord_x`), and the singleton
label at `s` of a reindexed arrow `(o, g) ⟶ (o', g')` is the conjugate
`c_{A_s}⁻¹ (⊗_{t ∈ A_s} g_t) c'_{A_s}` by the coordinates `c` of the source and `c'` of the target
(`reindex_label`).

The full coordinate formula `C_S = b_S⁻¹ σ_d(S) c_A` of Lemma 3.8, with `σ_d(S)` the permutation
`GammaSpaceHomotopyTheory.FinPt.fibreSort`, is not proved for this model.
-/

universe u

open Classical

namespace StableAdams.AlgebraicPermutativeCategories

open StrictPermCat

variable {𝒜 : StrictPermCat.{u}} {m n : ℕ}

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
