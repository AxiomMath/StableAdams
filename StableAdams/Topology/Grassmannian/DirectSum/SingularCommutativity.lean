module

public import StableAdams.Topology.Grassmannian.DirectSum.Commutativity
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The swap and rank relabelling on `G∞`, and commutativity of the sum on points

* `swapG_swapG`: the coordinate swap is an involution;
* `reG h : G∞(a) ≃ₜ G∞(b)` for `h : a = b` (same projection, rank relabelled; no identification of types);
* `SG k = Sing G∞(k)`, and `isIso_singSwap`: `Sing(swapG)` is an isomorphism;
* `reGfun_sumGinf`: the interleaved sum `Q ⊕ P`, with its rank relabelled, is `swapG (P ⊕ Q)`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Opposite Simplicial Topology

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-! ### The swap involution -/

theorem swapG_swapG {k : ℕ} (P : Ginf k) : swapG k (swapG k P) = P := by
  apply Subtype.ext; funext i j
  rw [swapG_apply, swapG_apply, swapIdx_swapIdx, swapIdx_swapIdx]

/-! ### Rank relabelling -/

/-- Relabel the rank of a point of `G∞` along `a = b`. -/
def reGfun {a b : ℕ} (h : a = b) (P : Ginf a) : Ginf b := ⟨P.1, h ▸ P.2⟩

theorem reGfun_val {a b : ℕ} (h : a = b) (P : Ginf a) : (reGfun h P).1 = P.1 := rfl

/-- **Rank relabelling** `G∞(a) ≃ₜ G∞(b)` for `a = b`. -/
def reG {a b : ℕ} (h : a = b) : Ginf a ≃ₜ Ginf b where
  toFun := reGfun h
  invFun := reGfun h.symm
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by subst h; exact continuous_id
  continuous_invFun := by subst h; exact continuous_id

/-! ### `Sing` of the swap, and commutativity on points -/

/-- `Sing G∞(k)`. -/
abbrev SG (k : ℕ) : SSet.{0} := TopCat.toSSet.obj (TopCat.of (Ginf k))

/-- `Sing` of the swap. -/
abbrev singSwap (k : ℕ) : SG k ⟶ SG k := TopCat.toSSet.map (TopCat.ofHom (swapGC k))

instance isIso_singSwap (k : ℕ) : IsIso (singSwap k) := by
  refine ⟨⟨singSwap k, ?_, ?_⟩⟩ <;>
  · rw [← Functor.map_comp, ← TopCat.toSSet.map_id]
    congr 1
    ext P
    exact swapG_swapG P

/-- Commutativity of the interleaved sum on points, through the rank relabelling. -/
theorem reGfun_sumGinf {n m : ℕ} (P : Ginf n) (Q : Ginf m) :
    reGfun (Nat.add_comm m n) (sumGinf Q P) = swapG (n + m) (sumGinf P Q) :=
  Subtype.ext (sumGinf_comm P Q)

end StableAdams.ConnectiveComplexKTheory.KGeom
