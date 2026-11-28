module

public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.ContractibleFiber
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.Fibration
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# coCartesian fibrations with Kan fibers contract over simplices

A coCartesian fibration `p : V → S` over a quasicategory whose strict fibers are Kan is a left
fibration: given an edge `e : x → z`, a coCartesian lift `ℓ : x → y` of its base edge and the outer horn
criterion give a triangle `(ℓ, h, e)` with `h` in the fiber over the target, which is coCartesian since
the fiber is Kan; composites of coCartesian edges are coCartesian, so every edge is coCartesian, and
left horns lift. For a base simplex `τ : Δ[r] → S`, the inclusion of the last fiber into
`V_τ = V ×_S Δ[r]` is a simplicial homotopy equivalence: lifting the contraction
`c : Δ[r] × Δ[1] → Δ[r]` (constant on the last vertex) against the left fibration `V_τ → Δ[r]` gives a
homotopy from the identity to a retraction onto the last fiber, constant on that fiber.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace KanFib

open SSet CoCart PrefixSlice CompFilt

variable {E B : SSet.{u}} (q : E ⟶ B)

/-- The two descriptions of the strict fiber agree. -/
lemma fib_eq (b : B _⦋0⦌) : CoCart.fib q b = ContrFiber.fib q b := by
  ext U σ
  change q.app U σ = B.map (SimplexCategory.const U.unop ⦋0⦌ 0).op b ↔
    q.app U σ ∈ (Subcomplex.range (yonedaEquiv.symm b : (Δ[0] : SSet.{u}) ⟶ B)).obj U
  constructor
  · intro h; rw [h]; exact ContrFiber.const_mem_range b
  · rintro ⟨x, hx⟩
    rw [← hx]
    change B.map (stdSimplex.objEquiv x).op b = _
    have e : stdSimplex.objEquiv x = U.unop.const _ 0 := by
      ext i : 3
      exact Subsingleton.elim (α := Fin 1) _ _
    rw [e]

variable [Quasicategory B]

/-! ### Contraction of a left fibration over a simplex onto its last fiber -/

section Contraction

variable (r : ℕ)

/-- The vertex `j` of `Δ[n]`. -/
abbrev vtx {n : ℕ} (j : Fin (n + 1)) : (Δ[n] : SSet.{u}) _⦋0⦌ := stdSimplex.const n j (op ⦋0⦌)

variable {r}

variable {C : SSet.{u}} (π : C ⟶ Δ[r])

/-- The last fiber of `π : C → Δ[r]`. -/
abbrev lastFib : C.Subcomplex := ContrFiber.fib π (vtx (Fin.last r))

/-- The inclusion at an endpoint of the cylinder. -/
def endIncl (X : SSet.{u}) (j : Fin 2) : X ⟶ X ⊗ Δ[1] := lift (𝟙 X) (SSet.const (vtx j))

lemma objEquiv_vtx_apply {U : SimplexCategoryᵒᵖ} {n : ℕ} (j : Fin (n + 1)) (k) :
    (stdSimplex.objEquiv ((Δ[n] : SSet.{u}).map (U.unop.const ⦋0⦌ 0).op (vtx j))).toOrderHom k = j := rfl

end Contraction

end KanFib

end StableAdams.SectionedFibrationClassification
