module

public import StableAdams.AlgebraicTopology.Quasicategory.Slice.VertexSlice
import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.ContractibleFiber

@[expose] public section

/-!
# The endpoint boundary obstruction

For a quasicategory `Z` and a boundary `b : ∂Δ[k + 1] → Z` (`k ≥ 1`) from `x = b(0)` to `y = b(k + 1)`,
if the right mapping space `Map^R_Z(x, y)` lifts every boundary to the point, then `b` extends to
`Δ[k + 1] → Z` with restriction exactly `b`: transpose to a boundary problem for the right fibration
`Z_{/y} → Z` over the initial face, whose only fiber used — over `x` — is `Map^R_Z(x, y)`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace OrdJoin

universe u

open SSet SSet.stdSimplex ContrFiber

variable {Z : SSet.{u}} [Quasicategory Z] {k : ℕ}

/-- **The endpoint boundary extension.** -/
theorem endpoint_boundary_extension (hk : 1 ≤ k) (y : Z _⦋0⦌) (b : (boundary.{u} (k + 1 + 0) : SSet.{u}) ⟶ Z)
    (hb : sufIncl (boundary.{u} k) ⊤ ≫ Subcomplex.homOfLE join_boundary_top_le_boundary ≫ b = vtx y)
    (hmap : ∀ m : ℕ, HasLiftingProperty (boundary.{u} m).ι
      (terminal.from (rightMap ((bInit b).app _ (stdSimplex.const k 0 (op ⦋0⦌))) y))) :
    ∃ β : (Δ[k + 1 + 0] : SSet.{u}) ⟶ Z, (boundary (k + 1 + 0)).ι ≫ β = b := by
  let x := (bInit b).app _ (stdSimplex.const k 0 (op ⦋0⦌))
  have hq := (endProj_rightFibration y).1
  have hF : FiberLiftsAt (endProj y) x := by
    intro m u hu
    have pb := rightMap_isPullback x y
    let w : (boundary.{u} m : SSet.{u}) ⟶ rightMap x y := pb.lift u (const (obj₀Equiv.symm 0)) (by
      rw [hu, comp_const])
    have sq : CommSq w (boundary m).ι (terminal.from _) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
    have := hmap m
    refine ⟨sq.lift ≫ rightMapIncl x y, ?_, ?_⟩
    · rw [← Category.assoc, sq.fac_left]
      exact pb.lift_fst _ _ _
    · rw [Category.assoc, pb.w, ← Category.assoc, comp_const]
  obtain ⟨v, hv₁, hv₂⟩ := boundary_lift_pos (endProj y) hq hk (bTrans y b hb) (bInit b) hF (bTrans_proj y b hb)
  exact ⟨((boundaryLiftEquiv y b hb) ⟨v, hv₁, hv₂⟩).1, ((boundaryLiftEquiv y b hb) ⟨v, hv₁, hv₂⟩).2⟩

end OrdJoin

end StableAdams.SectionedFibrationClassification
