module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.BlockHomotopy.TargetCoordinate
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Equivariance of the block homotopy

* `mcLin_eq_coneLin`: linear mapping-cone map is the cone map of the row action;
* `xMC_actR`: the realized `GL` action in cone coordinates, every rank (`linD`);
* `toSph_flatB`: the flattened finite block vector is iterated block smash of the blocks;
* `toSph_linD`: the row action is sphere action through `glG`;
* **`blkH_act`**: the block homotopy intertwines the blockwise realized action with sphere action by the
  block sum `blockIt` of the `glG` labels, at every box parameter.
-/

open CategoryTheory StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle unitInterval
open StableAdams.SimplicialSpaceRealization (MCone mcA mcBase)

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

theorem mcLin_eq_coneLin {k : ℕ} (M : GL (Fin k) ℂ) (z : MCone (iota k)) :
    (mcLin M z : MCone (iota k)) = coneLin (rowLin M) z := by
  obtain ⟨y, rfl⟩ := Quot.exists_rep z
  rcases y with _ | a | ⟨u, τ⟩ <;> rfl

/-- The linear map of a realized label on a block, every rank. -/
def linD : ∀ k, PDGL.GP k → (V k ≃L[ℂ] V k)
  | 0, _ => ContinuousLinearEquiv.refl ℂ _
  | k + 1, g => rowLin (glPtMulEquiv (k + 1) g)

theorem xMC_actR : ∀ (k : ℕ) (x : dglBlock.Xr k) (g : PDGL.GP k),
    xMC k (dglBlock.actR k x g) = coneLin (linD k g) (xMC k x)
  | 0, _, _ => rfl
  | k + 1, x, g => (xrMC_actR k x g).trans (mcLin_eq_coneLin _ _)

/-- **The flattened finite block vector is the iterated block smash of the blocks.** -/
theorem toSph_flatB : ∀ (k : ℕ) (d : Fin k → ℕ) (w : ∀ b, Fin (d b) → ℂ),
    toSph (rkSum k d) ↑(flatB k d w) = smashIt k d (fun b => toSph (d b) ↑(w b))
  | 0, _, _ => rfl
  | k + 1, d, w => by
    change _ = tT (d 0) _ (toSph (d 0) ↑(w 0), smashIt k (fun t => d t.succ) (fun t => toSph _ ↑(w t.succ)))
    rw [← toSph_flatB k (fun t => d t.succ) (fun t => w t.succ)]
    exact (eq_of_heq (Sigma.mk.inj_iff.1 (tT_toSph _ _ _ _)).2).symm

/-- **The row action is sphere action through `glG`**, every rank. -/
theorem toSph_linD : ∀ (k : ℕ) (g : PDGL.GP k) (p : OnePoint (V k)),
    toSph k (OnePoint.map (linD k g) p) = (sphGL k).act (toSph k p) (glG k g)
  | 0, _, _ => rfl
  | _ + 1, _, p => map_rowLin_eq _ p

/-- **Equivariance of the block homotopy.** -/
theorem blkH_act (k : ℕ) (d : Fin k → ℕ) (x : ∀ b, dglBlock.Xr (d b)) (g : ∀ b, PDGL.GP (d b)) (sg : I) :
    blkH k d (fun b => dglBlock.actR (d b) (x b) (g b)) sg =
      (sphGL (rkSum k d)).act (blkH k d x sg) (blockIt k d fun b => glG (d b) (g b)) := by
  have hx : bstr k d (fun b => dglBlock.actR (d b) (x b) (g b)) = fun b => coneLin (linD (d b) (g b)) (bstr k d x b) :=
    funext fun b => xMC_actR _ _ _
  unfold blkH
  rw [hx, blockF_lin d (tM k) (tC k) (tC_mem k) (tC_mono k) (tC_zero k) (fun b => linD (d b) (g b))]
  generalize blockF d (tM k) (tC k) (tC_mem k) (bstr k d x, fun _ _ => sg) = p
  induction p using OnePoint.rec with
  | infty =>
    change toSph _ OnePoint.infty = (sphGL _).act (toSph _ OnePoint.infty) _
    rw [toSph_infty]
    exact (sphGL_base _ _).symm
  | coe w =>
    change toSph _ ((flatB k d fun b => linD (d b) (g b) (w b) : Fin (rkSum k d) → ℂ) : OnePoint (Fin (rkSum k d) → ℂ)) =
      (sphGL _).act (toSph _ ((flatB k d w : Fin (rkSum k d) → ℂ) : OnePoint (Fin (rkSum k d) → ℂ))) _
    rw [toSph_flatB, toSph_flatB, ← smashIt_act]
    congr 1
    funext b
    exact toSph_linD (d b) (g b) ((w b : V (d b)) : OnePoint (V (d b)))
