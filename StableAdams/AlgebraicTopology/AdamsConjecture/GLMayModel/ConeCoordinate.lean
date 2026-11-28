module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.MayObject
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.NAryFold
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLFactor
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.MinRadiusNormalization
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.BlockFamily.ExtremeDecompositions
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.RadiusConeVector
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cone coordinates of the realized `(D, GL)` objects in every rank, and flattening of block vectors

* `xMC k x`: the mapping-cone coordinate `xrMC` in positive rank, the cone vertex `a` (radius `1`, empty vector)
  in rank zero (`rad_xMC_zero`);
* **`rad_xMC_tXR`**: the realized tensor has radius `min` in every pair of ranks (unit laws in rank zero);
* `flatB`, `toSph`: concatenation of block vectors and the passage to the graded spheres;
* **`tT_toSph`**: the graded block smash of two finite vectors is their concatenation (all ranks);
* **`smashIt_sphD_pos`**, `smashIt_sphD_zero`: the iterated block smash of the blockwise `sphD` is
  the flattened vector of the block cone vectors when all block radii are nonzero, and the
  basepoint otherwise.
-/

open CategoryTheory StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
open StableAdams.SimplicialSpaceRealization (MCone mcA mcBase)

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

/-- The cone coordinate of a realized `(D, GL)` object, every rank. -/
def xMC : ∀ k, dglBlock.Xr k → MCone (iota k)
  | 0, _ => mcA (fun i => i.elim0)
  | k + 1, x => xrMC k x

theorem rad_xMC_zero (x : dglBlock.Xr 0) : (rad (xMC 0 x) : ℝ) = 1 := rfl

theorem rad_xMC_le (k : ℕ) (x : dglBlock.Xr k) : (rad (xMC k x) : ℝ) ≤ 1 := (rad (xMC k x)).2.2

theorem rad_xMC_cast {j k : ℕ} (e : j = k) (y : dglBlock.Xr j) :
    (rad (xMC k (e ▸ y)) : ℝ) = rad (xMC j y) := by
  subst e; rfl

/-- **The radius of the realized tensor is the minimum**, in every pair of ranks. -/
theorem rad_xMC_tXR : ∀ (i j : ℕ) (x : dglBlock.Xr i) (y : dglBlock.Xr j),
    (rad (xMC (i + j) (dglBlock.tXR i j x y)) : ℝ) = min (rad (xMC i x) : ℝ) (rad (xMC j y))
  | i, 0, x, y => by
    rw [BlockPres.tXR_unit_right, rad_xMC_zero, min_eq_left (rad_xMC_le i x)]
    rfl
  | 0, j + 1, x, y => by
    rw [BlockPres.tXR_unit_left, rad_xMC_cast, rad_xMC_zero, min_eq_right (rad_xMC_le _ y)]
  | i + 1, j + 1, x, y => rad_xrMC_tXR x y

/-- Concatenation of block vectors. -/
def flatB : ∀ (k : ℕ) (d : Fin k → ℕ), (∀ b, Fin (d b) → ℂ) → Fin (rkSum k d) → ℂ
  | 0, _, _ => Fin.elim0
  | k + 1, d, w => Fin.append (w 0) (flatB k (fun t => d t.succ) (fun t => w t.succ))

/-- The passage from `(ℂ^N)⁺` to the graded sphere. -/
def toSph : ∀ N, OnePoint (Fin N → ℂ) → SphT N
  | 0, _ => PUnit.unit
  | _ + 1, p => p

theorem toSph_infty : ∀ N, toSph N OnePoint.infty = sphBase N
  | 0 => rfl
  | _ + 1 => rfl

theorem sig_castT {a b : ℕ} (h : a = b) (x : SphT a) : (⟨a, x⟩ : Σ k, SphT k) = ⟨b, castT h x⟩ := by
  subst h; rfl

theorem toSph_sigF {a b : ℕ} (e : a = b) (u : Fin a → ℂ) (w : Fin b → ℂ) (h : ∀ i, u i = w (Fin.cast e i)) :
    (⟨a, toSph a (u : OnePoint (Fin a → ℂ))⟩ : Σ k, SphT k) = ⟨b, toSph b (w : OnePoint (Fin b → ℂ))⟩ := by
  subst e
  have : u = w := funext h
  subst this; rfl

/-- **The graded block smash of two finite vectors is their concatenation**, all ranks. -/
theorem tT_toSph : ∀ (i j : ℕ) (v : Fin i → ℂ) (w : Fin j → ℂ),
    (⟨i + j, tT i j (toSph i (v : OnePoint (Fin i → ℂ)), toSph j (w : OnePoint (Fin j → ℂ)))⟩ : Σ k, SphT k) =
      ⟨i + j, toSph (i + j) ((Fin.append v w : Fin (i + j) → ℂ) : OnePoint (Fin (i + j) → ℂ))⟩
  | i, 0, v, w => by
    change (⟨i + 0, tT i 0 (_, sphBase 0)⟩ : Σ k, SphT k) = _
    rw [tT_zero_right]
    exact toSph_sigF (rfl : i = i + 0) v (Fin.append v w) fun k => by rw [Fin.append_right_nil v w rfl]; rfl
  | 0, j + 1, v, w => by
    refine (sig_castT (zero_add (j + 1)) _).trans ?_
    rw [show toSph 0 (v : OnePoint (Fin 0 → ℂ)) = sphBase 0 from rfl, tT_zero_left]
    exact (toSph_sigF (zero_add (j + 1)) _ w fun k => by rw [Fin.append_left_nil v w rfl]; rfl).symm
  | i + 1, j + 1, v, w => rfl

/-- The realized tensor of a block enumeration (`smashIt` recursion). -/
def rkWF : ∀ (k : ℕ) (d : Fin k → ℕ), (∀ b, dglBlock.Xr (d b)) → dglBlock.Xr (rkSum k d)
  | 0, _, _ => dglBlock.ptR 0
  | k + 1, d, x => dglBlock.tXR (d 0) (rkSum k (fun t => d t.succ)) (x 0) (rkWF k (fun t => d t.succ) fun t => x t.succ)

theorem sig_tXR {a b b' : ℕ} (x : dglBlock.Xr a) {y : dglBlock.Xr b} {y' : dglBlock.Xr b'}
    (h : (⟨b, y⟩ : Σ k, dglBlock.Xr k) = ⟨b', y'⟩) :
    (⟨a + b, dglBlock.tXR a b x y⟩ : Σ k, dglBlock.Xr k) = ⟨a + b', dglBlock.tXR a b' x y'⟩ := by
  obtain ⟨rfl, hy⟩ := Sigma.mk.inj_iff.1 h
  cases eq_of_heq hy
  rfl

/-- **The realized tensor over an enumeration is the ordered realized tensor along its list.** -/
theorem rkWF_ofFn {m : ℕ} (I : Fin m → ℕ) (x : ∀ u, dglBlock.Xr (I u)) : ∀ (k : ℕ) (e : Fin k → Fin m),
    (⟨rkSum k (fun t => I (e t)), rkWF k (fun t => I (e t)) (fun t => x (e t))⟩ : Σ k, dglBlock.Xr k) =
      ⟨GradedPermCat.lr I (List.ofFn e), rkWR I dglBlock x (List.ofFn e)⟩
  | 0, e => by rw [List.ofFn_zero]; rfl
  | k + 1, e => by
    rw [List.ofFn_succ]
    exact sig_tXR (x (e 0)) (rkWF_ofFn I x k (fun t => e t.succ))

/-- **The radius of the enumerated realized tensor** is the minimum of the block radii (and `1`). -/
theorem rad_rkWF : ∀ (k : ℕ) (d : Fin k → ℕ) (x : ∀ b, dglBlock.Xr (d b)),
    (rad (xMC (rkSum k d) (rkWF k d x)) : ℝ) = (List.ofFn fun b => (rad (xMC (d b) (x b)) : ℝ)).foldr min 1
  | 0, d, x => rfl
  | k + 1, d, x => by
    rw [List.ofFn_succ, List.foldr_cons, ← rad_rkWF k (fun t => d t.succ) (fun t => x t.succ)]
    exact rad_xMC_tXR _ _ _ _

theorem cvec_xMC_cast {j k : ℕ} (e : j = k) (y : dglBlock.Xr j) :
    cvec (xMC k (e ▸ y)) = cvec (xMC j y) ∘ Fin.cast e.symm := by
  subst e; rfl

/-- **The cone vector of the realized tensor is the concatenation** (positive radii), every pair of ranks. -/
theorem cvec_xMC_tXR : ∀ (i j : ℕ) (x : dglBlock.Xr i) (y : dglBlock.Xr j),
    (rad (xMC i x) : ℝ) ≠ 0 → (rad (xMC j y) : ℝ) ≠ 0 →
    cvec (xMC (i + j) (dglBlock.tXR i j x y)) = Fin.append (cvec (xMC i x)) (cvec (xMC j y))
  | i, 0, x, y, _, _ => by
    rw [BlockPres.tXR_unit_right, Fin.append_right_nil _ _ rfl]
    rfl
  | 0, j + 1, x, y, _, _ => by
    rw [BlockPres.tXR_unit_left, cvec_xMC_cast, Fin.append_left_nil]
    rfl
  | i + 1, j + 1, x, y, hx, hy => cvec_xrMC_tXR x y hx hy

theorem rad_xMC_pos {k : ℕ} (x : dglBlock.Xr k) (h : (rad (xMC k x) : ℝ) ≠ 0) : 0 < (rad (xMC k x) : ℝ) :=
  lt_of_le_of_ne (rad (xMC k x)).2.1 (Ne.symm h)

/-- Positive block radii give a positive radius of the enumerated realized tensor. -/
theorem rad_rkWF_ne : ∀ (k : ℕ) (d : Fin k → ℕ) (x : ∀ b, dglBlock.Xr (d b)),
    (∀ b, (rad (xMC (d b) (x b)) : ℝ) ≠ 0) → (rad (xMC (rkSum k d) (rkWF k d x)) : ℝ) ≠ 0
  | 0, d, x, _ => by change (rad (xMC 0 (dglBlock.ptR 0)) : ℝ) ≠ 0; rw [rad_xMC_zero]; exact one_ne_zero
  | k + 1, d, x, h => by
    change (rad (xMC _ (dglBlock.tXR _ _ (x 0) (rkWF k (fun t => d t.succ) fun t => x t.succ))) : ℝ) ≠ 0
    rw [rad_xMC_tXR]
    have h1 := rad_xMC_pos (x 0) (h 0)
    have h2 := rad_xMC_pos _ (rad_rkWF_ne k (fun t => d t.succ) (fun t => x t.succ) fun t => h t.succ)
    exact (lt_min h1 h2).ne'

/-- **The cone vector of the enumerated realized tensor is the flattened block vector.** -/
theorem cvec_rkWF : ∀ (k : ℕ) (d : Fin k → ℕ) (x : ∀ b, dglBlock.Xr (d b)),
    (∀ b, (rad (xMC (d b) (x b)) : ℝ) ≠ 0) →
    cvec (xMC (rkSum k d) (rkWF k d x)) = flatB k d (fun b => cvec (xMC (d b) (x b)))
  | 0, d, x, _ => funext fun i => i.elim0
  | k + 1, d, x, h => by
    change cvec (xMC _ (dglBlock.tXR _ _ (x 0) (rkWF k (fun t => d t.succ) fun t => x t.succ))) = _
    rw [cvec_xMC_tXR _ _ _ _ (h 0) (rad_rkWF_ne k _ _ fun t => h t.succ),
      cvec_rkWF k (fun t => d t.succ) (fun t => x t.succ) fun t => h t.succ]
    rfl

/-- **`sphD` is the cone-to-sphere map of the cone coordinate**, every rank. -/
theorem sphD_eq_coneSph : ∀ (k : ℕ) (x : dglBlock.Xr k), sphD k x = toSph k (coneSph (xMC k x))
  | 0, _ => rfl
  | k + 1, x => dXr_eq_coneSph_xrMC k x

/-- A vanishing block radius makes the radius of the enumerated realized tensor vanish. -/
theorem rad_rkWF_zero : ∀ (k : ℕ) (d : Fin k → ℕ) (x : ∀ b, dglBlock.Xr (d b)),
    (∃ b, (rad (xMC (d b) (x b)) : ℝ) = 0) → (rad (xMC (rkSum k d) (rkWF k d x)) : ℝ) = 0
  | 0, _, _, ⟨b, _⟩ => b.elim0
  | k + 1, d, x, ⟨b, hb⟩ => by
    change (rad (xMC _ (dglBlock.tXR _ _ (x 0) (rkWF k (fun t => d t.succ) fun t => x t.succ))) : ℝ) = 0
    rw [rad_xMC_tXR]
    refine Fin.cases (motive := fun b => (rad (xMC (d b) (x b)) : ℝ) = 0 → _) (fun h0 => ?_) (fun t ht => ?_) b hb
    · rw [h0]; exact min_eq_left (rad _).2.1
    · rw [rad_rkWF_zero k (fun t => d t.succ) (fun t => x t.succ) ⟨t, ht⟩]; exact min_eq_right (rad _).2.1

/-- **`sphD` of the enumerated realized tensor, degenerate case**: the basepoint. -/
theorem sphD_rkWF_zero (k : ℕ) (d : Fin k → ℕ) (x : ∀ b, dglBlock.Xr (d b))
    (h : ∃ b, (rad (xMC (d b) (x b)) : ℝ) = 0) : sphD (rkSum k d) (rkWF k d x) = sphBase (rkSum k d) := by
  rw [sphD_eq_coneSph, coneSph_of_rad_zero _ (rad_rkWF_zero k d x h), toSph_infty]

/-- **`sphD` of the enumerated realized tensor, interior case**: the minimum-radius normalization of the
flattened block cone vectors. -/
theorem sphD_rkWF_pos (k : ℕ) (d : Fin k → ℕ) (x : ∀ b, dglBlock.Xr (d b))
    (h : ∀ b, (rad (xMC (d b) (x b)) : ℝ) ≠ 0) :
    sphD (rkSum k d) (rkWF k d x) = toSph (rkSum k d)
      ↑((((rad (xMC (rkSum k d) (rkWF k d x)) : ℝ))⁻¹ : ℂ) • flatB k d (fun b => cvec (xMC (d b) (x b)))) := by
  rw [sphD_eq_coneSph, coneSph_eq_cvec]
  simp only [rad_rkWF_ne k d x h, ↓reduceIte]
  rw [cvec_rkWF k d x h]

theorem sphD_eq_finPt {k : ℕ} (x : dglBlock.Xr k) (h : (rad (xMC k x) : ℝ) ≠ 0) :
    sphD k x = toSph k ↑(finPt (coneSph (xMC k x))) := by
  rw [sphD_eq_coneSph]
  congr 1
  induction hc : coneSph (xMC k x) using OnePoint.rec with
  | infty => exact absurd hc (coneSph_ne_of_rad _ h)
  | coe w => rfl

/-- **The iterated block smash of the blockwise `sphD`, interior case**: the flattened block vectors. -/
theorem smashIt_sphD_pos : ∀ (k : ℕ) (d : Fin k → ℕ) (x : ∀ b, dglBlock.Xr (d b)),
    (∀ b, (rad (xMC (d b) (x b)) : ℝ) ≠ 0) →
    smashIt k d (fun b => sphD (d b) (x b)) = toSph (rkSum k d) ↑(flatB k d (fun b => finPt (coneSph (xMC (d b) (x b)))))
  | 0, _, _, _ => rfl
  | k + 1, d, x, h => by
    change tT (d 0) _ (sphD (d 0) (x 0), smashIt k (fun t => d t.succ) (fun t => sphD (d t.succ) (x t.succ))) = _
    rw [sphD_eq_finPt (x 0) (h 0), smashIt_sphD_pos k (fun t => d t.succ) (fun t => x t.succ) fun t => h t.succ]
    exact eq_of_heq (Sigma.mk.inj_iff.1 (tT_toSph _ _ _ _)).2

/-- **The iterated block smash of the blockwise `sphD`, degenerate case**: the basepoint (a vanishing radius
occurs only in positive rank). -/
theorem smashIt_sphD_zero (k : ℕ) (d : Fin k → ℕ) (x : ∀ b, dglBlock.Xr (d b))
    (h : ∃ b, (rad (xMC (d b) (x b)) : ℝ) = 0) :
    smashIt k d (fun b => sphD (d b) (x b)) = sphBase (rkSum k d) := by
  obtain ⟨b, hb⟩ := h
  have hpos : 0 < d b := by
    rcases Nat.eq_zero_or_pos (d b) with h0 | h0
    · exfalso
      have : ∀ (j : ℕ) (y : dglBlock.Xr j), j = 0 → (rad (xMC j y) : ℝ) ≠ 0 := by
        rintro j y rfl; rw [rad_xMC_zero]; exact one_ne_zero
      exact this _ _ h0 hb
    · exact h0
  refine smashIt_base_of_pos k d _ b hpos ?_
  rw [sphD_eq_coneSph, coneSph_of_rad_zero _ hb, toSph_infty]

end StableAdams.SectionedFibrationClassification.FracQ
