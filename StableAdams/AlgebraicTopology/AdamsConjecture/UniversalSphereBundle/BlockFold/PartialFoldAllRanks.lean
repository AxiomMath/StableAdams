module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.TrivialOverSimplices
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.FiberSmash
public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.GradedSmash
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.ZeroRankInvariance
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.AllZeroBlock
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Uniform sphere coordinates and the all-zero case

* `csOf`, `sphToCS_eq_csOf`, **`csOf_tT`**, `csOf_ne_infty_zero`: the uniform coordinate `SphT i → CS (Fin i)` for every
  rank (zero included), and the block smash in these coordinates;
* `posSigma`: `Σ t ∈ PosIdx, Fin i_t ≃ Σ t, Fin i_t` (zero-rank coordinates carry no positive coordinates);
  `coordVec`, `csOf_eq_coordVec`: the coordinates of a point all of whose positive coordinates are
  finite;
* `weq_real_of_allZero`: for blocks all of whose ranks are zero, a map of strict quotient fibres
  that preserves the collapsed point is a cubical weak equivalence after realization.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaBar
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber
  StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.ArithmeticFractureSquare.ReducedLocalization OnePoint

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

/-! ### Uniform coordinates -/

/-- The coordinate of a sphere point, for every rank. -/
def csOf (i : ℕ) (y : SphT i) : CS (Fin i) := (ofT i y).1

theorem sphToCS_eq_csOf {i : ℕ} (h : 0 < i) (y : SphT i) : sphToCS h y = csOf i y := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rfl

theorem csOf_tT (i j : ℕ) (x : SphT i) (y : SphT j) :
    csOf (i + j) (tT i j (x, y)) = csSmash i j (csOf i x, csOf j y) := by
  unfold csOf tT
  rw [ofT_toT]
  rfl

theorem csOf_ne_infty_zero {i : ℕ} (h : i = 0) (y : SphT i) : csOf i y ≠ ∞ := (ofT i y).2 h

/-! ### Positive coordinates -/

section Pos

variable {n : ℕ} (I : Fin n → ℕ)

/-- Dropping the (empty) zero-rank coordinates. -/
def posSigma : (Σ t : PosIdx I Finset.univ, Fin (I t.1)) ≃ (Σ t : Fin n, Fin (I t)) where
  toFun p := ⟨p.1.1, p.2⟩
  invFun p := ⟨⟨p.1, Finset.mem_univ _, Fin.pos p.2⟩, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The vector of coordinates of a point all of whose positive coordinates are finite. -/
def coordVec (v : ∀ t : PosIdx I Finset.univ, Fin (I t.1) → ℂ) (t : Fin n) : Fin (I t) → ℂ :=
  if h : 0 < I t then v ⟨t, Finset.mem_univ _, h⟩ else fun k => absurd (Fin.pos k) h

theorem csOf_eq_coordVec (x : FibX n I Finset.univ) (v : ∀ t : PosIdx I Finset.univ, Fin (I t.1) → ℂ)
    (hv : ∀ t : PosIdx I Finset.univ, sphToCS t.2.2 (x t.1).1 = (v t : OnePoint _)) (t : Fin n) :
    csOf (I t) (x t).1 = (coordVec I v t : OnePoint _) := by
  by_cases h : 0 < I t
  · rw [← sphToCS_eq_csOf h, hv ⟨t, Finset.mem_univ _, h⟩]
    simp only [coordVec, h, ↓reduceDIte]
  · obtain ⟨w, hw⟩ := ne_infty_iff_exists.1 (csOf_ne_infty_zero (by omega) (x t).1)
    rw [← hw]
    exact congrArg OnePoint.some (funext fun k => absurd (Fin.pos k) h)

end Pos

variable (I : Fin 3 → ℕ)

/-! ### The all-zero case -/

theorem weq_real_of_allZero {n m : ℕ} {I : Fin n → ℕ} {J : Fin m → ℕ} {A : Finset (Fin n)} {A' : Finset (Fin m)}
    (hI : ∀ t ∈ A, I t = 0) (hJ : ∀ t ∈ A', J t = 0) (Q : quotFibre I A ⟶ quotFibre J A')
    (hr : pushout.inr (fibreW I A).ι (toPt0 I A) ≫ Q = pushout.inr (fibreW J A').ι (toPt0 J A')) :
    IsCubicalWeakEquivalence (SSet.toTop.map Q).hom := by
  have : IsIso Q := by
    have e : Q = (qfIsoPt I A hI).hom ≫ (qfIsoPt J A' hJ).inv := by
      rw [qfIsoPt_inv, ← hr, ← Category.assoc, ← qfIsoPt_inv I A hI, Iso.hom_inv_id, Category.id_comp]
    rw [e]
    infer_instance
  exact weq_real_of_isIso Q

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
