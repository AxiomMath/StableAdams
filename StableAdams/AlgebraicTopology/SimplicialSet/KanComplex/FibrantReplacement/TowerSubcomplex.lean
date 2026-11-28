module

public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.FibrantReplacement.StageSubcomplex
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.FibrantReplacement.FillingFunctor
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Free Kan filling: monomorphisms, intersections and directed unions

`trSub r A ⊆ T_r X` is the stagewise subcomplex of `A ⊆ X` (`trSub 0 A = A`, `trSub (r+1) A = stSub (trSub r A)`);
it is the image of `T_r(A ⊆ X)`. The colimit inclusions of the tower are injective, so a simplex of `T X` lies in the
image `TA` of `T(A ⊆ X)` iff some (equivalently every) stage representative lies in `trSub r A`. Hence `T` preserves
monomorphisms, binary intersections and directed unions of subcomplexes.
-/

open CategoryTheory Limits Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace KanFill

open SSet

variable {X : SSet.{u}}

lemma towerF_succ_obj (r : ℕ) (Y : SSet.{u}) : (towerF (r + 1)).obj Y = St ((towerF r).obj Y) := rfl

lemma towerF_succ_map (r : ℕ) {Y Y' : SSet.{u}} (f : Y ⟶ Y') : (towerF (r + 1)).map f = stF ((towerF r).map f) := rfl

/-- **Each `T_r` preserves monomorphisms.** -/
instance towerF_mono (r : ℕ) {Y Y' : SSet.{u}} (f : Y ⟶ Y') [Mono f] : Mono ((towerF r).map f) := by
  induction r
  case zero => exact (inferInstance : Mono f)
  case succ r ih => exact stF_mono ((towerF r).map f)

/-- The stagewise subcomplex of `A`. -/
noncomputable def trSub (A : X.Subcomplex) (r : ℕ) : ((towerF r).obj X).Subcomplex :=
  Nat.rec (motive := fun r => ((towerF r).obj X).Subcomplex) A (fun _ B => stSub B) r

lemma range_towerF (A : X.Subcomplex) (r : ℕ) : Subcomplex.range ((towerF r).map A.ι) = trSub A r := by
  induction r
  case zero => exact Subfunctor.range_ι A
  case succ r ih => exact (range_stF ((towerF r).map A.ι)).trans (congrArg stSub ih)

lemma trSub_mono {A A' : X.Subcomplex} (h : A ≤ A') (r : ℕ) : trSub A r ≤ trSub A' r := by
  induction r
  case zero => exact h
  case succ r ih => exact stSub_mono ih

lemma trSub_inf (A A' : X.Subcomplex) (r : ℕ) : trSub (A ⊓ A') r = trSub A r ⊓ trSub A' r := by
  induction r
  case zero => rfl
  case succ r ih =>
    change stSub (trSub (A ⊓ A') r) = stSub (trSub A r) ⊓ stSub (trSub A' r)
    rw [ih, stSub_inf]

lemma trSub_iSup {ι : Type*} [Nonempty ι] (A : ι → X.Subcomplex) (hA : Directed (· ≤ ·) A) (r : ℕ) :
    trSub (⨆ k, A k) r = ⨆ k, trSub (A k) r := by
  induction r
  case zero => rfl
  case succ r ih =>
    change stSub (trSub (⨆ k, A k) r) = ⨆ k, stSub (trSub (A k) r)
    rw [ih, stSub_iSup]
    exact Directed.mono_comp (· ≤ ·) (fun _ _ h => trSub_mono h r) hA

end KanFill

end StableAdams.SectionedFibrationClassification
