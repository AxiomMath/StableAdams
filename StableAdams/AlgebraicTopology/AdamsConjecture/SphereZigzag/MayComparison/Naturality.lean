module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.MayComparison.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Discrete.Reindex
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.GammaObject
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# Naturality of the May-model bridge in finite pointed-set maps

The object and arrow maps `toMayObj`, `toMor` of the May-model bridge are natural in finite
pointed-set maps `d : {0, …, m} → {0, …, n}` (`PtMap m n`, `none` the basepoint), via
`ptLift d : Fin (m + 1) → Fin (n + 1)`: `down_pullback` (`d^*` is the
StableAdams.SectionedFibrationClassification pullback), `toMayObj_reindex` and `toMor_reindex`.
-/

noncomputable section

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset

universe u

namespace StableAdams.ConnectiveComplexKTheory.AlgebraMay

open StableAdams.AlgebraicPermutativeCategories

variable {𝒜 𝒜' : StableAdams.AlgebraicPermutativeCategories.StrictPermCat.{u}}

variable {n : ℕ} (F : StableAdams.AlgebraicPermutativeCategories.StrictPermFunctor 𝒜 𝒜')

/-! ### Finite pointed-set maps -/

variable {m : ℕ}

/-- A pointed map `{0, …, m} → {0, …, n}` on `Fin (m + 1) → Fin (n + 1)` (`0` the basepoint). -/
def ptLift (d : PtMap m n) : Fin (m + 1) → Fin (n + 1) :=
  Fin.cases 0 fun t => (d t).elim 0 Fin.succ

theorem ptLift_zero (d : PtMap m n) : ptLift d 0 = 0 := rfl

theorem ptLift_succ (d : PtMap m n) (t : Fin m) : ptLift d t.succ = (d t).elim 0 Fin.succ := rfl

/-- **`d^*` is the StableAdams.SectionedFibrationClassification pullback.** -/
theorem down_pullback (d : PtMap m n) (S : RigidSubset (Fin (n + 1)) 0) :
    down (pullback (a₀ := (0 : Fin (m + 1))) (ptLift d) 0 S) = d.pre (down S) := by
  ext t
  rw [mem_down, mem_pullback, PtMap.mem_pre, ptLift_succ]
  constructor
  · rintro (h | ⟨hS, h0⟩)
    · exact absurd h (Fin.succ_ne_zero t)
    · cases hd : d t with
      | none => rw [hd] at h0; exact absurd rfl h0
      | some x =>
        rw [hd] at hS
        exact ⟨x, mem_down.2 hS, rfl⟩
  · rintro ⟨x, hx, hd⟩
    rw [hd]
    exact Or.inr ⟨mem_down.1 hx, Fin.succ_ne_zero x⟩

/-- **Objects: the bridge commutes with reindexing along pointed maps.** -/
theorem toMayObj_reindex (d : PtMap m n) (a : MayOb 𝒜 m) :
    toMayObj (a.reindex d) = MayObj.reindexObj (ptLift d) 0 (toMayObj a) :=
  MayObj.ext_val (fun S => congrArg a.a (down_pullback d S).symm) fun S T h =>
    (AlgOb.i_congr a (down_pullback d S).symm (down_pullback d T).symm _ _).trans
      (MayObj.reindexObj_cmpVal (ptLift d) 0 (toMayObj a) S T h).symm

/-- **Arrows: the bridge commutes with reindexing along pointed maps.** -/
theorem toMor_reindex (d : PtMap m n) (f : MayMor 𝒜 m) :
    toMor (MayMor.reindex d f) = MayArr.reindex (ptLift d) 0 (toMor f) :=
  MayArr.ext_cv (toMayObj_reindex d _) (toMayObj_reindex d _) fun S =>
    congrArg f.hom.α (down_pullback d S).symm

end StableAdams.ConnectiveComplexKTheory.AlgebraMay
