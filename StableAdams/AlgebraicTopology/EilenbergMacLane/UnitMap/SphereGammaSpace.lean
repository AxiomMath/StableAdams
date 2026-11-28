module

public import StableAdams.AlgebraicTopology.KTheory.Connective.Rank
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.Simplicial
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The sphere Γ-space and its Hurewicz map to `Γ(ℤ)`

* `sphereGamma`: the discrete Γ-space `𝐧 ↦ 𝐧` (`FinPt.toPointed`, constant in the simplicial direction). Its
  spectrum `sphereSpec = ∇(sphereGamma)` has the simplicial spheres as levels.
* `hurewPt X : 𝐧 → ℤⁿ`, `x ↦ δ_x` (the basepoint goes to `0`), natural in based maps
  (`push_hurewVec`).
  `hurewGamma : sphereGamma ⟶ Γ(ℤ)` is the resulting map of Γ-spaces, and `sphereToHZ = ∇(hurewGamma)`.
-/

noncomputable section

open CategoryTheory Limits HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma
 StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ConnectiveComplexKTheory.HZ.Classify

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableModelCategory
  StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableSimplicialCategory

/-- The sphere Γ-space `𝐧 ↦ 𝐧`. -/
def sphereGamma : GammaSpace.{0} where
  obj := FinPt.toPointed.{0} ⋙ Functor.const SimplexCategoryᵒᵖ
  property K := ⟨fun a b => ULift.ext (Subsingleton.elim _ _)⟩

/-- The sphere spectrum. -/
abbrev sphereSpec : Spectrum.{0} := sphereGamma.nabla

/-- `x ↦ δ_x ∈ ℤⁿ`. -/
def hurewVec {X : FinPt} (x : X.Elt) : Vec ℤ X :=
  ⟨fun s => if s = x ∧ x ≠ 0 then 1 else 0, by
    by_cases hx : x = 0
    · simp [hx]
    · simp only [ite_eq_right_iff, and_imp]
      intro h; exact absurd h.symm hx⟩

lemma hurewVec_zero (X : FinPt) : hurewVec (0 : X.Elt) = ⟨fun _ => 0, rfl⟩ := by
  apply Subtype.ext; funext s; simp [hurewVec]

lemma push_hurewVec {X Y : FinPt} (f : X ⟶ Y) (x : X.Elt) : push f (hurewVec x) = hurewVec (f.toFun x) := by
  apply Subtype.ext
  funext s
  by_cases hs : s = 0
  · subst hs
    simp only [push, ite_true]
    exact ((hurewVec (f.toFun x)).2).symm
  · rw [push_apply_ne _ _ hs]
    by_cases hx : x = 0
    · subst hx
      have : f.toFun 0 = 0 := FinPt.Hom.map_zero f
      rw [this]
      simp [hurewVec]
    · simp only [hurewVec, hx, ne_eq, not_false_eq_true, and_true]
      rw [Finset.sum_ite_eq' (Finset.univ.filter fun t => f.toFun t = s) x (fun _ => (1 : ℤ))]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hfx : f.toFun x = s
      · subst hfx; simp [hs]
      · have : ¬ (s = f.toFun x ∧ ¬f.toFun x = 0) := fun h => hfx h.1.symm
        simp [hfx, this]

/-- The Hurewicz map of pointed sets `𝐧 → ℤⁿ`. -/
def hurewPt : FinPt.toPointed.{0} ⟶ pointedFunctor ℤ where
  app X := ⟨fun x => hurewVec x.down, by
    change hurewVec (0 : X.Elt) = _
    exact hurewVec_zero X⟩
  naturality X Y f := Pointed.Hom.ext (funext fun x => (push_hurewVec f x.down).symm)

/-- **The Hurewicz map of Γ-spaces** `sphereGamma ⟶ Γ(ℤ)`. -/
def hurewGamma : sphereGamma ⟶ gammaSpace ℤ :=
  ObjectProperty.homMk (Functor.whiskerRight hurewPt (Functor.const SimplexCategoryᵒᵖ))

/-- The Hurewicz map of spectra `S ⟶ Hℤ`. -/
abbrev sphereToHZ : sphereSpec ⟶ HZ := GammaSpace.nablaMap hurewGamma

end StableAdams.ConnectiveComplexKTheory.HZ.Classify
