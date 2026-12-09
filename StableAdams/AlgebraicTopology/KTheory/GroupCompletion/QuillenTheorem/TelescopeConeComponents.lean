module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.QuillenTheorem.TelescopeCone
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.LineComponent
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.TranslationWeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Components of `B_sing S⁻¹𝒰`

On `B_sing S⁻¹𝒰` itself (not only on `sGamma(𝟏)`):

* **`nRank : π₀(B_sing S⁻¹𝒰) → ℤ`**, through `oneSingIso` and `sPi0Rank`. **`nRank_base`**: at the
  object `(m, n)` it is `m − n`. **`nRank_bijective`**;
* **`pi0_singBase_eq_iff`**: two objects lie in the same component iff they have the same virtual rank;
* **`stageF_zero`**: stage `0` of the telescope cone is the unit functor `unitA`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

/-- The singular nerve of the localization. -/
abbrev sNerve : SSet := sContPermCat.toContArrowCat.singNerve

/-- The component of an object. -/
abbrev sComp0 (o : ℕ × ℕ) : sNerve.π₀ :=
  SSet.π₀.mk (X := sNerve) (sContPermCat.toContArrowCat.singBase (o : sContPermCat.toContArrowCat.Ob) (op ⦋0⦌))

/-- **The virtual rank of a component of `B_sing S⁻¹𝒰`.** -/
def nRank (a : sNerve.π₀) : ℤ := sPi0Rank (SSet.mapπ₀ (oneSingIso sContPermCat).inv a)

theorem nRank_base (o : ℕ × ℕ) : nRank (sComp0 o) = sRho o := by
  exact sPi0Rank_sObjVertex o

theorem sComp0_vtx (a : sNerve.π₀) : ∃ o : ℕ × ℕ, sComp0 o = a := by
  obtain ⟨σ, rfl⟩ := SSet.π₀.mk_surjective (X := sNerve) a
  exact ⟨vtx _ σ, (congrArg SSet.π₀.mk (eq_singBase _ σ)).symm⟩

/-- **Objects lie in the same component iff they have the same virtual rank.** -/
theorem pi0_singBase_eq_iff (a b : ℕ × ℕ) : sComp0 a = sComp0 b ↔ sRho a = sRho b := by
  constructor
  · intro h
    have := congrArg nRank h
    rwa [nRank_base, nRank_base] at this
  · exact pi0_of_sRho

theorem nRank_bijective : Function.Bijective nRank := by
  constructor
  · intro x y h
    obtain ⟨a, rfl⟩ := sComp0_vtx x
    obtain ⟨b, rfl⟩ := sComp0_vtx y
    rw [nRank_base, nRank_base] at h
    exact (pi0_singBase_eq_iff a b).2 h
  · intro k
    refine ⟨sComp0 (k.toNat, (-k).toNat), ?_⟩
    rw [nRank_base]
    change ((k.toNat : ℕ) : ℤ) - (((-k).toNat : ℕ) : ℤ) = k
    omega

/-! ### The cone on components -/

/-- **Stage `0` is the unit functor.** -/
theorem stageF_zero : stageF 0 = unitA := by
  change unitA.comp (trF (0, 0)) = unitA
  rw [trF_zero]
  rfl

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
