module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Basic
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The relative latching and matching arrows as maps of `Σₙ`-objects

Phase 1 defines `λ_n(f)`, `μ_n(f)` with their induced `Σₙ` actions on the pushout and pullback
and proves equivariance. Here the actions are packaged as objects of `Action PtSSet (Sym n)` and
the arrows as equivariant maps (`lamAct`, `muAct`), so that the pointed group model applies.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory

universe u

namespace StableAdams.SectionedFibrationClassification.BFGamma

variable (n : ℕ) {A B : FinPt ⥤ PtSSet.{u}} (f : A ⟶ B)

lemma relLatchSrcρ_one : relLatchSrcρ n f 1 = 𝟙 _ := by
  apply pushout.hom_ext
  · simp only [relLatchSrcρ, pushout.inl_desc, map_one, Category.comp_id]
    exact Category.id_comp _
  · simp only [relLatchSrcρ, pushout.inr_desc, map_one, Category.comp_id]
    exact Category.id_comp _

lemma relLatchSrcρ_mul (σ τ : Sym n) :
    relLatchSrcρ n f (σ * τ) = relLatchSrcρ n f τ ≫ relLatchSrcρ n f σ := by
  apply pushout.hom_ext
  · simp only [relLatchSrcρ, pushout.inl_desc, pushout.inl_desc_assoc, map_mul, End.mul_def,
      Category.assoc]
  · simp only [relLatchSrcρ, pushout.inr_desc, pushout.inr_desc_assoc, map_mul, End.mul_def,
      Category.assoc]

/-- The source of `λ_n(f)` as a `Σₙ`-object. -/
noncomputable abbrev relLatchAct : Action PtSSet.{u} (Sym n) where
  V := relLatchSrc n f
  ρ := { toFun := fun σ => .of (relLatchSrcρ n f σ)
         map_one' := End.ext (relLatchSrcρ_one n f)
         map_mul' := fun σ τ => End.ext (relLatchSrcρ_mul n f σ τ) }

/-- `λ_n(f)` as an equivariant map. -/
noncomputable abbrev lamAct : relLatchAct n f ⟶ actOf B n where
  hom := relLatch n f
  comm σ := relLatch_equivariant n f σ

lemma relMatchTgtρ_one : relMatchTgtρ n f 1 = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [relMatchTgtρ, pullback.lift_fst, map_one, Category.id_comp]
    exact (Category.comp_id _).symm
  · simp only [relMatchTgtρ, pullback.lift_snd, map_one, Category.id_comp]
    exact (Category.comp_id _).symm

lemma relMatchTgtρ_mul (σ τ : Sym n) :
    relMatchTgtρ n f (σ * τ) = relMatchTgtρ n f τ ≫ relMatchTgtρ n f σ := by
  apply pullback.hom_ext
  · simp only [relMatchTgtρ, pullback.lift_fst, pullback.lift_fst_assoc, map_mul, End.mul_def,
      Category.assoc]
  · simp only [relMatchTgtρ, pullback.lift_snd, pullback.lift_snd_assoc, map_mul, End.mul_def,
      Category.assoc]

/-- The target of `μ_n(f)` as a `Σₙ`-object. -/
noncomputable abbrev relMatchAct : Action PtSSet.{u} (Sym n) where
  V := relMatchTgt n f
  ρ := { toFun := fun σ => .of (relMatchTgtρ n f σ)
         map_one' := End.ext (relMatchTgtρ_one n f)
         map_mul' := fun σ τ => End.ext (relMatchTgtρ_mul n f σ τ) }

/-- `μ_n(f)` as an equivariant map. -/
noncomputable abbrev muAct : actOf A n ⟶ relMatchAct n f where
  hom := relMatch n f
  comm σ := relMatch_equivariant n f σ

end StableAdams.SectionedFibrationClassification.BFGamma
