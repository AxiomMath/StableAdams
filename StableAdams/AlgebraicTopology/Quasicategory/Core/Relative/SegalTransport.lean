module

public import StableAdams.AlgebraicTopology.Quasicategory.Core.Relative.TransportCylinder
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.Fibration
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.KanFiberContraction
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.MappingSpan
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet StableAdams.SectionedFibrationClassification PrefixSlice

namespace StableAdams.PicardGammaSpace.RelativeCoreSegal

universe u

variable {E : SSet.{u}} (p : E ⟶ CoCart.NFin.{u}) [InnerFibration p]

local instance fiber_quasi (n : ℕ) :
    (CoCart.fib p (CoCart.vtx n) : SSet.{u}).Quasicategory := by
  rw [KanFib.fib_eq]
  exact Span.fib_quasicategory p (CoCart.vtx n)

abbrev fiberCore (n : ℕ) : SSet.{u} :=
  Core.core (CoCart.fib p (CoCart.vtx n) : SSet.{u})

local instance fiberCore_kan (n : ℕ) : KanComplex (fiberCore p n) :=
  Core.core_kanComplex

theorem transport_core_coCartesian {n : ℕ} (T : CoCart.SegalTransport p n)
    (i : Fin n) (x : (fiberCore p n) _⦋0⦌) :
    IsCoCartesian p (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫
      ((Core.core (CoCart.fib p (CoCart.vtx n) : SSet.{u})).ι ▷ Δ[1]) ≫ T.h i) := by
  let incl := (Core.core (CoCart.fib p (CoCart.vtx n) : SSet.{u})).ι
  have heq : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ (incl ▷ Δ[1]) =
      lift (SSet.const (incl.app _ x)) (𝟙 (Δ[1] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, lift_fst,
        SSet.const_comp, lift_fst]
    · rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd]
  have H := T.h_coCart i (SSet.yonedaEquiv.symm x ≫ incl)
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at H
  rw [← Category.assoc, heq]
  exact H

def transport {n : ℕ} (T : CoCart.SegalTransport p n) (i : Fin n) :
    fiberCore p n ⊗ Δ[1] ⟶ (RelativeCore.relativeCore p : SSet.{u}) :=
  RelativeCore.cylinderLift p
    (((Core.core (CoCart.fib p (CoCart.vtx n) : SSet.{u})).ι ▷ Δ[1]) ≫ T.h i)
    (transport_core_coCartesian p T i)

@[reassoc (attr := simp)]
theorem transport_ι {n : ℕ} (T : CoCart.SegalTransport p n) (i : Fin n) :
    transport p T i ≫ (RelativeCore.relativeCore p).ι =
      ((Core.core (CoCart.fib p (CoCart.vtx n) : SSet.{u})).ι ▷ Δ[1]) ≫ T.h i := rfl

theorem transport_over {n : ℕ} (T : CoCart.SegalTransport p n) (i : Fin n) :
    transport p T i ≫ (RelativeCore.relativeCore p).ι ≫ p =
      snd (fiberCore p n) Δ[1] ≫ CoCart.ρEdge i := by
  rw [← Category.assoc, transport_ι, Category.assoc, T.h_over, ← Category.assoc,
    whiskerRight_snd]

private theorem vI_natural {K L : SSet.{u}} (f : K ⟶ L) (t : Fin 2) :
    CoCart.vI K t ≫ (f ▷ Δ[1]) = f ≫ CoCart.vI L t := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, whiskerRight_fst, CoCart.vI, lift_fst_assoc,
      lift_fst, Category.id_comp, Category.comp_id]
  · simp only [Category.assoc, whiskerRight_snd, CoCart.vI, lift_snd,
      SSet.comp_const]

theorem transport_zero {n : ℕ} (T : CoCart.SegalTransport p n) (i : Fin n) :
    CoCart.vI (fiberCore p n) 0 ≫ transport p T i ≫ (RelativeCore.relativeCore p).ι =
      (Core.core (CoCart.fib p (CoCart.vtx n) : SSet.{u})).ι ≫
        (CoCart.fib p (CoCart.vtx n)).ι := by
  rw [transport_ι, ← Category.assoc, vI_natural, Category.assoc, T.h_zero]

theorem transport_one {n : ℕ} (T : CoCart.SegalTransport p n) (i : Fin n) :
    CoCart.vI (fiberCore p n) 1 ≫ transport p T i ≫ (RelativeCore.relativeCore p).ι =
      Core.coreMap (T.t i) ≫ (Core.core (CoCart.fib p (CoCart.vtx 1) : SSet.{u})).ι ≫
        (CoCart.fib p (CoCart.vtx 1)).ι := by
  rw [transport_ι, ← Category.assoc, vI_natural, Category.assoc, T.h_one,
    ← Category.assoc, ← Core.coreMap_ι, Category.assoc]

end StableAdams.PicardGammaSpace.RelativeCoreSegal
