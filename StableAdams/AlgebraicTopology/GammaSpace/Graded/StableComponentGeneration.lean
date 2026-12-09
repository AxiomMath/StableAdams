module

public import StableAdams.AlgebraicTopology.GammaSpace.Graded.StableComponentHom
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Generation by actual stable component classes

The literal stable component homomorphism is universal to additive groups.
Consequently its image generates the stable group, and actual Γ-space maps
surjective on components remain surjective on ordered stable degree zero.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition StableAdams.SuspensionSpectrumHomEquiv
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- Unique additive extension along the actual stable component homomorphism. -/
theorem segalStableComponentHom_universal (B : GammaSpace.{u}) (hB : B.IsSpecial)
    (H : Type u) [AddCommGroup H] (f : Additive (lev (srcSp B hB) 1).π₀ →+ H) :
    ∃! h : B.nabla.stableHomotopyGroup 0 →+ H,
      h.comp (segalStableComponentHom B hB) = f := by
  let fm : (lev (srcSp B hB) 1).π₀ →* Multiplicative H :=
    MonoidHom.toAdditiveLeft.symm f
  obtain ⟨h, hh, hu⟩ := segalStableZero_groupCompletion B hB (Multiplicative H) fm
  let e := AddEquiv.additiveMultiplicative H
  refine ⟨e.toAddMonoidHom.comp h, ?_, ?_⟩
  · apply AddMonoidHom.ext
    intro a
    change e (h (segalStableComponentHom B hB (Additive.ofMul (Additive.toMul a)))) = f a
    exact (congrArg (fun z => e (h z))
      (segalStableComponentHom_apply B hB (Additive.toMul a))).trans
      (congrArg e (hh (Additive.toMul a)))
  · intro k hk
    have he : e.symm.toAddMonoidHom.comp k = h := hu _ (fun a => by
      have hv := DFunLike.congr_fun hk (Additive.ofMul a)
      change k (segalStableComponentHom B hB (Additive.ofMul a)) = _ at hv
      exact (congrArg (fun z => e.symm (k z))
        (segalStableComponentHom_apply B hB a).symm).trans
        (congrArg e.symm hv))
    apply AddMonoidHom.ext
    intro a
    exact (e.apply_symm_apply (k a)).symm.trans
      (congrArg e (DFunLike.congr_fun he a))

/-- Homomorphisms out of actual stable degree zero are determined by actual component classes. -/
theorem segalStableComponentHom_ext (B : GammaSpace.{u}) (hB : B.IsSpecial)
    {H : Type u} [AddCommGroup H] (g h : B.nabla.stableHomotopyGroup 0 →+ H)
    (hgh : ∀ a, g (segalStableComponentHom B hB (Additive.ofMul a)) =
      h (segalStableComponentHom B hB (Additive.ofMul a))) : g = h := by
  obtain ⟨k, _, hk⟩ := segalStableComponentHom_universal B hB H
    (h.comp (segalStableComponentHom B hB))
  have hg : g.comp (segalStableComponentHom B hB) =
      h.comp (segalStableComponentHom B hB) := by
    apply AddMonoidHom.ext
    intro a
    exact hgh (Additive.toMul a)
  exact (hk g hg).trans (hk h rfl).symm

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
