module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.SuspensionSpectrum.ComponentClass
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.PositiveOmegaSpectrum
public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.PiZero.BarEdge
import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.PiZero.UniversalProperty
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.LevelToStableTransition
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual bar edge and ordered stable degree zero

For a positive Ω-spectrum, the ordered map from the first realized level is
bijective. For a special Γ-space this identifies the actual bar-edge group
completion with its ordered sequential stable degree-zero group.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.LevelToStableHomotopyGroup
open StableAdams.SuspensionSpectrumHomEquiv StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion
open scoped Topology.Homotopy Simplicial
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- The ordered first-level map is bijective for a positive Ω-spectrum. -/
theorem levelOneToStableZero_bijective (E : Spectrum.{u})
    (hE : IsPositiveOmegaSpectrum E) :
    Function.Bijective (levelToOrdered E 1 1) := by
  have hs : ∀ k, 1 ≤ k →
      Function.Bijective ((E.stableDiagram 0).map (homOfLE (Nat.le_succ k))) := by
    intro k hk
    rw [stableDiagram_map_succ]
    exact (Additive.ofMul.bijective.comp
      (bijective_suspMap_pos hE (stableN0 0 + k) (stableS0 0 + k + 1)
        (by simp only [stableN0]; omega))).comp Additive.toMul.bijective
  have hi := bijective_colimit_ι_from (E.stableDiagram 0) 1
    (bijective_map_of_succ_from (E.stableDiagram 0) 1 hs)
  have ht : Function.Bijective (twoSusp E 1 1) :=
    (bijective_suspMap_pos hE 2 1 (by omega)).comp
      (bijective_suspMap_pos hE 1 0 (by omega))
  change Function.Bijective
    (fun a => colimit.ι (E.stableDiagram 0) 1 (Additive.ofMul (twoSusp E 1 1 a)))
  exact hi.comp (Additive.ofMul.bijective.comp ht)

/-- The actual ordered map from the first homotopy group, written additively. -/
def levelOneToStableZero (E : Spectrum.{u}) :
    Additive (HomotopyGroup (Fin 1) (|toSSet.obj (E.E 1)|) (E.rb 1)) →+
      E.stableHomotopyGroup 0 where
  toFun a := levelToOrdered E 1 1 (Additive.toMul a)
  map_zero' := by
    change tailLeg E 1 1 (Additive.ofMul (twoSusp E 1 1 1)) = 0
    rw [← twoSuspHom_apply E 1 0, map_one]
    exact map_zero _
  map_add' a b := levelToOrdered_mul E 1 0 (Additive.toMul a) (Additive.toMul b)

/-- The first-level group and the literal stable degree-zero group agree. -/
def levelOneStableZeroEquiv (E : Spectrum.{u}) (hE : IsPositiveOmegaSpectrum E) :
    Additive (HomotopyGroup (Fin 1) (|toSSet.obj (E.E 1)|) (E.rb 1)) ≃+
      E.stableHomotopyGroup 0 :=
  AddEquiv.ofBijective (levelOneToStableZero E)
    ((levelOneToStableZero_bijective E hE).comp Additive.toMul.bijective)

/-- The bar comparison is literally the first suspension of the component class. -/
theorem piZeroToPiOne_eq_susp (E : Spectrum.{u})
    (a : (toSSet.obj (E.E 0)).π₀) :
    piZeroToPiOne E a = E.suspMap 0 0 (componentHomotopy E a) := by
  rw [suspMap_zero_eq]
  simp only [Function.comp_apply, componentHomotopy, Equiv.trans_apply,
    Equiv.apply_symm_apply]
  rfl

/-- The ordered image of the actual bar comparison is the actual component stable class. -/
theorem levelOneToStableZero_piZeroToPiOne (E : Spectrum.{u})
    (a : (toSSet.obj (E.E 0)).π₀) :
    levelOneToStableZero E (Additive.ofMul (piZeroToPiOne E a)) =
      componentStable E a := by
  rw [piZeroToPiOne_eq_susp]
  exact levelToOrdered_susp E 0 0 (componentHomotopy E a)

/-- The actual bar-edge group of a special Γ-space is its literal stable degree-zero group. -/
def segalBarStableZeroEquiv (B : GammaSpace.{u}) (hB : B.IsSpecial) :
    Additive (HomotopyGroup (Fin 1) (|toSSet.obj (B.nabla.E 1)|) (B.nabla.rb 1)) ≃+
      B.nabla.stableHomotopyGroup 0 :=
  levelOneStableZeroEquiv B.nabla (nabla_isPositiveOmegaSpectrum B hB)

/-- On components, the equivalence retains the literal bar edge and the zero-level isomorphism. -/
theorem segalBarStableZeroEquiv_barEdge (B : GammaSpace.{u}) (hB : B.IsSpecial)
    (a : (toSSet.obj (B.obj.obj (FinPt.of 1))).π₀) :
    segalBarStableZeroEquiv B hB (Additive.ofMul (barEdge B a)) =
      componentStable B.nabla (SSet.mapπ₀ (toSSet.map B.nablaZeroIso.inv) a) :=
  levelOneToStableZero_piZeroToPiOne B.nabla _

/-- The actual component-to-stable map of a special Γ-space is a group completion. -/
theorem segalStableZero_groupCompletion (B : GammaSpace.{u}) (hB : B.IsSpecial)
    (G : Type u) [CommGroup G]
    (f : (CoherentGamma.lev (StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition.srcSp B hB) 1).π₀ →* G) :
    ∃! h : B.nabla.stableHomotopyGroup 0 →+ Additive G,
      ∀ a, h (componentStable B.nabla
        (SSet.mapπ₀ (toSSet.map B.nablaZeroIso.inv) a)) = Additive.ofMul (f a) := by
  obtain ⟨h, hh, hu⟩ := StableAdams.GammaSpaceHomotopyTheory.GrouplikeOmegaSpectrum.pi1_nabla_one_groupCompletion B hB G f
  let e := segalBarStableZeroEquiv B hB
  refine ⟨h.comp e.symm.toAddMonoidHom, ?_, ?_⟩
  · intro a
    rw [← segalBarStableZeroEquiv_barEdge B hB a]
    exact (congrArg h (e.symm_apply_apply _)).trans (hh a)
  · intro k hk
    have he : k.comp e.toAddMonoidHom = h := hu _ (fun a => by
      change k (e (Additive.ofMul (barEdge B a))) = _
      rw [segalBarStableZeroEquiv_barEdge]
      exact hk a)
    apply AddMonoidHom.ext
    intro a
    exact (congrArg k (e.apply_symm_apply a)).symm.trans
      (DFunLike.congr_fun he (e.symm a))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
