module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.InvariantExtension
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.EquivariantMap
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Full realized naturality of spectral cocones

The forward cylinder map preserves every interval parameter in the original
realization. Consequently cocone naturality holds for the entire homotopy.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory Topology StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.ProdSimplex
open StableAdams.FreeSequentialSpectra StableAdams.HomotopyCoequalizerCylinder StableAdams.SequentialMappingCone.SequentialCone
open scoped unitInterval Topology.Homotopy
noncomputable section
universe u
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

/-- Actual spectrum morphisms realize in their original composition order. -/
theorem realizedSpectrumMap_comp {R S T : Spectrum.{u}} (i : R ⟶ S) (j : S ⟶ T) :
    realizedSpectrumMap (i ≫ j) = (realizedSpectrumMap j).comp (realizedSpectrumMap i) := by
  change (SSet.toTop.map (toSSet.map (i.f 0 ≫ j.f 0))).hom = _
  rw [Functor.map_comp, Functor.map_comp]
  rfl

variable {R R' : Spectrum.{u}} (f : R ⟶ R) (f' : R' ⟶ R')
  (i : R ⟶ R') (hi : f ≫ i = i ≫ f')

/-- The actual spectral cylinder map retains every realized interval parameter. -/
theorem spectrumCylinder_natural (t : unitInterval)
    (x : SSet.toTop.obj (toSSet.obj (R.E 0))) :
    realizedSpectrumMap (cylinderMap (a := 𝟙 R) (a' := 𝟙 R') i i (by simp) hi)
      (spectrumCylinder f (t, x)) = spectrumCylinder f' (t, realizedSpectrumMap i x) := by
  let s (A : Spectrum.{u}) : toSSet.obj (A.E 0) ⊗ interval ⟶
      toSSet.obj ((Spectrum.tensor A interval).E 0) :=
    { app := fun _ => TypeCat.ofHom (fun p => PointedSmash.mk p.1 (some p.2))
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }
  let k := toSSet.map (i.f 0)
  have hs : s R ≫ toSSet.map ((Spectrum.tensorMapLeft i interval).f 0) =
      (k ▷ interval) ≫ s R' := by
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro p
    rfl
  have hc : (coordEquiv _ _).symm (SSet.toTop.map k x, intervalHomeo t) =
      SSet.toTop.map (k ▷ interval) ((coordEquiv _ _).symm (x, intervalHomeo t)) := by
    rw [Equiv.symm_apply_eq, coordEquiv_apply, ← tensorHom_id, coord_naturality,
      ← coordEquiv_apply, Equiv.apply_symm_apply]
    simp
  have hm := congrArg (fun m => toSSet.map (m.f 0))
    (homotopy_map (a := 𝟙 R) (a' := 𝟙 R') i i (by simp) hi)
  change toSSet.map ((homotopy (𝟙 R) f).f 0) ≫
      toSSet.map ((cylinderMap (a := 𝟙 R) (a' := 𝟙 R') i i (by simp) hi).f 0) =
    toSSet.map ((Spectrum.tensorMapLeft i interval).f 0) ≫
      toSSet.map ((homotopy (𝟙 R') f').f 0) at hm
  change SSet.toTop.map (toSSet.map
      ((cylinderMap (a := 𝟙 R) (a' := 𝟙 R') i i (by simp) hi).f 0))
      (SSet.toTop.map (s R ≫ toSSet.map ((homotopy (𝟙 R) f).f 0))
        ((coordEquiv _ _).symm (x, intervalHomeo t))) =
    SSet.toTop.map (s R' ≫ toSSet.map ((homotopy (𝟙 R') f').f 0))
      ((coordEquiv _ _).symm (SSet.toTop.map k x, intervalHomeo t))
  rw [hc, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    Category.assoc, hm, ← Category.assoc, hs, Category.assoc]

/-- Forward naturality of the literal realized torus comparison uses both cocone legs. -/
theorem spectrumCompare_natural :
    (realizedSpectrumMap (cylinderMap (a := 𝟙 R) (a' := 𝟙 R') i i (by simp) hi)).comp
      (spectrumCompare f) =
    (spectrumCompare f').comp
      (map (realizedEnd (toSSet.map (f.f 0))) (realizedEnd (toSSet.map (f'.f 0)))
        (realizedSpectrumMap i) (realized_intertwines f' (toSSet.map (i.f 0))
          (by
            have h := congrArg (fun m : R ⟶ R' => toSSet.map (m.f 0)) hi
            change toSSet.map (f.f 0 ≫ i.f 0) = toSSet.map (i.f 0 ≫ f'.f 0) at h
            simpa only [Functor.map_comp] using h))) := by
  apply continuousMap_ext (realizedEnd (toSSet.map (f.f 0)))
  · intro x
    simp only [ContinuousMap.comp_apply, spectrumCompare_vertex, map_vertex]
    change ((realizedSpectrumMap (cylinderMap (a := 𝟙 R) (a' := 𝟙 R') i i (by simp) hi)).comp
        (realizedSpectrumMap (base (𝟙 R) f))) x =
      ((realizedSpectrumMap (base (𝟙 R') f')).comp (realizedSpectrumMap i)) x
    rw [← realizedSpectrumMap_comp, ← realizedSpectrumMap_comp]
    rw [base_map]
  · intro t x
    exact spectrumCylinder_natural f f' i hi t x

variable {S S' : Spectrum.{u}} (j : R ⟶ S) (j' : R' ⟶ S')
  (e : parallelCylinder (𝟙 R) f ⟶ S) (e' : parallelCylinder (𝟙 R') f' ⟶ S')
  (hb : base (𝟙 R) f ≫ e = j) (hb' : base (𝟙 R') f' ≫ e' = j')
  (d : S ⟶ S')
  (he : e ≫ d = cylinderMap (a := 𝟙 R) (a' := 𝟙 R') i i (by simp) hi ≫ e')

include hi hb hb' he

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
