module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.ToCoequalizer
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.Realization
import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.EquivariantMap
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Finite
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realized invariant extensions of spectral mapping tori

A strictly invariant spectrum map extends over the specified parallel cylinder. Its
realization agrees with the constant-interval extension on every point of the ordinary torus.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra StableAdams.HomotopyCoequalizerCylinder
open scoped unitInterval

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

universe u
variable {R S : Spectrum.{u}} (f : R ⟶ R) (j : R ⟶ S) (hj : f ≫ j = j)

/-- The invariant extension through the actual cylinder-to-coequalizer comparison. -/
def spectrumInvariantExtension : parallelCylinder (𝟙 R) f ⟶ S :=
  cylinderToCoequalizer (𝟙 R) f ≫
    coequalizer.desc j ((Category.id_comp j).trans hj.symm)

@[simp] theorem spectrumInvariantExtension_base :
    base (𝟙 R) f ≫ spectrumInvariantExtension f j hj = j := by
  rw [spectrumInvariantExtension, ← Category.assoc, base_toCoequalizer, coequalizer.π_desc]

/-- The entire spectral interval restriction is the projection followed by the original map. -/
theorem spectrumInvariantExtension_interval :
    homotopy (𝟙 R) f ≫ spectrumInvariantExtension f j hj = intervalProjection R ≫ j := by
  rw [spectrumInvariantExtension, ← Category.assoc, homotopy_toCoequalizer,
    coequalizerInterval, Category.id_comp, Category.assoc, coequalizer.π_desc]

/-- A map out of the actual spectral cylinder is fixed by its base and full interval legs. -/
theorem spectrumInvariantExtension_unique (e : parallelCylinder (𝟙 R) f ⟶ S)
    (hb : base (𝟙 R) f ≫ e = j)
    (hi : homotopy (𝟙 R) f ≫ e = intervalProjection R ≫ j) :
    e = spectrumInvariantExtension f j hj := by
  apply pushout.hom_ext
  · exact hb.trans (spectrumInvariantExtension_base f j hj).symm
  · exact hi.trans (spectrumInvariantExtension_interval f j hj).symm

/-- The actual realized zero-level map of a spectrum morphism. -/
abbrev realizedSpectrumMap {A B : Spectrum.{u}} (m : A ⟶ B) :
    C(SSet.toTop.obj (toSSet.obj (A.E 0)), SSet.toTop.obj (toSSet.obj (B.E 0))) :=
  (SSet.toTop.map (toSSet.map (m.f 0))).hom

include hj in
/-- Strict spectral invariance gives literal invariance on the realized vertex space. -/
theorem realizedSpectrumMap_invariant (z : SSet.toTop.obj (toSSet.obj (R.E 0))) :
    realizedSpectrumMap j (realizedEnd (toSSet.map (f.f 0)) z) =
      realizedSpectrumMap j z := by
  have h : toSSet.map (f.f 0) ≫ toSSet.map (j.f 0) = toSSet.map (j.f 0) := by
    rw [← Functor.map_comp]
    exact congrArg (fun m : R ⟶ S => toSSet.map (m.f 0)) hj
  have hz := ConcreteCategory.congr_hom (congrArg SSet.toTop.map h) z
  rw [Functor.map_comp] at hz
  exact hz

@[simp] theorem spectrumInvariantExtension_vertex
    (z : SSet.toTop.obj (toSSet.obj (R.E 0))) :
    realizedSpectrumMap (spectrumInvariantExtension f j hj) (spectrumVertex f z) =
      realizedSpectrumMap j z := by
  have h := congrArg (fun m : R ⟶ S => toSSet.map (m.f 0))
    (spectrumInvariantExtension_base f j hj)
  change toSSet.map ((base (𝟙 R) f).f 0 ≫ (spectrumInvariantExtension f j hj).f 0) = _ at h
  rw [Functor.map_comp] at h
  have hz := ConcreteCategory.congr_hom (congrArg SSet.toTop.map h) z
  rw [Functor.map_comp] at hz
  exact hz

private def intervalSmash (R : Spectrum.{u}) :
    toSSet.obj (R.E 0) ⊗ interval ⟶ toSSet.obj ((tensor R interval).E 0) where
  app _ := TypeCat.ofHom (fun p => PointedSmash.mk p.1 (some p.2))
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

private theorem intervalSmash_projection (R : Spectrum.{u}) :
    intervalSmash R ≫ toSSet.map ((intervalProjection R).f 0) =
      CartesianMonoidalCategory.fst (toSSet.obj (R.E 0)) interval := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro x
  rfl

/-- Every realized interval point has the original invariant value, with interval parameter first. -/
theorem spectrumInvariantExtension_cylinder (t : unitInterval)
    (z : SSet.toTop.obj (toSSet.obj (R.E 0))) :
    realizedSpectrumMap (spectrumInvariantExtension f j hj) (spectrumCylinder f (t, z)) =
      realizedSpectrumMap j z := by
  let p := (productHomeoOfCompact (toSSet.obj (R.E 0)) interval).symm (z, intervalHomeo t)
  have h : (intervalSmash R ≫ toSSet.map ((homotopy (𝟙 R) f).f 0)) ≫
      toSSet.map ((spectrumInvariantExtension f j hj).f 0) =
      CartesianMonoidalCategory.fst (toSSet.obj (R.E 0)) interval ≫ toSSet.map (j.f 0) := by
    rw [Category.assoc, ← Functor.map_comp]
    change intervalSmash R ≫ toSSet.map
      ((homotopy (𝟙 R) f ≫ spectrumInvariantExtension f j hj).f 0) = _
    rw [spectrumInvariantExtension_interval]
    change intervalSmash R ≫ toSSet.map ((intervalProjection R).f 0 ≫ j.f 0) = _
    rw [Functor.map_comp, ← Category.assoc, intervalSmash_projection]
  change SSet.toTop.map (toSSet.map ((spectrumInvariantExtension f j hj).f 0))
    (SSet.toTop.map (intervalSmash R ≫ toSSet.map ((homotopy (𝟙 R) f).f 0)) p) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, h, Functor.map_comp,
    ConcreteCategory.comp_apply]
  apply congrArg (SSet.toTop.map (toSSet.map (j.f 0)))
  have hp := congrArg Prod.fst
    ((productHomeoOfCompact (toSSet.obj (R.E 0)) interval).apply_symm_apply (z, intervalHomeo t))
  change (coordEquiv (toSSet.obj (R.E 0)) interval p).1 = z at hp
  rw [coordEquiv_apply] at hp
  exact hp

/-- The realized spectral extension and the literal constant-interval torus extension agree. -/
theorem spectrumInvariantExtension_compare :
    (realizedSpectrumMap (spectrumInvariantExtension f j hj)).comp (spectrumCompare f) =
      descInvariant (realizedEnd (toSSet.map (f.f 0))) (realizedSpectrumMap j)
        (realizedSpectrumMap_invariant f j hj) := by
  apply continuousMap_ext (realizedEnd (toSSet.map (f.f 0)))
  · intro z
    exact spectrumInvariantExtension_vertex f j hj z
  · intro t z
    exact spectrumInvariantExtension_cylinder f j hj t z

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
