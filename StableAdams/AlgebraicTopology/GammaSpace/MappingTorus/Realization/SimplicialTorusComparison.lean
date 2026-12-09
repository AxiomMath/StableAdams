module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.SimplicialTorusMap
import all StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.IntervalTensor
import all StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.SimplicialTorus
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.Cylinder
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.CylinderNaturality
import Std.Internal.Order.Automation

@[expose] public section

open CategoryTheory Limits Simplicial MonoidalCategory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option quotPrecheck false

open private intervalEnd from StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.IntervalTensor
open private bothEnds attachEnds from StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.SimplicialTorus

private abbrev zeroGamma : GammaSpace.{u} ⥤ SSet.{u} :=
  nablaFunctor ⋙ Spectrum.level 0 ⋙ PtSSet.toSSet

variable {K : SSet.{u}} {B : GammaSpace.{u}} (f : K ⟶ K) (b : B ⟶ B)
  (i : K ⟶ zeroGamma.obj B) (hi : f ≫ i = i ≫ zeroGamma.map b)

private abbrev gammaCylinderLeg :=
  gammaIntervalSimplex B ≫ zeroGamma.map (gammaHomotopy (𝟙 B) b)

private abbrev gammaVertexLeg :=
  zeroGamma.map (gammaBase (𝟙 B) b)

private theorem intervalLeg_endpoint (e : Bool) :
    intervalEnd K (if e then 1 else 0) ≫ (i ⊗ₘ 𝟙 interval) ≫ gammaCylinderLeg b =
      i ≫ zeroGamma.map (if e then b else 𝟙 B) ≫ gammaVertexLeg b := by
  have h :
      intervalEnd K (if e then 1 else 0) ≫ (i ⊗ₘ 𝟙 interval) ≫ gammaIntervalSimplex B =
        i ≫ zeroGamma.map (gammaEndpoint B (if e then 1 else 0)) := by
    apply NatTrans.ext
    funext k
    exact ConcreteCategory.hom_ext _ _ fun _ => rfl
  rw [← Category.assoc (i ⊗ₘ 𝟙 interval), ← Category.assoc, h, Category.assoc,
    ← Functor.map_comp, gammaHomotopy_endpoint, Functor.map_comp]

include hi in
private theorem torusToGamma_condition :
    bothEnds K ≫ ((i ⊗ₘ 𝟙 interval) ≫ gammaCylinderLeg b) =
      attachEnds f ≫ (i ≫ gammaVertexLeg b) := by
  apply coprod.hom_ext
  · simp only [← Category.assoc, bothEnds, attachEnds, coprod.inl_desc, Category.id_comp]
    have h := intervalLeg_endpoint b i false
    simp only [Bool.false_eq_true, ite_false, CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact h
  · simp only [← Category.assoc, bothEnds, attachEnds, coprod.inr_desc]
    have h := intervalLeg_endpoint b i true
    simp only [ite_true] at h
    calc
      _ = i ≫ zeroGamma.map b ≫ gammaVertexLeg b := by
        simpa only [Category.assoc] using h
      _ = (i ≫ zeroGamma.map b) ≫ gammaVertexLeg b := (Category.assoc _ _ _).symm
      _ = (f ≫ i) ≫ gammaVertexLeg b := congrArg (· ≫ gammaVertexLeg b) hi.symm
      _ = _ := Category.assoc _ _ _

/-- The literal unpointed torus maps into the spectrified Γ cylinder in degree zero. -/
def simplicialTorusToGamma : simplicialEndPushout f ⟶ zeroGamma.obj (gammaCylinder (𝟙 B) b) :=
  pushout.desc ((i ⊗ₘ 𝟙 interval) ≫ gammaCylinderLeg b) (i ≫ gammaVertexLeg b)
    (torusToGamma_condition f b i hi)

theorem simplicialTorusToGamma_vertex :
    simplicialTorusVertex f ≫ simplicialTorusToGamma f b i hi =
      i ≫ gammaVertexLeg b :=
  pushout.inr_desc _ _ _

theorem simplicialTorusToGamma_cylinder :
    simplicialTorusCylinder f ≫ simplicialTorusToGamma f b i hi =
      (i ⊗ₘ 𝟙 interval) ≫ gammaCylinderLeg b :=
  pushout.inl_desc _ _ _

variable {L : SSet.{u}} {D : GammaSpace.{u}} (g : L ⟶ L) (d : D ⟶ D)
  (k : L ⟶ zeroGamma.obj D) (hk : g ≫ k = k ≫ zeroGamma.map d)
  (j : K ⟶ L) (hj : f ≫ j = j ≫ g)
  (v : B ⟶ D) (hv : b ≫ v = v ≫ d)
  (hiv : i ≫ zeroGamma.map v = j ≫ k)

private abbrev gammaForward : gammaCylinder (𝟙 B) b ⟶ gammaCylinder (𝟙 D) d :=
  gammaCylinderMap (a := 𝟙 B) (b := b) (a' := 𝟙 D) (b' := d)
    v v (by rw [Category.id_comp, Category.comp_id]) hv

include hiv in
/-- The shared singular model receives the entire torus on both legs of a strict square. -/
theorem simplicialTorusToGamma_natural :
    simplicialTorusToGamma f b i hi ≫ zeroGamma.map (gammaForward b d v hv) =
      simplicialEndPushoutMap f g j hj ≫ simplicialTorusToGamma g d k hk := by
  have hTensor : gammaIntervalSimplex B ≫ zeroGamma.map (tensMapL v interval) =
      (zeroGamma.map v ⊗ₘ 𝟙 interval) ≫ gammaIntervalSimplex D := by
    apply NatTrans.ext
    funext a
    exact ConcreteCategory.hom_ext _ _ fun _ => rfl
  have hLeg : gammaCylinderLeg b ≫ zeroGamma.map (gammaForward b d v hv) =
      (zeroGamma.map v ⊗ₘ 𝟙 interval) ≫ gammaCylinderLeg d := by
    rw [gammaCylinderLeg, Category.assoc, ← Functor.map_comp, gammaForward,
      gammaCylinderMap_interval, Functor.map_comp, ← Category.assoc, hTensor, Category.assoc]
  have hBase : gammaVertexLeg b ≫ zeroGamma.map (gammaForward b d v hv) =
      zeroGamma.map v ≫ gammaVertexLeg d := by
    rw [gammaVertexLeg, ← Functor.map_comp, gammaForward, gammaCylinderMap_base, Functor.map_comp]
  have hMaps : (i ⊗ₘ 𝟙 interval) ≫ (zeroGamma.map v ⊗ₘ 𝟙 interval) =
      (j ⊗ₘ 𝟙 interval) ≫ (k ⊗ₘ 𝟙 interval) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hiv]
  apply pushout.hom_ext
  · change simplicialTorusCylinder f ≫ _ = simplicialTorusCylinder f ≫ _
    rw [← Category.assoc, ← Category.assoc, simplicialTorusToGamma_cylinder,
      simplicialEndPushoutMap_cylinder, Category.assoc (i ⊗ₘ 𝟙 interval), hLeg,
      Category.assoc (j ⊗ₘ 𝟙 interval) (simplicialTorusCylinder g), simplicialTorusToGamma_cylinder]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ gammaCylinderLeg d) hMaps).trans (Category.assoc _ _ _))
  · change simplicialTorusVertex f ≫ _ = simplicialTorusVertex f ≫ _
    rw [← Category.assoc, ← Category.assoc, simplicialTorusToGamma_vertex,
      simplicialEndPushoutMap_vertex, Category.assoc i, hBase,
      Category.assoc j (simplicialTorusVertex g), simplicialTorusToGamma_vertex]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ gammaVertexLeg d) hiv).trans (Category.assoc _ _ _))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
