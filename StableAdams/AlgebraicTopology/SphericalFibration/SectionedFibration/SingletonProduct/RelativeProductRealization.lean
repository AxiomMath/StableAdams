module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SingletonProduct.RelativeProduct
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.PointFiber
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.FiniteLimits
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Set Topology Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SpecialPathConeClosure StableAdams.GammaSpaceHomotopyTheory.CGLimits StableAdams.ArithmeticFractureSquare.SlicedFibre
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration.RelativeProduct

variable {ι : Type} [Fintype ι] {B : SSet.{u}} {A C : ι → SSet.{u}}
  (p : ∀ i, A i ⟶ C i) (a : ∀ i, B ⟶ C i)

def realizedProductLimit (A : ι → SSet.{u}) :
    IsLimit (Fan.mk (realCG.obj (SSetPi A)) (fun i ↦ realCG.map (sπ i))) :=
  isLimitFanMkObjOfIsLimit realCG A (fun i ↦ sπ i) product_isLimit

theorem realizedProduct_ext {x y : |SSetPi A|}
    (h : ∀ i, SSet.toTop.map (sπ i) x = SSet.toTop.map (sπ i) y) : x = y := by
  let f : realCG.obj (SSetPi A) ⟶ realCG.obj (SSetPi A) :=
    CompactlyGenerated.ofHom (ContinuousMap.const _ x)
  let g : realCG.obj (SSetPi A) ⟶ realCG.obj (SSetPi A) :=
    CompactlyGenerated.ofHom (ContinuousMap.const _ y)
  have e : f = g := (realizedProductLimit A).hom_ext fun j ↦ by
    ext z
    exact h j.as
  exact congrArg (fun k ↦ k x) e

omit [Fintype ι] in
theorem realized_pullback :
    IsPullback (realCG.map (tuple p a)) (realCG.map (base p a))
      (realCG.map (spiMap p)) (realCG.map (slift a)) :=
  (pullback_square p a).map realCG

theorem realized_ext {x y : |obj p a|}
    (hb : SSet.toTop.map (base p a) x = SSet.toTop.map (base p a) y)
    (hc : ∀ i, SSet.toTop.map (coord p a i) x = SSet.toTop.map (coord p a i) y) : x = y := by
  let f : realCG.obj (obj p a) ⟶ realCG.obj (obj p a) :=
    CompactlyGenerated.ofHom (ContinuousMap.const _ x)
  let g : realCG.obj (obj p a) ⟶ realCG.obj (obj p a) :=
    CompactlyGenerated.ofHom (ContinuousMap.const _ y)
  have e : f = g := (realized_pullback p a).hom_ext (by
    ext z
    apply realizedProduct_ext
    intro i
    change SSet.toTop.map (sπ i) (SSet.toTop.map (tuple p a) x) =
      SSet.toTop.map (sπ i) (SSet.toTop.map (tuple p a) y)
    have he : tuple p a ≫ sπ i = coord p a i := rfl
    simpa only [← ConcreteCategory.comp_apply, ← SSet.toTop.map_comp, he] using hc i) (by
      ext z
      exact hb)
  exact congrArg (fun k ↦ k x) e

variable (b : |B|)

abbrev realFactors := KSpace (∀ i, PointFibre (p i) (SSet.toTop.map (a i) b))

def fibreCoordinates : C(PointFibre (base p a) b, realFactors p a b) := by
  letI : UCompactlyGeneratedSpace.{u} (PointFibre (base p a) b) :=
    point_fibre_compactlyGenerated _ _
  let f : PointFibre (base p a) b → realFactors p a b := fun x i ↦
    ⟨SSet.toTop.map (coord p a i) x.val, by
      have h := congrArg (fun k ↦ SSet.toTop.map k x.val) (coord_base p a i)
      simpa only [SSet.toTop.map_comp, ConcreteCategory.comp_apply, x.property] using h⟩
  refine ⟨f, continuous_toKSpace (Y := ∀ i, PointFibre (p i) (SSet.toTop.map (a i) b)) _ (continuous_pi fun i ↦ ?_)⟩
  exact Continuous.subtype_mk
    ((SSet.toTop.map (coord p a i)).hom.continuous.comp continuous_subtype_val) _

def factorsFan : Fan (fun i ↦ realCG.obj (A i)) :=
  Fan.mk (CompactlyGenerated.of (realFactors p a b)) (fun i ↦ CompactlyGenerated.ofHom
    ⟨fun x : realFactors p a b ↦ (x i).val,
      continuous_subtype_val.comp ((continuous_apply i).comp (continuous_ofKSpace _))⟩)

def factorsTuple :
    CompactlyGenerated.of (realFactors p a b) ⟶ realCG.obj (SSetPi A) :=
  (realizedProductLimit A).lift (factorsFan p a b)

theorem factorsTuple_coord (i : ι) (x : realFactors p a b) :
    SSet.toTop.map (sπ i) (factorsTuple p a b x) = (x i).val := by
  exact congrArg (fun k ↦ k x) ((realizedProductLimit A).fac (factorsFan p a b) ⟨i⟩)

def factorsBase : CompactlyGenerated.of (realFactors p a b) ⟶ realCG.obj B :=
  CompactlyGenerated.ofHom (ContinuousMap.const _ b)

theorem factors_square :
    factorsTuple p a b ≫ realCG.map (spiMap p) =
      factorsBase p a b ≫ realCG.map (slift a) := by
  apply (realizedProductLimit C).hom_ext
  intro i
  ext x
  change SSet.toTop.map (sπ i.as) (SSet.toTop.map (spiMap p) (factorsTuple p a b x)) =
    SSet.toTop.map (sπ i.as) (SSet.toTop.map (slift a) b)
  rw [← ConcreteCategory.comp_apply, ← SSet.toTop.map_comp, spiMap_π,
    SSet.toTop.map_comp, ConcreteCategory.comp_apply, factorsTuple_coord,
    ← ConcreteCategory.comp_apply, ← SSet.toTop.map_comp, slift_π]
  exact (x i.as).property

def factorsLift : CompactlyGenerated.of (realFactors p a b) ⟶ realCG.obj (obj p a) :=
  (realized_pullback p a).lift (factorsTuple p a b) (factorsBase p a b) (factors_square p a b)

theorem factorsLift_base (x : realFactors p a b) :
    SSet.toTop.map (base p a) (factorsLift p a b x) = b :=
  congrArg (fun k ↦ k x) ((realized_pullback p a).lift_snd (factorsTuple p a b) (factorsBase p a b)
    (factors_square p a b))

theorem factorsLift_coord (i : ι) (x : realFactors p a b) :
    SSet.toTop.map (coord p a i) (factorsLift p a b x) = (x i).val := by
  have h := congrArg (fun k ↦ SSet.toTop.map (sπ i) (k x))
    ((realized_pullback p a).lift_fst (factorsTuple p a b) (factorsBase p a b)
      (factors_square p a b))
  change SSet.toTop.map (sπ i) (SSet.toTop.map (tuple p a) (factorsLift p a b x)) = _ at h
  rw [← ConcreteCategory.comp_apply, ← SSet.toTop.map_comp,
    show tuple p a ≫ sπ i = coord p a i from rfl, factorsTuple_coord] at h
  exact h

def fibreHomeo : PointFibre (base p a) b ≃ₜ realFactors p a b where
  toFun := fibreCoordinates p a b
  invFun x := ⟨factorsLift p a b x, factorsLift_base p a b x⟩
  left_inv x := Subtype.ext (realized_ext p a ((factorsLift_base p a b _).trans x.property.symm)
    (fun i ↦ factorsLift_coord p a b i _))
  right_inv x := funext fun i ↦ Subtype.ext (factorsLift_coord p a b i x)
  continuous_toFun := (fibreCoordinates p a b).continuous
  continuous_invFun := Continuous.subtype_mk (ConcreteCategory.hom (factorsLift p a b)).continuous _

theorem fibreHomeo_coord (x : PointFibre (base p a) b) (i : ι) :
    (fibreHomeo p a b x i).val = SSet.toTop.map (coord p a i) x.val := rfl

end StableAdams.SectionedSmashFibration.RelativeProduct
