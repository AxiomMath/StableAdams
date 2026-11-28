module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.Degreewise
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# Reduced chains of pointed simplicial sets

For a coefficient module `R` (an object of `ModuleCat ℤ`):

* `ZT R : Pointed ⥤ ModuleCat ℤ`, `X ↦ coker(R = ∐_{*} R → ∐_X R)`: the summand of the basepoint is
  killed. This is literally the cokernel of the map of Mathlib's simplicial chains induced by the
  basepoint, so it computes relative chains of the pair `(*, X)`;
* `isZero_ZT_of_subsingleton`: for a point the reduced group is zero;
* `redChains R X`: the alternating face complex of `X ⋙ ZT R` (reduced simplicial chains).
-/

noncomputable section

open CategoryTheory Limits AlgebraicTopology

universe u

namespace StableAdams.ConnectiveComplexKTheory.GammaConnectivity

variable (R : ModuleCat.{u} ℤ)

/-- The basepoint inclusion `PUnit → X` of underlying types. -/
def ptFun (X : Pointed.{u}) : PUnit.{u + 1} → X := fun _ => X.point

/-- The map `∐_{*} R → ∐_X R` of the basepoint summand. -/
abbrev ptSummand (X : Pointed.{u}) := (sigmaConst.obj R).map (TypeCat.ofHom (ptFun X))

/-- The reduced group `coker(∐_{*} R → ∐_X R)`. -/
abbrev ZTobj (X : Pointed.{u}) : ModuleCat.{u} ℤ := cokernel (ptSummand R X)

theorem ptSummand_naturality {X Y : Pointed.{u}} (f : X ⟶ Y) :
    ptSummand R X ≫ (sigmaConst.obj R).map (TypeCat.ofHom f.toFun) = 𝟙 _ ≫ ptSummand R Y := by
  rw [Category.id_comp, ← Functor.map_comp]
  congr 1
  ext x
  exact f.map_point

/-- The induced map of reduced groups. -/
def ZTmap {X Y : Pointed.{u}} (f : X ⟶ Y) : ZTobj R X ⟶ ZTobj R Y :=
  cokernel.map _ _ (𝟙 _) ((sigmaConst.obj R).map (TypeCat.ofHom f.toFun)) (ptSummand_naturality R f).symm

@[reassoc (attr := simp)]
theorem π_ZTmap {X Y : Pointed.{u}} (f : X ⟶ Y) :
    cokernel.π _ ≫ ZTmap R f = (sigmaConst.obj R).map (TypeCat.ofHom f.toFun) ≫ cokernel.π _ := by
  simp [ZTmap]

/-- **The reduced free functor.** -/
def ZT : Pointed.{u} ⥤ ModuleCat.{u} ℤ where
  obj := ZTobj R
  map := ZTmap R
  map_id X := by
    refine coequalizer.hom_ext ?_
    rw [π_ZTmap, Category.comp_id]
    have h : TypeCat.ofHom (𝟙 X : X ⟶ X).toFun = 𝟙 X.X := rfl
    rw [h, (sigmaConst.obj R).map_id, Category.id_comp]
  map_comp f g := by
    refine coequalizer.hom_ext ?_
    rw [π_ZTmap, π_ZTmap_assoc, π_ZTmap, ← Category.assoc, ← Functor.map_comp]
    rfl

@[reassoc (attr := simp)]
theorem π_ZT_map {X Y : Pointed.{u}} (f : X ⟶ Y) :
    cokernel.π _ ≫ (ZT R).map f = (sigmaConst.obj R).map (TypeCat.ofHom f.toFun) ≫ cokernel.π (ptSummand R Y) :=
  π_ZTmap R f

/-- **The reduced group of a point is zero.** -/
theorem isZero_ZT_of_subsingleton (X : Pointed.{u}) [Subsingleton X] : IsZero ((ZT R).obj X) := by
  have hb : Function.Bijective (ptFun X) :=
    ⟨fun _ _ _ => rfl, fun x => ⟨PUnit.unit, Subsingleton.elim _ _⟩⟩
  have : IsIso (TypeCat.ofHom (ptFun X)) := (isIso_iff_bijective _).2 hb
  have : IsIso (ptSummand R X) := Functor.map_isIso _ _
  exact isZero_cokernel_of_epi _

/-- **Reduced simplicial chains** of a pointed simplicial set. -/
noncomputable abbrev redChains (X : StableAdams.GammaSpaceHomotopyTheory.PtSSet.{u}) : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj (X ⋙ ZT R)

end StableAdams.ConnectiveComplexKTheory.GammaConnectivity
