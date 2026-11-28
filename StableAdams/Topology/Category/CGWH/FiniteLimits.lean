module

public import StableAdams.Topology.Category.CGWH.WeakHausdorff.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import StableAdams.Topology.Homotopy.Cofibration.CompactlyGenerated
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.Lemma
public import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
public import StableAdams.Topology.Algebra.Monoid.UnitsTopology

@[expose] public section

/-!
# The category of CGWH spaces and its finite limits

`CGWH` is the full subcategory of `TopCat` on compactly generated weak Hausdorff spaces. For a
finite diagram `D : J ⥤ CGWH`, the set of compatible tuples `L` with the subspace topology of the
product is weak Hausdorff, and its k-ification `kL` with the coordinate projections is a limit cone
in `CGWH`. For a CGWH domain a function into `kL` is continuous iff all coordinates are. This covers
finite products, pullbacks and the terminal object; `kL` is not identified with `L` as a space.
-/

open CategoryTheory Limits TopologicalSpace

namespace StableAdams.SectionedFibrationClassification

universe u

/-- Compactly generated weak Hausdorff spaces. -/
def IsCGWH : ObjectProperty TopCat.{u} := fun X => UCompactlyGeneratedSpace.{u} X ∧ IsWeakHausdorff X

/-- **The category `CGWH`.** -/
abbrev CGWH := IsCGWH.{u}.FullSubcategory

namespace CGWH

variable {J : Type} [SmallCategory J] [Finite J] (D : J ⥤ CGWH.{u})

/-- The compatible tuples of a diagram, with the subspace topology of the product. -/
abbrev Tuples : Type u :=
  {x : ∀ j, (D.obj j).obj // ∀ {i j : J} (f : i ⟶ j), (D.map f).hom (x i) = x j}

lemma isWeakHausdorff_tuples : IsWeakHausdorff (Tuples D) :=
  (isWeakHausdorff_pi₀ (fun j => (D.obj j).obj) fun j => (D.obj j).property.2).subtype _

/-- The limit object `kL`. -/
def limitObj : CGWH.{u} :=
  ⟨TopCat.of (KSpace (Tuples D)), inferInstanceAs (UCompactlyGeneratedSpace.{u} (KSpace (Tuples D))),
    (isWeakHausdorff_tuples D).kification⟩

/-- The coordinate projection `kL → D j`. -/
def proj (j : J) : limitObj D ⟶ D.obj j :=
  ObjectProperty.homMk (TopCat.ofHom ⟨fun x => (show Tuples D from x).1 j,
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_kspace_val)⟩)

/-- **The limit cone** with point `kL` and the coordinate projections. -/
def limitCone : Cone D where
  pt := limitObj D
  π :=
    { app := proj D
      naturality := fun i j f => by
        ext x
        exact ((show Tuples D from x).2 f).symm }

/-- The underlying function of a projection is the coordinate. -/
lemma proj_apply (j : J) (x : Tuples D) : (proj D j).hom x = x.1 j := rfl

/-- **Coordinate test**: for a CGWH domain `T`, a function into `kL` is continuous iff all its
coordinates are continuous. -/
theorem continuous_iff {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    (g : T → Tuples D) :
    @Continuous T (KSpace (Tuples D)) _ _ g ↔ ∀ j, Continuous fun t => (g t).1 j := by
  refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff T (Tuples D) g).symm.trans ?_
  rw [continuous_induced_rng, continuous_pi_iff]
  rfl

/-- The induced map from a cone. -/
def lift (s : Cone D) : s.pt ⟶ limitObj D :=
  haveI := s.pt.property.1
  ObjectProperty.homMk (TopCat.ofHom ⟨fun t => (⟨fun j => (s.π.app j).hom t, fun {i j} f => by
      have := congrArg (fun φ => φ.hom t) (s.w f)
      exact this⟩ : Tuples D), (continuous_iff D _).2 fun j => (s.π.app j).hom.hom.continuous⟩)

/-- **`kL` is the limit in `CGWH`.** -/
def isLimit : IsLimit (limitCone D) where
  lift := lift D
  fac s j := by ext t; rfl
  uniq s m hm := by
    ext t
    refine Subtype.ext (funext fun j => ?_)
    exact congrArg (fun φ => φ.hom t) (hm j)

/-- **Finite limits in `CGWH`**: finite products, pullbacks and the terminal object included. -/
instance : HasFiniteLimits CGWH.{u} where
  out J _ _ := { has_limit := fun D => ⟨⟨⟨limitCone D, isLimit D⟩⟩⟩ }

/-- **`L` is the ordinary topological limit**: the compatible-tuple space with the subspace
topology of the product is the point of Mathlib's limit cone of the underlying `TopCat` diagram. -/
lemma tuples_eq_topLimit : (TopCat.limitCone.{0, u} (D ⋙ IsCGWH.ι)).pt = TopCat.of (Tuples D) := rfl

end CGWH

end StableAdams.SectionedFibrationClassification
