module

public import StableAdams.Topology.Compactness.CompactlyGenerated.KProductCoherence
public import StableAdams.Topology.Category.CGWH.Pointed.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# Limits of pointed CGWH spaces

* `isWeakHausdorff_pi_any`: an arbitrary product of weak Hausdorff spaces is weak Hausdorff (the
  `isClosed_range_pi` argument, which does not use finiteness of the index).
* For `D : J ⥤ PtCGWH.{u}` the limit is the compact-test `k`-ification of the space of compatible
  tuples (subspace of the product), based at the tuple of basepoints.
-/

open CategoryTheory Limits Topology TopologicalSpace StableAdams.ArithmeticFractureSquare.CompactTest Set

universe u

namespace StableAdams.SectionedFibrationClassification.TopSp

open PtCGWH

/-- Compact Hausdorff images in an arbitrary product of weak Hausdorff spaces are closed. -/
theorem isWeakHausdorff_pi_any {ι : Type u} (Y : ι → Type u) [∀ i, TopologicalSpace (Y i)]
    (hY : ∀ i, IsWeakHausdorff (Y i)) : IsWeakHausdorff (∀ i, Y i) := by
  intro K f
  let fi : ∀ i, C(K, Y i) := fun i => ⟨fun k => f k i, (continuous_apply i).comp f.continuous⟩
  have : ∀ i, CompactSpace (range (fi i)) := fun i => (hY i).compactSpace_range (fi i)
  have : ∀ i, T2Space (range (fi i)) := fun i => (hY i).t2Space_range (fi i)
  let g : K → ∀ i, range (fi i) := fun k i => rangeFactorization (fi i) k
  have hg : Continuous g := continuous_pi fun i => (fi i).continuous.rangeFactorization
  have hΦ : Topology.IsClosedEmbedding (Pi.map fun i => (Subtype.val : range (fi i) → Y i)) :=
    Topology.IsClosedEmbedding.piMap fun i =>
      (hY i).isClosed_range (fi i) |>.isClosedEmbedding_subtypeVal
  have hrange : range f = Pi.map (fun i => (Subtype.val : range (fi i) → Y i)) '' range g := by
    ext x
    simp only [mem_range, mem_image]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨g k, ⟨k, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
  rw [hrange]
  exact hΦ.isClosedMap _ (isCompact_range hg).isClosed

section Lim

variable {J : Type u} [Category.{u} J] (D : J ⥤ PtCGWH.{u})

/-- Compatible tuples, with the subspace topology of the product. -/
abbrev Tup : Type u := {x : ∀ j, D.obj j // ∀ {i j : J} (f : i ⟶ j), D.map f (x i) = x j}

theorem isWeakHausdorff_tup : IsWeakHausdorff (Tup D) :=
  (isWeakHausdorff_pi_any (fun j => (D.obj j : Type u)) fun j => (D.obj j).wh).subtype _

/-- The limit object: the `k`-ification of the compatible tuples. -/
def limObj : PtCGWH.{u} :=
  PtCGWH.of (kify.{u} (Tup D)) (isWeakHausdorff_kify (isWeakHausdorff_tup D))
    (WithGeneratedByTopology.equiv.symm ⟨fun j => (D.obj j).pt, fun f => map_pt' (D.map f)⟩)

/-- The identity `lim D ≃ Tup D` (forgetting the `k`-ification). -/
def tupEquiv : (limObj D : Type u) ≃ Tup D := WithGeneratedByTopology.equiv (X := tests.{u})

theorem continuous_tupEquiv : Continuous (tupEquiv D) :=
  WithGeneratedByTopology.continuous_equiv (X := tests.{u}) (Y := Tup D)

/-- The projection `lim D → D j`. -/
def limProj (j : J) : limObj D ⟶ D.obj j :=
  homMk ⟨fun x => (tupEquiv D x).1 j,
    (continuous_apply (A := fun j => (D.obj j : Type u)) j).comp
      (continuous_subtype_val.comp (continuous_tupEquiv D))⟩
    rfl

theorem limProj_apply (j : J) (x : limObj D) :
    limProj D j x = (tupEquiv D x).1 j := rfl

/-- The limit cone. -/
def limCone : Cone D where
  pt := limObj D
  π :=
    { app := limProj D
      naturality := fun i j f => by
        ext x
        exact ((tupEquiv D x).2 f).symm }

variable {D}

/-- The tuple of a cone point. -/
def coneTup (s : Cone D) (t : s.pt) : Tup D :=
  ⟨fun j => s.π.app j t, fun {i j} f => by
    have := congrArg (fun φ => φ t) (s.w f)
    exact this⟩

theorem continuous_coneTup (s : Cone D) : Continuous (coneTup s) :=
  Continuous.subtype_mk
    (continuous_pi (A := fun j => (D.obj j : Type u)) fun j => continuous_hom (s.π.app j)) _

/-- The induced map into the limit. -/
def limLift (s : Cone D) : s.pt ⟶ limObj D :=
  homMk ⟨(tupEquiv D).symm ∘ coneTup s,
    continuous_symm_comp (W := s.pt) (Y := Tup D) (continuous_coneTup s)⟩
    (by
      apply (tupEquiv D).injective
      exact Subtype.ext (funext fun j => map_pt' (s.π.app j)))

variable (D)

/-- **The limit cone is a limit in `PtCGWH`.** -/
def limConeIsLimit : IsLimit (limCone D) where
  lift := limLift
  fac s j := by ext x; rfl
  uniq s m hm := by
    ext t
    apply (tupEquiv D).injective
    exact Subtype.ext (funext fun j => (congrArg (fun φ => φ t) (hm j) :))

end Lim

instance hasLimitsOfSize : HasLimitsOfSize.{u, u} PtCGWH.{u} where
  has_limits_of_shape _ _ :=
    { has_limit := fun D => ⟨⟨⟨limCone D, limConeIsLimit D⟩⟩⟩ }

instance hasLimitsOfSize₀ : HasLimitsOfSize.{0, 0} PtCGWH.{u} :=
  hasLimitsOfSizeShrink.{0, 0, u, u} _

end StableAdams.SectionedFibrationClassification.TopSp
