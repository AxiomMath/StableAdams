module

public import StableAdams.Topology.Homotopy.MappingTorus.Cover
public import Aesop.BuiltinRules

@[expose] public section

/-!
# Collapse to the mapping torus of a point

The collapse to a point in the vertex coordinate preserves and reflects membership in the
seam, the open cylinder, and its end strips. The torus of a point is the endpoint quotient.
-/

open Set Topology unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

universe u
variable {X : Type u} [TopologicalSpace X] (f : C(X, X))

/-- The identity endomorphism of a point, in the same universe as the vertex space. -/
abbrev pointId : C(PUnit.{u+1}, PUnit.{u+1}) := ContinuousMap.id _

/-- Forget the vertex coordinate, retaining the torus and its interval coordinate. -/
def toPointTorus : C(Torus f, Torus (pointId.{u})) :=
  desc f (ContinuousMap.const X (vertex pointId PUnit.unit))
    ⟨fun z => cylinder pointId (z.1, PUnit.unit),
      (cylinder pointId).continuous.comp (continuous_fst.prodMk continuous_const)⟩
    (fun _ => cylinder_zero _ _) (fun _ => cylinder_one _ _)

@[simp] theorem toPointTorus_vertex (x : X) :
    toPointTorus f (vertex f x) = vertex pointId PUnit.unit := rfl

@[simp] theorem toPointTorus_cylinder (t : I) (x : X) :
    toPointTorus f (cylinder f (t, x)) = cylinder pointId (t, PUnit.unit) := rfl

private theorem vertex_not_mem_strip (x : X) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    vertex f x ∉ strip f a b := by
  rintro ⟨⟨t, y⟩, ht, e⟩
  exact not_vertex_of_interior f
    (ne_of_gt (show (0 : I) < t from ha.trans_lt ht.1))
    (ne_of_lt (show t < (1 : I) from ht.2.trans_le hb)) y x e.symm

/-- The collapse retains exactly the same open strips. -/
theorem toPointTorus_mem_strip {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (z : Torus f) :
    toPointTorus f z ∈ strip (pointId.{u}) a b ↔ z ∈ strip f a b := by
  induction z using Quot.ind with
  | mk r =>
    rcases r with x | ⟨t, x⟩
    · change vertex pointId PUnit.unit ∈ _ ↔ vertex f x ∈ _
      exact (iff_false_intro (vertex_not_mem_strip _ _ ha hb)).trans
        (iff_false_intro (vertex_not_mem_strip _ _ ha hb)).symm
    · change cylinder pointId (t, PUnit.unit) ∈ _ ↔ cylinder f (t, x) ∈ _
      exact (cylinder_mem_strip_iff _ ha hb t _).trans (cylinder_mem_strip_iff f ha hb t x).symm

/-- The collapse retains the seam neighborhood. -/
theorem toPointTorus_mem_seamOpen (z : Torus f) :
    toPointTorus f z ∈ seamOpen (pointId.{u}) ↔ z ∈ seamOpen f := by
  induction z using Quot.ind with
  | mk r =>
    rcases r with x | ⟨t, x⟩
    · change vertex pointId PUnit.unit ∈ _ ↔ vertex f x ∈ _
      exact iff_of_true (vertex_mem_seamOpen _ _) (vertex_mem_seamOpen f x)
    · change cylinder pointId (t, PUnit.unit) ∈ _ ↔ cylinder f (t, x) ∈ _
      exact (cylinder_mem_seamOpen_iff _ t _).trans (cylinder_mem_seamOpen_iff f t x).symm

/-- The collapse retains the full open cylinder. -/
theorem toPointTorus_mem_interiorOpen (z : Torus f) :
    toPointTorus f z ∈ interiorOpen (pointId.{u}) ↔ z ∈ interiorOpen f := by
  simp only [interiorOpen_eq_strip]
  exact toPointTorus_mem_strip f le_rfl le_rfl z

private def fromInterval : C(IntervalCircle, Torus (pointId.{u})) :=
  ⟨Quot.lift (fun t : Icc (0 : ℝ) (0 + 1) =>
      cylinder pointId (⟨t, by simpa only [zero_add] using t.property⟩, PUnit.unit)) (by
        rintro _ _ ⟨⟩
        change cylinder (pointId.{u}) (0, PUnit.unit) = cylinder pointId (_, PUnit.unit)
        refine (cylinder_zero _ _).trans ((cylinder_one pointId PUnit.unit).symm.trans ?_)
        exact congrArg (fun t : I => cylinder pointId (t, PUnit.unit))
          (Subtype.ext (zero_add (1 : ℝ)).symm)),
    continuous_quot_lift _ ((cylinder pointId).continuous.comp
      ((continuous_subtype_val.subtype_mk (fun t : Icc (0 : ℝ) (0 + 1) =>
        by simpa only [zero_add] using t.property)).prodMk continuous_const))⟩

private theorem fromInterval_apply (t : I) :
    fromInterval (intervalQuot t) = cylinder (pointId.{u}) (t, PUnit.unit) := rfl

/-- The torus of a point is the literal interval quotient, with the interval unchanged. -/
def pointTorusHomeo : Torus (pointId.{u}) ≃ₜ IntervalCircle where
  toFun := collapse pointId
  invFun := fromInterval
  left_inv z := by
    induction z using Quot.ind with
    | mk r =>
      rcases r with x | ⟨t, x⟩ <;> cases x
      · change fromInterval (intervalQuot 0) = vertex pointId PUnit.unit
        rw [fromInterval_apply, cylinder_zero]
      · rfl
  right_inv z := by
    induction z using Quot.ind with
    | mk t => rfl
  continuous_toFun := (collapse pointId).continuous
  continuous_invFun := fromInterval.continuous

/-- Forgetting the vertex coordinate and identifying the torus of a point gives the actual
collapse to the endpoint quotient. -/
theorem pointTorusHomeo_toPointTorus (z : Torus f) :
    pointTorusHomeo (toPointTorus f z) = collapse f z := by
  induction z using Quot.ind with
  | mk r => rcases r with x | ⟨t, x⟩ <;> rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
