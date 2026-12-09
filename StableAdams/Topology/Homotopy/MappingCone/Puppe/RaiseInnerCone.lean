module

public import StableAdams.Topology.Homotopy.MappingCone.Puppe.HeightFormulas
public import StableAdams.Topology.Homotopy.MappingCone.ParametrizedLift

@[expose] public section

/-!
# Raising the outer height over the first mapping cone

At fixed deformation time and outer height, the formula descends from
`Y ⊕ (X × I) ⊕ {apex}` to the first cone. This is the inner quotient step
of the Puppe outer-height deformation.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.Puppe

open StableAdams.SphereKTheory.TopologicalMappingCone

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Parameter `p.1=(s,v)` contains deformation time `s` and original outer
height `v`; `p.2` is a point of the first cone. -/
def raiseInner (f : C(X, Y)) [Nonempty X] :
    C((unitInterval × unitInterval) × Space f, Space (collapse f)) := by
  let g : C((unitInterval × unitInterval) × Y, Space (collapse f)) :=
    ⟨fun p => cylinder (collapse f) (base f p.2, p.1.2),
      (cylinder (collapse f)).continuous.comp
        (((base f).continuous.comp continuous_snd).prodMk continuous_fst.snd)⟩
  let h : C((unitInterval × unitInterval) × (X × unitInterval),
      Space (collapse f)) :=
    ⟨fun p => cylinder (collapse f)
        (cylinder f p.2, raiseTime p.1.1 p.2.2 p.1.2),
      (cylinder (collapse f)).continuous.comp
        (((cylinder f).continuous.comp continuous_snd).prodMk
          (continuous_raiseTime.comp
            (continuous_fst.fst.prodMk
              (continuous_snd.snd.prodMk continuous_fst.snd))))⟩
  let z : C(unitInterval × unitInterval, Space (collapse f)) :=
    ⟨fun p => cylinder (collapse f) (apex f, raiseTime p.1 1 p.2),
      (cylinder (collapse f)).continuous.comp
        (continuous_const.prodMk
          (continuous_raiseTime.comp
            (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))))⟩
  refine liftParam f g h z ?_ ?_
  · intro p x
    change cylinder (collapse f) (base f (f x), p.2) =
      cylinder (collapse f) (cylinder f (x, 0), raiseTime p.1 0 p.2)
    simp
  · intro p x
    change cylinder (collapse f) (cylinder f (x, 1), raiseTime p.1 1 p.2) =
      cylinder (collapse f) (apex f, raiseTime p.1 1 p.2)
    simp

@[simp] theorem raiseInner_base (f : C(X, Y)) [Nonempty X]
    (s v : unitInterval) (y : Y) :
    raiseInner f ((s, v), base f y) =
      cylinder (collapse f) (base f y, v) := rfl

@[simp] theorem raiseInner_cylinder (f : C(X, Y)) [Nonempty X]
    (s v u : unitInterval) (x : X) :
    raiseInner f ((s, v), cylinder f (x, u)) =
      cylinder (collapse f) (cylinder f (x, u), raiseTime s u v) := rfl

@[simp] theorem raiseInner_apex (f : C(X, Y)) [Nonempty X]
    (s v : unitInterval) :
    raiseInner f ((s, v), apex f) =
      cylinder (collapse f) (apex f, raiseTime s 1 v) := rfl

/-- At outer height one, every first-cone point maps to the outer apex. -/
theorem raiseInner_outer_one (f : C(X, Y)) [Nonempty X]
    (s : unitInterval) (z : Space f) :
    raiseInner f ((s, 1), z) = apex (collapse f) := by
  induction z using Quot.inductionOn with
  | _ raw =>
    rcases raw with y | q
    · change raiseInner f ((s, 1), base f y) = _
      simp
    · rcases q with ⟨x, u⟩ | q
      · change raiseInner f ((s, 1), cylinder f (x, u)) = _
        simp
      · cases q
        change raiseInner f ((s, 1), apex f) = _
        simp

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber.Puppe
