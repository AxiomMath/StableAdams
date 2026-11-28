module

public import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.BasedSphereMap
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open scoped Topology Topology.Homotopy unitInterval
open StableAdams.SphereKTheory.EuclideanUnitSphere StableAdams.NorthPoleCubeCollapse

universe u v

namespace StableAdams.SphereGenLoopComparison

section

variable (n : ℕ) {X : Type u} [TopologicalSpace X] (x : X)

/-- A map out of the cube that is constant on the boundary factors through the collapse. -/
theorem factorsThrough_northCubeToSphere {Z : Type v} (p : (I^ Fin (n + 1)) → Z) (z : Z)
    (hp : ∀ y ∈ Cube.boundary (Fin (n + 1)), p y = z) :
    Function.FactorsThrough p (northCubeToSphere (n + 1)) := by
  intro a b hab
  rcases (northCubeToSphere_eq_iff _ a b).1 hab with rfl | ⟨ha, hb⟩
  · rfl
  · rw [hp a ha, hp b hb]

/-- The product of the identity on `I` with the collapse map. -/
def cylinderCollapse : C(I × I^ Fin (n + 1), I × Sphere (n + 1)) :=
  (ContinuousMap.id I).prodMap (northCubeToSphere (n + 1))

theorem isQuotientMap_cylinderCollapse : Topology.IsQuotientMap (cylinderCollapse n) :=
  Topology.IsQuotientMap.of_surjective_continuous
    (Function.surjective_id.prodMap (northCubeToSphere_surjective n))
    (cylinderCollapse n).continuous

/-- Precomposition with the collapse map. -/
def toLoop (f : BasedSphereMap (n + 1) X x) : Ω^ (Fin (n + 1)) X x :=
  ⟨f.1.comp (northCubeToSphere (n + 1)), fun y hy ↦ by
    change f.1 (northCubeToSphere (n + 1) y) = x
    rw [northCubeToSphere_boundary _ y hy, f.2]⟩

/-- Descent of a cubical loop along the collapse map. -/
def ofLoop (p : Ω^ (Fin (n + 1)) X x) : BasedSphereMap (n + 1) X x :=
  ⟨(isQuotientMap_northCubeToSphere n).lift p.1
      (factorsThrough_northCubeToSphere n p.1 x p.2), by
    have hz : (fun _ ↦ 0 : I^ Fin (n + 1)) ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl rfl⟩
    rw [← northCubeToSphere_boundary (n + 1) _ hz]
    exact (DFunLike.congr_fun ((isQuotientMap_northCubeToSphere n).lift_comp p.1
      (factorsThrough_northCubeToSphere n p.1 x p.2)) _).trans (p.2 _ hz)⟩

/-- Based sphere maps correspond to cubical loops by precomposition with the collapse. -/
def mapEquiv : BasedSphereMap (n + 1) X x ≃ Ω^ (Fin (n + 1)) X x where
  toFun := toLoop n x
  invFun := ofLoop n x
  left_inv f := by
    apply Subtype.ext
    ext s
    obtain ⟨y, rfl⟩ := northCubeToSphere_surjective n s
    exact DFunLike.congr_fun ((isQuotientMap_northCubeToSphere n).lift_comp (toLoop n x f).1
      (factorsThrough_northCubeToSphere n (toLoop n x f).1 x (toLoop n x f).2)) y
  right_inv p := Subtype.ext ((isQuotientMap_northCubeToSphere n).lift_comp p.1
    (factorsThrough_northCubeToSphere n p.1 x p.2))

theorem homotopicRel_iff (f g : BasedSphereMap (n + 1) X x) :
    f.1.HomotopicRel g.1 {sphereNorthPole (n + 1)} ↔
      GenLoop.Homotopic (mapEquiv n x f) (mapEquiv n x g) := by
  constructor
  · rintro ⟨F⟩
    refine ⟨{ toHomotopy := F.toHomotopy.compContinuousMap (northCubeToSphere (n + 1)),
              prop' := fun t y hy ↦ ?_ }⟩
    change F (t, northCubeToSphere (n + 1) y) = f.1 (northCubeToSphere (n + 1) y)
    rw [northCubeToSphere_boundary _ y hy]
    exact F.eq_fst t rfl
  · rintro ⟨H⟩
    have hq := isQuotientMap_cylinderCollapse n
    have hH : Function.FactorsThrough H (cylinderCollapse n) := by
      rintro ⟨t, a⟩ ⟨t', b⟩ hab
      change (t, northCubeToSphere (n + 1) a) = (t', northCubeToSphere (n + 1) b) at hab
      have ht : t = t' := congrArg Prod.fst hab
      have hab' : northCubeToSphere (n + 1) a = northCubeToSphere (n + 1) b :=
        congrArg Prod.snd hab
      subst t'
      rcases (northCubeToSphere_eq_iff _ a b).1 hab' with hab'' | ⟨ha, hb⟩
      · exact congrArg (fun y ↦ H (t, y)) hab''
      · change H (t, a) = H (t, b)
        rw [H.eq_fst t ha, H.eq_fst t hb]
        change f.1 (northCubeToSphere (n + 1) a) = f.1 (northCubeToSphere (n + 1) b)
        rw [hab']
    let K := hq.lift H.toContinuousMap hH
    have hK : ∀ t y, K (t, northCubeToSphere (n + 1) y) = H (t, y) := fun t y ↦
      DFunLike.congr_fun (hq.lift_comp H.toContinuousMap hH) (t, y)
    refine ⟨{ toContinuousMap := K, map_zero_left := fun s ↦ ?_, map_one_left := fun s ↦ ?_,
              prop' := fun t s hs ↦ ?_ }⟩
    · obtain ⟨y, rfl⟩ := northCubeToSphere_surjective n s
      exact (hK 0 y).trans (H.apply_zero y)
    · obtain ⟨y, rfl⟩ := northCubeToSphere_surjective n s
      exact (hK 1 y).trans (H.apply_one y)
    · have hz : (fun _ ↦ 0 : I^ Fin (n + 1)) ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl rfl⟩
      have hs' := Set.mem_singleton_iff.1 hs
      have hc := northCubeToSphere_boundary (n + 1) _ hz
      change K (t, s) = f.1 s
      calc
        K (t, s) = K (t, northCubeToSphere (n + 1) (fun _ ↦ 0)) :=
          congrArg (fun z ↦ K (t, z)) (hs'.trans hc.symm)
        _ = H (t, fun _ ↦ 0) := hK t _
        _ = f.1 (northCubeToSphere (n + 1) (fun _ ↦ 0)) := H.eq_fst t hz
        _ = f.1 s := congrArg f.1 (hc.trans hs'.symm)

/-- The comparison for a fixed dimension, target space and basepoint. -/
def comparison : Comparison n X x where
  mapEquiv := mapEquiv n x
  precomposition _ := rfl
  homotopic_iff := homotopicRel_iff n x
  classEquiv := Quotient.congr (mapEquiv n x) (homotopicRel_iff n x)
  classEquiv_mk _ := rfl

end

end StableAdams.SphereGenLoopComparison
