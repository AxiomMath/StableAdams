module

public import TauCeti.AlgebraicTopology.Homotopy.Relative.Basic
import all TauCeti.AlgebraicTopology.Homotopy.Relative.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.NumberTheory.Padics.Measure.Basic
import all TauCeti.AlgebraicTopology.SimplicialSet.Homotopy
import all TauCeti.Topology.PathSpace.Moore
public import StableAdams.Topology.Homotopy.HomotopyGroup.Map
public import Mathlib.Tactic.TypeStar
public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory TauCeti StableAdams.ArithmeticFractureSquare.PathModels
open scoped unitInterval Topology Topology.Homotopy

namespace StableAdams.PLocalPicardGroup.HomotopyExcision

variable (P : BasedTopPair) (N : Type*)

private abbrev fiberSpace := pathFiber P.pair.map.hom (P.pair.map P.basepoint)
private abbrev fiberBase : fiberSpace P := pathFiberBase P.pair.map.hom (x₀ := P.basepoint) rfl

private noncomputable def toFiberLoop (p : RelGenLoop N P) : Ω^ N (fiberSpace P) (fiberBase P) := by
  let family : C((I^N) × I, P.pair.fst) := (p : C(_, _)).comp ⟨Prod.swap, continuous_swap⟩
  let loop : C((I^N), fiberSpace P) :=
    ⟨fun x => ⟨(RelGenLoop.boundary p x, family.curry x),
      (RelGenLoop.map_boundary_apply p x).symm, RelGenLoop.apply_one p x⟩,
      continuous_induced_rng.mpr ((RelGenLoop.boundary p).val.continuous.prodMk family.curry.continuous)⟩
  refine ⟨loop, fun x hx => Subtype.ext ?_⟩
  change (RelGenLoop.boundary p x, family.curry x) = (P.basepoint, ContinuousMap.const I _)
  exact Prod.ext ((RelGenLoop.boundary p).2 x hx)
    (ContinuousMap.ext fun s => RelGenLoop.apply_of_mem_boundary p s hx)

private def ofFiberLoop (f : Ω^ N (fiberSpace P) (fiberBase P)) : RelGenLoop N P := by
  let family : C((I^N), C(I, P.pair.fst)) :=
    ⟨fun x => (f x).val.2, continuous_snd.comp (continuous_subtype_val.comp f.val.continuous)⟩
  refine RelGenLoop.mk (family.uncurry.comp ⟨Prod.swap, continuous_swap⟩) ?_ ?_
  · exact fun x => ⟨(f x).val.1, (f x).2.1.symm⟩
  · rintro s x (rfl | hx)
    · exact (f x).2.2
    · change (f x).val.2 s = _
      exact congrArg (fun a : fiberSpace P => a.val.2 s) (f.2 x hx)

/-- A relative cube is a cube in the ordinary path fibre of the inclusion. -/
@[no_expose] noncomputable def relCubePathFiberEquiv :
    RelGenLoop N P ≃ Ω^ N (fiberSpace P) (fiberBase P) where
  toFun := toFiberLoop P N
  invFun := ofFiberLoop P N
  left_inv p := RelGenLoop.ext fun _ => rfl
  right_inv f := by
    apply GenLoop.ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · exact (RelGenLoop.boundary_apply_eq_iff (ofFiberLoop P N f) x (f x).val.1).2 (f x).2.1
    · exact ContinuousMap.ext fun _ => rfl

noncomputable def relCubePathFiberHomeomorph :
    RelGenLoop N P ≃ₜ Ω^ N (fiberSpace P) (fiberBase P) where
  toEquiv := relCubePathFiberEquiv P N
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply continuous_induced_rng.mpr
    apply Continuous.prodMk
    · apply P.pair.isEmbedding_map.isInducing.continuous_iff.mpr
      change Continuous (fun z : RelGenLoop N P × (I^N) =>
        P.pair.map (RelGenLoop.boundary z.1 z.2))
      simp only [RelGenLoop.map_boundary_apply]
      exact continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_const.prodMk continuous_snd))
    · apply ContinuousMap.continuous_of_continuous_uncurry
      exact continuous_eval.comp ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    have h : Continuous (fun z : (Ω^ N (fiberSpace P) (fiberBase P)) × (I × (I^N)) =>
        z.1 z.2.2) :=
      continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd))
    exact continuous_eval.comp ((continuous_snd.comp (continuous_subtype_val.comp h)).prodMk
      (continuous_fst.comp continuous_snd))

private theorem relHomotopic_iff_joined (p q : RelGenLoop N P) :
    RelGenLoop.Homotopic p q ↔ Joined p q := by
  constructor
  · rintro ⟨H⟩
    exact ⟨⟨⟨fun s => ⟨H.toContinuousMap.curry s, H.prop s⟩,
      H.toContinuousMap.curry.continuous.subtype_mk _⟩,
      RelGenLoop.ext (fun x => H.apply_zero x), RelGenLoop.ext (fun x => H.apply_one x)⟩⟩
  · rintro ⟨path⟩
    exact ⟨{ toFun := fun z => path z.1 z.2
             continuous_toFun := continuous_eval.comp
               ((continuous_subtype_val.comp (path.continuous.comp continuous_fst)).prodMk continuous_snd)
             map_zero_left := fun x => by simp
             map_one_left := fun x => by simp
             prop' := fun s => (path s).property }⟩

/-- Relative homotopy classes are the absolute homotopy classes of the
ordinary path fibre, with the distinguished coordinate along its paths. -/
@[no_expose] noncomputable def relativePathFiberEquiv :
    RelHomotopyGroup N P ≃ HomotopyGroup N (fiberSpace P) (fiberBase P) :=
  Quotient.congr (relCubePathFiberEquiv P N) fun p q => by
    change RelGenLoop.Homotopic p q ↔ GenLoop.Homotopic _ _
    rw [relHomotopic_iff_joined, StableAdams.ArithmeticFractureSquare.Serre.genLoop_homotopic_iff_joined]
    let e := relCubePathFiberHomeomorph P N
    change Joined p q ↔ Joined (e p) (e q)
    exact ⟨fun h => h.map e.continuous, fun h => by simpa using h.map e.symm.continuous⟩

theorem relativePathFiberEquiv_mk_projection (p : RelGenLoop N P) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map
      (⟨fun z : fiberSpace P => z.val.1, continuous_fst.comp continuous_subtype_val⟩ :
        C(fiberSpace P, P.pair.snd)) (x := fiberBase P) rfl
      (relativePathFiberEquiv P N (RelHomotopyGroup.mk p)) =
        RelHomotopyGroup.boundary (RelHomotopyGroup.mk p) := by
  apply congrArg Quotient.mk''
  exact GenLoop.ext _ _ fun _ => rfl

end StableAdams.PLocalPicardGroup.HomotopyExcision
