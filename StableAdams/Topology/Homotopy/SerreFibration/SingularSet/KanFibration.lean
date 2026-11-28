module

public import StableAdams.Topology.Homotopy.SerreFibration.CubeLifting
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.SerreFibration.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.ClosedEmbedding
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.RealizedHorn
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The singular functor sends Serre fibrations to Kan fibrations

For a Serre fibration
`p : E ⟶ B` (cube-tested, `StableAdams.ArithmeticFractureSquare.Serre.IsSerreFibration`), the singular map
`TopCat.toSSet.map p` has the right lifting property against every horn inclusion, i.e. it is a
Kan fibration (`Fibration` for Mathlib's Kan–Quillen structure `SSet.modelCategoryQuillen`).

Proof: by adjunction, a horn lifting problem for `Sing p` is a lifting problem for `p` against
the realized horn `|Λ[n+1, i]| ⟶ |Δ[n+1]|`, whose image is the topological horn; that one is a
retract of the simplex (`StableAdams.GammaSpaceHomotopyTheory.Serre.horn.retraction`), and the simplex is homeomorphic to a
cube, so the cube lifting property of `p` solves it.
-/

open CategoryTheory Simplicial HomotopicalAlgebra
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreSingularTransport

open SSet.modelCategoryQuillen

/-- The two cube-tested notions of Serre fibration agree. -/
theorem isSerre_of_isSerreFibration {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    {p : C(E, B)} (hp : StableAdams.ArithmeticFractureSquare.Serre.IsSerreFibration p) : StableAdams.GammaSpaceHomotopyTheory.Serre.IsSerre p :=
  fun m g H _ h0 => hp m g H h0

theorem isSerreFibration_of_isSerre {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    {p : C(E, B)} (hp : StableAdams.GammaSpaceHomotopyTheory.Serre.IsSerre p) : StableAdams.ArithmeticFractureSquare.Serre.IsSerreFibration p :=
  fun m g H h0 => hp m g H (Set.subset_univ _) h0

/-- A Serre fibration lifts against realized horn inclusions. -/
theorem hasLiftingProperty_toTop_horn_of_isSerre {E B : TopCat.{u}} (p : E ⟶ B)
    (hq : StableAdams.GammaSpaceHomotopyTheory.Serre.IsSerre p.hom) (n : ℕ) (i : Fin (n + 2)) :
    HasLiftingProperty (SSet.toTop.map Λ[n + 1, i].ι) p := by
  set ι := SSet.toTop.map Λ[n + 1, i].ι with hιdef
  have hemb : Topology.IsEmbedding ι :=
    (StableAdams.GammaSpaceHomotopyTheory.ClosedMono.isClosedEmbedding_toTop_map (Λ[n + 1, i].ι)).isEmbedding
  let θ := hemb.toHomeomorph
  have hR : StableAdams.GammaSpaceHomotopyTheory.Serre.HasRLPSet (Set.range ι) p.hom := by
    refine StableAdams.GammaSpaceHomotopyTheory.Serre.HasRLPSet.of_homeomorph (stdSimplexHomeo.{u} (n + 1)).symm
      (fun z => ?_) (hq.hasRLPSet_hornSet n i)
    rw [hιdef, StableAdams.GammaSpaceHomotopyTheory.Serre.range_toTop_horn]
    constructor
    · intro h; exact ⟨_, h, by simp⟩
    · rintro ⟨w, hw, rfl⟩; simpa using hw
  refine ⟨fun {f b} sq => ?_⟩
  have hw : ∀ x, p (f x) = b (ι x) := fun x => ConcreteCategory.congr_hom sq.w x
  obtain ⟨l, hl, hpl⟩ := hR (f.hom.comp (θ.symm : C(Set.range ι, _))) b.hom (fun s => by
    obtain ⟨_, x, rfl⟩ := s
    have : θ.symm ⟨ι x, ⟨x, rfl⟩⟩ = x := θ.symm_apply_eq.2 (Subtype.ext (by simp [θ]))
    simp [this, hw])
  refine ⟨⟨{ l := TopCat.ofHom l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · ext x
    have := hl ⟨ι x, ⟨x, rfl⟩⟩
    have h2 : θ.symm ⟨ι x, ⟨x, rfl⟩⟩ = x := θ.symm_apply_eq.2 (Subtype.ext (by simp [θ]))
    simp only [ContinuousMap.comp_apply] at this
    change l (ι x) = f x
    rw [this]
    exact congrArg (fun y => f y) h2
  · ext x
    exact ConcreteCategory.congr_hom (congrArg TopCat.ofHom hpl) x

/-- **(B1, horn form)** For a Serre fibration `p`, the singular map `Sing p` has the right
lifting property against every horn inclusion `Λ[n+1, i] ⟶ Δ[n+1]`. -/
theorem hasLiftingProperty_horn_toSSet_map {E B : TopCat.{u}} (p : E ⟶ B)
    (hp : StableAdams.ArithmeticFractureSquare.Serre.IsSerreFibration p.hom) (n : ℕ) (i : Fin (n + 2)) :
    HasLiftingProperty Λ[n + 1, i].ι (TopCat.toSSet.map p) :=
  (sSetTopAdj.hasLiftingProperty_iff _ _).1
    (hasLiftingProperty_toTop_horn_of_isSerre p (isSerre_of_isSerreFibration hp) n i)

/-- **(B1)** For a Serre fibration `p : E ⟶ B`, `TopCat.toSSet.map p` is a Kan fibration. -/
theorem isKanFibration_toSSet_map {E B : TopCat.{u}} (p : E ⟶ B)
    (hp : StableAdams.ArithmeticFractureSquare.Serre.IsSerreFibration p.hom) :
    Fibration (TopCat.toSSet.map p) := by
  rw [fibration_iff]
  intro _ _ _ h
  simp only [J, MorphismProperty.iSup_iff] at h
  obtain ⟨n, ⟨i⟩⟩ := h
  exact hasLiftingProperty_horn_toSSet_map p hp n i

end StableAdams.ArithmeticFractureSquare.SerreSingularTransport
