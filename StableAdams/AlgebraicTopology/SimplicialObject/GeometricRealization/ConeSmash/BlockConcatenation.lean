module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.DegreewiseSmash
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Block concatenation

For blocks of finite families `f b j : U b j → A b j`, `NPt s` is degree `s` of the nested smash
of the block smashes, `⋀_b (⋀ⱼ C(f b j))_s`, and `qIso` is the realization of an isomorphism of
simplicial spaces.
-/

noncomputable section

open CategoryTheory Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest unitInterval

universe u

namespace StableAdams.SimplicialSpaceRealization

/-- The realization of an isomorphism of simplicial spaces. -/
def qIso {Z Z' : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} (e : Z ≅ Z') : Q Z ≃ₜ Q Z' where
  toFun := map e.hom
  invFun := map e.inv
  left_inv x := by
    obtain ⟨s, z, t, rfl⟩ := mk_surjective x
    change mk s (e.inv.app (op s) (e.hom.app (op s) z)) t = mk s z t
    simp
  right_inv x := by
    obtain ⟨s, z, t, rfl⟩ := mk_surjective x
    change mk s (e.hom.app (op s) (e.inv.app (op s) z)) t = mk s z t
    simp
  continuous_toFun := (map e.hom).continuous
  continuous_invFun := (map e.inv).continuous

variable {β : Type} {κ : β → Type} {U A : ∀ b, κ b → Type u} [∀ b j, TopologicalSpace (U b j)]
  [∀ b j, TopologicalSpace (A b j)] (f : ∀ b j, C(U b j, A b j))

/-- Degree `s` of the nested smash. -/
abbrev NPt (s : SimplexCategory) : Type u :=
  KSmash (fun b => DPt (U := U b) (A := A b) s) fun b => smashBase _ _

variable [Fintype β] [∀ b, Nonempty (κ b)]

variable [∀ b, Fintype (κ b)] [∀ b j, IsGeneratedBy tests.{u} (U b j)]
  [∀ b j, IsGeneratedBy tests.{u} (A b j)]

end StableAdams.SimplicialSpaceRealization
