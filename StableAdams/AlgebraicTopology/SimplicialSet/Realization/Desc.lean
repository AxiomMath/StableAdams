module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PiZero
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps out of the baseline realization from simplex families

For `K : SSet` and `Y : TopCat`, a family of continuous maps `F s : Δⁿ → Y` (`s ∈ Kₙ`) compatible
with all ordinal operators determines a continuous map `realDesc F : |K| → Y` (via the
realization–singular adjunction `sSetTopAdj`) with `realDesc F (simplex s t) = F s t`
(`realDesc_simplex`).
-/

noncomputable section

open CategoryTheory Opposite Simplicial Topology

universe u

namespace StableAdams.SimplicialSpaceRealization

open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero

/-- A family of simplex maps compatible with all ordinal operators. -/
structure SimpFamily (K : SSet.{u}) (Y : TopCat.{u}) where
  F : ∀ n : SimplexCategory, K.obj (op n) → C(stdSimplex ℝ (Fin (n.len + 1)), Y)
  nat : ∀ {m n : SimplexCategory} (θ : m ⟶ n) (s : K.obj (op n)),
    F m (K.map θ.op s) = (F n s).comp ⟨stdSimplex.map θ, stdSimplex.continuous_map θ⟩

variable {K : SSet.{u}} {Y : TopCat.{u}}

/-- The adjoint map `K ⟶ Sing Y`. -/
def SimpFamily.toHom (Φ : SimpFamily K Y) : K ⟶ TopCat.toSSet.obj Y where
  app n := TypeCat.ofHom fun s => (Y.toSSetObjEquivSet n).symm (Φ.F n.unop s)
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun (s : K.obj n) => ?_
    change (Y.toSSetObjEquivSet m).symm (Φ.F m.unop (K.map θ s)) =
      (TopCat.toSSet.obj Y).map θ ((Y.toSSetObjEquivSet n).symm (Φ.F n.unop s))
    have h := Φ.nat θ.unop s
    rw [Quiver.Hom.op_unop] at h
    rw [h]
    exact (TopCat.toSSetObjEquivSet_symm_naturality θ.unop (Φ.F n.unop s)).symm

/-- **The map `|K| → Y` of a compatible simplex family.** -/
def realDesc (Φ : SimpFamily K Y) : SSet.toTop.obj K ⟶ Y :=
  (sSetTopAdj.homEquiv K Y).symm Φ.toHom

theorem realDesc_simplex (Φ : SimpFamily K Y) {n : ℕ} (s : K _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))) :
    realDesc Φ (simplex s t) = Φ.F _ s t := by
  have h1 : sSetTopAdj.homEquiv K Y (realDesc Φ) = Φ.toHom := Equiv.apply_symm_apply _ _
  rw [Adjunction.homEquiv_unit] at h1
  have h2 := congrArg (fun g : K ⟶ TopCat.toSSet.obj Y => g.app (op ⦋n⦌) s) h1
  simp only at h2
  have h3 := congrArg (fun x => (Y.toSSetObjEquivSet (op ⦋n⦌)) x t) h2
  refine (?_ : _ = _).trans (h3.trans ?_)
  · rfl
  · change (Y.toSSetObjEquivSet (op ⦋n⦌)) ((Y.toSSetObjEquivSet (op ⦋n⦌)).symm (Φ.F ⦋n⦌ s)) t = _
    rw [Equiv.apply_symm_apply]

end StableAdams.SimplicialSpaceRealization
