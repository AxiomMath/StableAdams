module

public import StableAdams.AlgebraicTopology.LocalCoefficient.SerreFibration.Monodromy
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the path monodromy in maps of fibrations

For a commutative square `φ ≫ p' = p ≫ g` of spaces whose singular maps are Kan
fibrations, the maps of fibres `p⁻¹ x ⟶ p'⁻¹ (g x)` intertwine the monodromy of `p` along `γ`
with the monodromy of `p'` along `g ∘ γ`; equivalently the maps of fibres form a morphism of
local systems `monodromySystem p ⟶ (pullback g)(monodromySystem p')`.
-/

open CategoryTheory Simplicial Opposite HomotopicalAlgebra
open scoped unitInterval

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreSingularTransport

open SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel

variable (R : Type u) [CommRing R] (n : ℕ)
variable {E B E' B' : TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B'} (φ : E ⟶ E') (g : B ⟶ B')
  (w : φ ≫ p' = p ≫ g)

lemma toSSet_map_pathSimplex (γ : C(I, B)) :
    (TopCat.toSSet.map g).app _ (pathSimplex γ) = pathSimplex (g.hom.comp γ) :=
  rfl

lemma toSSet_map_vtx (x : B) : (TopCat.toSSet.map g).app _ (vtx x) = vtx (g x) := by
  apply TopCat.toSSetObj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

/-- The fibre identification commutes with the maps of fibres, on homology. -/
lemma fibreNH_naturality [Fibration (TopCat.toSSet.map p)] [Fibration (TopCat.toSSet.map p')]
    (x : B) :
    nH R n (TopCat.toSSet.map (fiberTopMap φ g w x)) ≫ (fibreNH R n p' (g x)).hom =
      (fibreNH R n p x).hom ≫ nH R n (fibreMapOverBase (TopCat.toSSet.map p) (TopCat.toSSet.map p')
        (TopCat.toSSet.map φ) (TopCat.toSSet.map g) (toSSet_map_comm φ g w) (vtx x) (vtx (g x))
        (toSSet_map_vtx g x)) := by
  simp only [fibreNH, nHIso, ← nH_comp]
  exact congrArg (nH R n) (fibreIso_naturality φ g w (vtx x) x _ (vtx (g x)) (toSSet_map_vtx g x) _)

/-- **(B5) Naturality of the path monodromy** in maps of fibrations. -/
lemma monodromy'_naturality [Fibration (TopCat.toSSet.map p)] [Fibration (TopCat.toSSet.map p')]
    (γ : C(I, B)) {x y : B} (hx : γ 0 = x) (hy : γ 1 = y) :
    nH R n (TopCat.toSSet.map (fiberTopMap φ g w x)) ≫
        (monodromy' R n p' (g.hom.comp γ) (x := g x) (y := g y) (by simp [hx])
          (by simp [hy])).hom =
      (monodromy' R n p γ hx hy).hom ≫ nH R n (TopCat.toSSet.map (fiberTopMap φ g w y)) := by
  rw [← cancel_mono (fibreNH R n p' (g y)).hom, Category.assoc, monodromy'_hom_eq_edgeTransport,
    reassoc_of% (fibreNH_naturality R n φ g w x), Category.assoc, fibreNH_naturality,
    ← Category.assoc (monodromy' R n p γ hx hy).hom, monodromy'_hom_eq_edgeTransport,
    Category.assoc]
  congr 1
  rw [edgeTransport'_congr_edge R n _ (toSSet_map_pathSimplex g γ).symm _ _ _ _
    (by rw [toSSet_map_pathSimplex]; exact δ_one_pathSimplex_eq (by simp [hx]))
    (by rw [toSSet_map_pathSimplex]; exact δ_zero_pathSimplex_eq (by simp [hy]))]
  exact edgeTransport_naturality R n (TopCat.toSSet.map p) (TopCat.toSSet.map p')
    (TopCat.toSSet.map φ) (TopCat.toSSet.map g) (toSSet_map_comm φ g w) (pathSimplex γ) _ _ _ _
    (δ_one_pathSimplex_eq hx) (δ_zero_pathSimplex_eq hy) _ _ (toSSet_map_vtx g x)
    (toSSet_map_vtx g y)

lemma monodromy_naturality [Fibration (TopCat.toSSet.map p)] [Fibration (TopCat.toSSet.map p')]
    {x y : B} (γ : Path x y) :
    nH R n (TopCat.toSSet.map (fiberTopMap φ g w x)) ≫
        (monodromy R n p' (γ.map g.hom.continuous)).hom =
      (monodromy R n p γ).hom ≫ nH R n (TopCat.toSSet.map (fiberTopMap φ g w y)) :=
  monodromy'_naturality R n φ g w γ.toContinuousMap γ.source γ.target

end StableAdams.ArithmeticFractureSquare.SerreSingularTransport
