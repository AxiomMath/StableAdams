module

public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.NormalizedPiece
public import StableAdams.AlgebraicTopology.Completion.StableRange.Basic
public import Mathlib.Tactic.Lemma
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Lifting into simplicial submodules and the kernel of a map

* `subLift`: a map `g : K ⟶ G` of simplicial `R`-modules that lands degreewise in a family of
  submodules `S` stable under the simplicial operators factors through `subObj G S`;
* `comp_eq_zero_of_subsingleton`: a composite through a subsingleton module is zero;
* `Nk φ`: the kernel `Normalized.kerObj φ` of a map `φ : G ⟶ H` of simplicial `R`-modules.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology Finsupp MonoidalCategory

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Growth

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.Affine
 StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange

variable {R : Type u} [CommRing R]

/-! ### Simplicial submodules: lifting -/

section Lift

variable (G : SimplicialObject (ModuleCat.{u} R)) (S : ∀ n, Submodule R (G.obj n))
  (hS : ∀ {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (x : G.obj m), x ∈ S m → (G.map θ).hom x ∈ S n)

/-- A map into `G` landing degreewise in `S` factors through `subObj G S`. -/
def subLift {K : SimplicialObject (ModuleCat.{u} R)} (g : K ⟶ G)
    (hg : ∀ n (x : K.obj n), (g.app n).hom x ∈ S n) : K ⟶ subObj G S hS where
  app n := ModuleCat.ofHom ((g.app n).hom.codRestrict _ fun x => hg n x)
  naturality m n θ := by
    ext x
    apply Subtype.ext
    exact NatTrans.naturality_apply (F := K ⋙ forget _) (G := G ⋙ forget _)
      (Functor.whiskerRight g (forget _)) θ x

@[simp] lemma subLift_app_val {K : SimplicialObject (ModuleCat.{u} R)} (g : K ⟶ G)
    (hg : ∀ n (x : K.obj n), (g.app n).hom x ∈ S n) {n : SimplexCategoryᵒᵖ} (x : K.obj n) :
    (((subLift G S hS g hg).app n).hom x).1 = (g.app n).hom x := rfl

end Lift

/-! ### Composites through a subsingleton -/

section Split

lemma comp_eq_zero_of_subsingleton {M N P : ModuleCat.{u} R} (f : M ⟶ N) (g : N ⟶ P)
    [Subsingleton N] : f ≫ g = 0 := by
  ext x
  change g.hom (f.hom x) = 0
  rw [Subsingleton.elim (f.hom x) 0, map_zero]

end Split

/-! ### The kernel -/

section Decomp

variable {G H : SimplicialObject (ModuleCat.{u} R)} (φ : G ⟶ H) (ψ : H ⟶ G)

/-- `N = ker φ`. -/
abbrev Nk : SimplicialObject (ModuleCat.{u} R) := Normalized.kerObj φ

variable {φ}

variable (φ) (hψ : ψ ≫ φ = 𝟙 H)

end Decomp

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Growth
