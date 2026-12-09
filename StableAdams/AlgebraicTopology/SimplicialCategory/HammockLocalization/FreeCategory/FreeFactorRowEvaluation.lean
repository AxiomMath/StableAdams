module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.CutWordRowEvaluation
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.RowEvaluation
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Product
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Row evaluation of a free factor is a weak equivalence

For `C = Path(M ⊔ E)` and its
generating free factor `W = Path(M)` (`Cf M E`, `WM M E`), actual row evaluation
(`FreeFactorHammockSplitting.RE.evMap`)

`H(C, W)(x, y) ⟶ C[W⁻¹](x, y)_disc`

is a weak equivalence for all objects, in all universes `u` (objects) and `w` (generators), with
no finiteness, connectedness or saturation assumption (`free_factor_hammock_row_evaluation_weak`).

Proof: the case `C = W` is `FreeFactorHammockSplitting.RE.weak_evMap_paths` (signed cover and
tree contractibility); under the two free-factor splitting formulas (`freeFactorIso`, `locEquiv`)
the row map is the coproduct over strings of the products of the `W` row maps
(`evRow_freeFactorIso`); finite products (`SSetW.isWeakEquivalence_tensorHom`) and arbitrary
coproducts (`TwoSidedGrothendieckInvariance.FixedObj.weak_sigmaMapSS`) of weak maps are weak.
-/

open CategoryTheory Quiver MonoidalCategory

universe w u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0
  StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.RE

variable {V : Type u} {M E : V → V → Type w}

/-- `PL(σ)_disc × W[W⁻¹](b, y)_disc ≅ PL(l :: σ)_disc`. -/
def plDisc (x : V) (σ : List (Ltr E)) (l : Ltr E) (y : V) :
    disc (PL M E x σ l.1) ⊗ disc (lw M l.2.1 ⟶ lw M y) ≅ disc (PL M E x (l :: σ) y) :=
  prodDisc _ _

/-- **The product of the `W` row maps** `∏_i H(W, W)(b_i, a_{i+1}) ⟶ (∏_i W[W⁻¹](b_i, a_{i+1}))_disc`. -/
def evProdMap (x : V) : ∀ (σ : List (Ltr E)) (y : V), ProdH M E x σ y ⟶ disc (PL M E x σ y)
  | [], y => evMap (⊤ : MorphismProperty (Wf M)) (x : Wf M) (y : Wf M)
  | l :: σ, y => (evProdMap x σ l.1 ⊗ₘ evMap (⊤ : MorphismProperty (Wf M)) (l.2.1 : Wf M) (y : Wf M)) ≫
      (plDisc x σ l y).hom

lemma evProdMap_app (x : V) : ∀ (σ : List (Ltr E)) (y : V) (n : ℕ)
    (t : (ProdH M E x σ y).obj (Opposite.op (SimplexCategory.mk n))),
    (evProdMap x σ y).app _ t = evProd 0 x σ t
  | [], _, _, _ => rfl
  | l :: σ, y, n, t => by
    change ((evProdMap x σ l.1).app _ t.1, _) = (evProd 0 x σ t.1, _)
    rw [evProdMap_app x σ l.1 n t.1]
    rfl

lemma weak_evProdMap (x : V) : ∀ (σ : List (Ltr E)) (y : V),
    SSetW.IsWeakEquivalence (evProdMap (M := M) x σ y)
  | [], y => weak_evMap_paths (Q := MQ M) x y
  | l :: σ, y => (SSetW.isWeakEquivalence_tensorHom (weak_evProdMap x σ l.1)
      (weak_evMap_paths (Q := MQ M) l.2.1 y)).comp (SSetW.isWeakEquivalence_of_isIso _)

/-- For `C = Path(M ⊔ E)`
and `W = Path(M)`, actual row evaluation `H(C, W)(x, y) ⟶ C[W⁻¹](x, y)_disc` is a weak
equivalence. -/
theorem free_factor_hammock_row_evaluation_weak (x y : V) :
    SSetW.IsWeakEquivalence (evMap (WM M E) (vx x) (vx y)) := by
  let g := sigmaMapSS (fun σ : List (Ltr E) => evProdMap (M := M) x σ.reverse y) ≫
    (sigmaDisc (fun σ : List (Ltr E) => PL M E x σ.reverse y)).hom ≫
      (discIso (locEquiv (M := M) (E := E) x y).symm).hom
  have hg : SSetW.IsWeakEquivalence g :=
    (weak_sigmaMapSS _ fun σ => weak_evProdMap x σ.reverse y).comp
      ((SSetW.isWeakEquivalence_of_isIso _).comp (SSetW.isWeakEquivalence_of_isIso _))
  have h : (freeFactorIso x y).hom ≫ evMap (WM M E) (vx x) (vx y) = g := by
    ext n ⟨σ, t⟩
    change evRow 0 ((freeFactorIso x y).hom.app (Opposite.op (SimplexCategory.mk n.unop.len))
      ⟨σ, t⟩).1 = (locEquiv x y).symm ⟨σ, (evProdMap x σ.reverse y).app _ t⟩
    rw [evProdMap_app, evRow_freeFactorIso]
  have h' : evMap (WM M E) (vx x) (vx y) = (freeFactorIso x y).inv ≫ g := by
    rw [← h, Iso.inv_hom_id_assoc]
  rw [h']
  exact (SSetW.isWeakEquivalence_of_isIso _).comp hg

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF

end
