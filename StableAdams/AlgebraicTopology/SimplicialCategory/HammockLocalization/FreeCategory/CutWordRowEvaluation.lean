module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.FreeFactorLocalization
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.Components
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.GeneratorSplitting
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Row evaluation of a cut hammock

Under the isomorphisms `freeFactorIso` and `locEquiv`, actual row
evaluation is the coproduct of the products of the actual `W` row evaluations. For a string
`σ = (e_1, …, e_k)` and a tuple `t` of reduced `W` hammocks, the actual row evaluation
(`ReducedFreeAlgebraMonad.HammockPi0.evRow`, in `C[W⁻¹]`) at every row `i` of the hammock `freeFactorIso (σ, t)`
corresponds under `locEquiv` to the string `σ` with the tuple of the actual `W` row evaluations of
the blocks (`evRow_freeFactorIso`).
-/

open CategoryTheory Quiver

universe w u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0

variable {V : Type u} {M E : V → V → Type w}

/-! ### Evaluation along the inclusion -/

lemma evCol_colMap {q : ℕ} (i : Fin (q + 1)) {F G : VChain (⊤ : MorphismProperty (Wf M)) q}
    (c : Column F G) :
    evCol i (colMap (ιF M E) hF_top c) = (Lf M E).map (evCol i c) := by
  cases c with
  | fwd α => exact (Lf_map_Q (α.app i)).symm
  | bwd β hβ =>
    have : IsIso ((⊤ : MorphismProperty (Wf M)).Q.map (β.app i)) :=
      MorphismProperty.Q_inverts _ _ (hβ i)
    have : IsIso ((WM M E).Q.map ((ιF M E).map (β.app i))) :=
      MorphismProperty.Q_inverts _ _ (ιF_isM _)
    change @CategoryTheory.inv _ _ _ _ ((WM M E).Q.map ((ιF M E).map (β.app i))) _ =
      (Lf M E).map (CategoryTheory.inv ((⊤ : MorphismProperty (Wf M)).Q.map (β.app i)))
    refine IsIso.inv_eq_of_hom_inv_id ?_
    refine (congrArg (· ≫ _) (Lf_map_Q (β.app i)).symm).trans ?_
    refine ((Lf M E).map_comp _ _).symm.trans ?_
    refine (congrArg (Lf M E).map (IsIso.hom_inv_id _)).trans ?_
    exact (Lf M E).map_id _

lemma evRow_mapQ {q : ℕ} (i : Fin (q + 1)) {F : VChain (⊤ : MorphismProperty (Wf M)) q} :
    ∀ {G : VChain (⊤ : MorphismProperty (Wf M)) q} (p : Path F G),
      evRow i ((mapQ (ιF M E) hF_top).mapPath p) = (Lf M E).map (evRow i p)
  | _, Path.nil => ((Lf M E).map_id ((⊤ : MorphismProperty (Wf M)).Q.obj (F.F.obj i))).symm
  | _, Path.cons p c =>
    (congrArg (· ≫ evCol i (colMap (ιF M E) hF_top c)) (evRow_mapQ i p)).trans
      ((congrArg ((Lf M E).map (evRow i p) ≫ ·) (evCol_colMap i c)).trans
        ((Lf M E).map_comp _ _).symm)

lemma evRow_cast {q : ℕ} (i : Fin (q + 1)) {a b a' b' : VChain (WM M E) q} (ha : a = a')
    (hb : b = b') (p : Path a b) : HEq (evRow i (p.cast ha hb)) (evRow i p) := by
  subst ha hb; rfl

/-- **A block evaluates as its `W` row evaluation**, mapped to `C[W⁻¹]`. -/
lemma evRow_blkHom {n : ℕ} (i : Fin (n + 1)) {b a : V}
    (w : (hom (⊤ : MorphismProperty (Wf M)) (b : Wf M) (a : Wf M)).obj
      (Opposite.op (SimplexCategory.mk n))) :
    evRow i ((blkHom (E := E) b a).app _ w).1.1 = (Lf M E).map (evRow i w.1) := by
  change evRow i (norm (wordMap (ιF M E) hF_top w.1)) = _
  rw [evRow_norm]
  exact (eq_of_heq (evRow_cast i _ _ _)).trans (evRow_mapQ i w.1)

/-! ### The row evaluations of the factors -/

/-- **The tuple of the actual `W` row evaluations of the blocks** at row `i`. -/
def evProd {n : ℕ} (i : Fin (n + 1)) (x : V) : ∀ (σ : List (Ltr E)) {y : V},
    (ProdH M E x σ y).obj (Opposite.op (SimplexCategory.mk n)) → PL M E x σ y
  | [], _, w => evRow i w.1
  | _ :: σ, _, t => (evProd i x σ t.1, evRow i t.2.1)

lemma evRow_fromTup {n : ℕ} (i : Fin (n + 1)) (x : V) : ∀ (σ : List (Ltr E)) {y : V}
    (t : (ProdH M E x σ y).obj (Opposite.op (SimplexCategory.mk n))),
    evRow i (fromTup x σ ((prodIso x σ y).hom.app _ t)).1.toPath = evPL (evProd i x σ t)
  | [], _, w => evRow_blkHom i w
  | ⟨a, b, e⟩ :: σ, _, t => by
    change evRow i (((fromTup x σ ((prodIso x σ a).hom.app _ t.1)).1.toPath.cons (eCol e)).comp
      ((blkHom (E := E) b _).app _ t.2).1.1) =
        evPL (evProd i x σ t.1) ≫ (WM M E).Q.map (eArr e) ≫ (Lf M E).map (evRow i t.2.1)
    rw [evRow_comp, evRow_blkHom, ← evRow_fromTup i x σ t.1]
    exact Category.assoc _ _ _

/-- **Row evaluation of a cut hammock**: at every row it is the evaluation of the string with
the actual `W` row evaluations of the blocks. -/
theorem evRow_freeFactorIso {n : ℕ} (x y : V) (σ : List (Ltr E))
    (t : (ProdH M E x σ.reverse y).obj (Opposite.op (SimplexCategory.mk n))) (i : Fin (n + 1)) :
    evRow i ((freeFactorIso x y).hom.app _ ⟨σ, t⟩).1 =
      (locEquiv x y).symm ⟨σ, evProd i x σ.reverse t⟩ := by
  change evRow i (norm (fromTup x σ.reverse ((prodIso x σ.reverse y).hom.app _ t)).1.toPath) = _
  rw [evRow_norm]
  exact evRow_fromTup i x σ.reverse t

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF

end
