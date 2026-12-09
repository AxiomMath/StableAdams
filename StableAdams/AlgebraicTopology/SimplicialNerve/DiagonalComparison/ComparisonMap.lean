module

public import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.FreeChainEnrichedFunctor
public import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.ChainFunctor
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.FreeChainCosimplicial
import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.ChainFunctorEquiv

@[expose] public section

/-!
# The diagonal-to-coherent-nerve comparison `η_C : D(C) → N_hc C`

The identification `D(C)_n ≅ Fun_sSet(F[n], C)` is natural in `n` (for `α : [m] → [n]`,
`Φ(α^* X) = Φ(X) ∘ F(α)`), so with the cosimplicial `θ` the composite `G ↦ G θ_n` is a simplicial map.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace FreeChain

universe v u

open SSet Binerve

variable {O : Type u} [EnrichedCategory SSet.{v} O] {n : ℕ}

/-- **Constant tuples**: on a tuple with every coordinate the same simplex `τ`, `Φ(X)` is the
restriction of the arrow `X(i ≤ j)` along `τ`. -/
lemma phiApp_const (X : ComposableArrows (Lvl O n) n) {p : ℕ} {i j : Fin (n + 1)} (t : HomT.{v} i j (Opposite.op ⦋p⦌))
    (τ : ⦋p⦌ ⟶ ⦋n⦌) (ht : ∀ r, t.1 r = stdSimplex.objEquiv.{v}.symm τ) :
    phiApp X t = (lvlMap τ).map (X.map (homOfLE t.2)) := by
  let b' : ∀ r : Fin n, chObj X p r.castSucc ⟶ chObj X p r.succ := fun r => resA X (stdSimplex.objEquiv.{v}.symm τ) r
  have h1 : (chain X t).map (homOfLE t.2) = (ComposableArrows.mkOfObjOfMapSucc (chObj X p) b').map (homOfLE t.2) := by
    refine mk_map_congr _ _ _ _ _ _ fun r h1 h2 => ?_
    have h0 : i < r.succ := lt_of_le_of_lt h1 r.castSucc_lt_succ
    change resA X (extT t r) r = resA X (stdSimplex.objEquiv.{v}.symm τ) r
    rw [extT_of _ r ⟨h0, h2⟩, ht]
  have h2 : ComposableArrows.mkOfObjOfMapSucc (chObj X p) b' = X ⋙ lvlMap τ := by
    refine ComposableArrows.ext (fun _ => rfl) fun r hr => ?_
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ r hr]
    change (EnrichedCategory.Hom (V := SSet.{v}) _ _).map (stdSimplex.objEquiv (stdSimplex.objEquiv.{v}.symm τ)).op _ = _
    rw [Equiv.apply_symm_apply]
    rfl
  have h3 := Functor.congr_hom h2 (homOfLE t.2)
  unfold phiApp
  rw [h1]
  exact h3.trans ((Category.id_comp _).trans (Category.comp_id _))

/-- The pulled-back chain `α^* X`: reindex along `α` and restrict along `α`. -/
abbrev pullChain {m : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (X : ComposableArrows (Lvl O n) n) : ComposableArrows (Lvl O m) m :=
  (D O).map α.op X

lemma pullChain_map {m : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (X : ComposableArrows (Lvl O n) n) {k l : Fin (m + 1)} (h : k ≤ l) :
    (pullChain α X).map (homOfLE h) = (lvlMap α).map (X.map (homOfLE (α.toOrderHom.monotone h))) := rfl

/-- **Naturality of the identification**: `Φ(α^* X) = Φ(X) ∘ F(α)`. -/
theorem phi_natural {m : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (X : ComposableArrows (Lvl O n) n) :
    phi (pullChain α X) = (fOp.{v} α).comp SSet.{v} (phi X) := by
  rw [← phi_psi ((fOp.{v} α).comp SSet.{v} (phi X))]
  congr 1
  refine ComposableArrows.ext (fun _ => rfl) fun s hs => ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine (pullChain_map α X _).trans ?_
  change _ = phiApp X ((opMap α ⟨s, by omega⟩ ⟨s + 1, by omega⟩).app _ (constT _ _ _))
  refine (phiApp_const X _ α fun r => ?_).symm
  change (SSet.stdSimplex.map α).app _ (stdSimplex.objEquiv.{v}.symm (𝟙 ⦋m⦌)) = _
  rw [← stdSimplex.objEquiv_symm_comp, Category.id_comp]

/-- **The comparison** `η_C : D(C) → N_hc C`, `X ↦ Φ(X) θ_n`. -/
noncomputable def eta : D O ⟶ hcNerve O where
  app N := ↾fun X => (theta.{v} N.unop.len).comp SSet.{v} (phi X)
  naturality N N' f := by
    ext X
    obtain ⟨⟨m⟩⟩ := N'
    obtain ⟨⟨n'⟩⟩ := N
    change (theta.{v} m).comp SSet.{v} (phi (pullChain f.unop X)) =
      (SimplicialThickening.functor f.unop.toOrderHom.uliftMap).comp SSet.{v} ((theta.{v} n').comp SSet.{v} (phi X))
    refine (congrArg (fun F => (theta.{v} m).comp SSet.{v} F) (phi_natural f.unop X)).trans ?_
    exact congrArg (fun F => F.comp SSet.{v} (phi X)) (theta_natural.{v} f.unop)

/-- **The explicit formula**: on a `q`-chain `S_0 ⊆ ⋯ ⊆ S_q` of endpoint-subsets of `[i, j]`, the
interval map of `η_C(X)` is the composite, in increasing `r`, of the restrictions of `a_r` along
`v ↦ u_r(S_v)`. -/
lemma eta_formula (X : ComposableArrows (Lvl O n) n) (a b : T.{v} n) {p : ℕ}
    (x : (EnrichedCategory.Hom (V := SSet.{v}) a b).obj (Opposite.op ⦋p⦌)) :
    (((eta.{v} (O := O)).app (Opposite.op ⦋n⦌) X).map a b).app _ x =
      phiApp X (((theta.{v} n).map a b).app _ x) := rfl

end FreeChain

end StableAdams.SectionedFibrationClassification
